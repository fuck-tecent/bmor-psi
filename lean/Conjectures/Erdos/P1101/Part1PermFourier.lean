import Mathlib
import Conjectures.Erdos.P1101.Core
import Conjectures.Erdos.P1101.Part1FourierBase

namespace Conjectures.Erdos.P1101

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {B J : ℕ}

def histogram (lab : Fin B → Fin J) (bin : Fin J) : ℕ :=
  (univ.filter fun row => lab row = bin).card

theorem sum_histogram (lab : Fin B → Fin J) : ∑ bin, histogram lab bin = B := by
  simp [histogram, sum_card_fiberwise_eq_card_filter]

def binEntropy (B : ℕ) (counts : Fin J → ℕ) : ℝ :=
  ∑ bin, if counts bin = 0 then 0 else
    (counts bin : ℝ) * Real.log ((B : ℝ) / counts bin)

private theorem factorial_pos_real (num : ℕ) : (0 : ℝ) < num.factorial := by
  exact_mod_cast Nat.factorial_pos num

private theorem log_step (num : ℕ) (hn : 0 < num) :
    (num : ℝ) * (Real.log (num + 1 : ℝ) - Real.log num) ≤ 1 ∧
    1 ≤ (num + 1 : ℝ) * (Real.log (num + 1 : ℝ) - Real.log num) := by
  have hp : (0 : ℝ) < num := by positivity
  have ha := Real.log_le_sub_one_of_pos (show 0 < ((num : ℝ) + 1) / num by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < (num : ℝ) / (num + 1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at ha hb
  have hc := mul_le_mul_of_nonneg_left ha hp.le
  have hd := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (num : ℝ) + 1)
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hp.ne'] at hc
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ (by positivity)] at hd
  constructor <;> linarith

private theorem log_factorial_bounds (num : ℕ) :
    (num : ℝ) * Real.log num - num ≤ Real.log num.factorial ∧
    Real.log num.factorial ≤ (num : ℝ) * Real.log num - num + (1 + Real.log num) := by
  induction num with
  | zero => simp
  | succ num ih =>
    rcases Nat.eq_zero_or_pos num with he | hp
    · subst num; norm_num
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (factorial_pos_real _).ne', Nat.cast_succ]
    obtain ⟨ha, hb⟩ := log_step num hp
    constructor <;> linarith

theorem multinomial_entropy_lower (hB : 0 < B) (counts : Fin J → ℕ)
    (hs : ∑ bin, counts bin = B) :
    Real.exp (binEntropy B counts - (J : ℝ) * (1 + Real.log B)) ≤
      (B.factorial : ℝ) / ∏ bin, ((counts bin).factorial : ℝ) := by
  have hd := prod_pos (s := univ) (fun bin _ => factorial_pos_real (counts bin))
  have hb := factorial_pos_real B
  rw [← Real.exp_log (div_pos hb hd), Real.exp_le_exp, Real.log_div hb.ne' hd.ne',
    Real.log_prod fun bin _ => (factorial_pos_real _).ne']
  have point (bin : Fin J) :
      (if counts bin = 0 then 0 else (counts bin : ℝ) * Real.log ((B : ℝ) / counts bin)) +
        Real.log (counts bin).factorial ≤
        (counts bin : ℝ) * (Real.log B - 1) + (1 + Real.log B) := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB)
    split
    · rename_i he; simp [he]; linarith
    · rename_i hn
      have hp : (0 : ℝ) < counts bin := by positivity
      have hle : counts bin ≤ B := hs ▸ single_le_sum (f := counts) (by intros; omega) (mem_univ bin)
      rw [Real.log_div (by positivity) hp.ne']
      linarith [(log_factorial_bounds (counts bin)).2,
        Real.log_le_log hp (by exact_mod_cast hle : (counts bin : ℝ) ≤ B)]
  have total := sum_le_sum (s := univ) (fun bin _ => point bin)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hs, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  unfold binEntropy
  linarith [(log_factorial_bounds B).1]

def histogramCode (lab : Fin B → Fin J) (bin : Fin J) : Fin (B + 1) :=
  ⟨histogram lab bin, Nat.lt_succ_of_le (by simpa [histogram] using
    (card_filter_le univ (fun row => lab row = bin)))⟩

abbrev BinHeader (groups B J grid : ℕ) :=
  (Fin groups → Fin grid) × (Fin groups → Fin J → Fin (B + 1))

theorem card_binHeader (groups B J grid : ℕ) :
    Fintype.card (BinHeader groups B J grid) = grid ^ groups * (B + 1) ^ (groups * J) := by
  simp [BinHeader, ← pow_mul, Nat.mul_comm J groups]

theorem card_histograms_le {groups : ℕ} (family : Finset (Fin groups → Fin J → ℕ))
    (hs : ∀ vec ∈ family, ∀ idx, ∑ bin, vec idx bin = B) :
    family.card ≤ (B + 1) ^ (groups * J) := by
  let code : ↥family → Fin groups → Fin J → Fin (B + 1) := fun vec idx bin =>
    ⟨vec.val idx bin, Nat.lt_succ_of_le (by
      have hle := single_le_sum (f := vec.val idx) (by intros; omega) (mem_univ bin)
      rwa [hs vec.val vec.property idx] at hle)⟩
  have hi : Function.Injective code := by
    intro vec alt he
    exact Subtype.ext (funext fun idx => funext fun bin =>
      congrArg Fin.val (congrFun (congrFun he idx) bin))
  simpa [Fintype.card_fun, ← pow_mul, Nat.mul_comm J groups] using Fintype.card_le_of_injective code hi

theorem choose_ratio_le_pow {bad size take : ℕ} (hs : 0 < size) (hbad : bad ≤ size)
    (ht : take ≤ size) :
    (bad.choose take : ℝ) / size.choose take ≤ ((bad : ℝ) / size) ^ take := by
  induction take with
  | zero => simp
  | succ take ih =>
    by_cases hle : take < bad
    · have hts : take < size := by omega
      have step (num : ℕ) (hn : take < num) :
          (num.choose (take + 1) : ℝ) = (num.choose take : ℝ) * (num - (take : ℝ)) / (take + 1) := by
        apply (eq_div_iff (by positivity : (take : ℝ) + 1 ≠ 0)).mpr
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn.le] using
          congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq num take)
      rw [step bad hle, step size hts, div_div_div_cancel_right₀ (by positivity),
        mul_div_mul_comm, pow_succ]
      have hpos : (take : ℝ) < size := by exact_mod_cast hts
      have hpos' : (take : ℝ) < bad := by exact_mod_cast hle
      refine mul_le_mul (ih hts.le) ?_ (div_nonneg (by linarith) (by linarith)) (by positivity)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (bad : ℝ) ≤ size by exact_mod_cast hbad)
        (Nat.cast_nonneg (α := ℝ) take)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : bad < take + 1), Nat.cast_zero, zero_div]
      positivity

theorem spare_hypergeometric {Row : Type*} {pool bad : Finset Row} {take bound : ℕ}
    (hN : 0 < pool.card) (hb : bad ⊆ pool) (hk : bad.card ≤ bound) (ht : take ≤ pool.card) :
    (((pool.powersetCard take).filter (fun chosen => chosen ⊆ bad)).card : ℝ) /
      (pool.powersetCard take).card ≤ ((bound : ℝ) / pool.card) ^ take := by
  have he : (pool.powersetCard take).filter (fun chosen => chosen ⊆ bad) = bad.powersetCard take := by
    ext chosen
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨hh.1.trans hb, hh.2⟩, hh.1⟩⟩
  rw [he, card_powersetCard, card_powersetCard]
  exact (choose_ratio_le_pow hN (card_le_card hb) ht).trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hk)
      (by positivity)) _)

theorem spare_residue_zero {modulus : ℕ} [NeZero modulus] {freq : ℤ}
    (hnd : ¬ (modulus : ℤ) ∣ freq) :
    (modulus : ℂ)⁻¹ * ∑ residue : ZMod modulus,
      eChar ((residue.val : ℝ) * freq / modulus) = 0 := by
  have he : (∑ residue : ZMod modulus, eChar ((residue.val : ℝ) * freq / modulus)) =
      ∑ idx ∈ range modulus, eChar ((idx : ℝ) * freq / modulus) := by
    symm
    refine sum_bij (fun idx _ => (idx : ZMod modulus)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro idx hi alt ha he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp ha)]
        using congrArg ZMod.val he
    · exact fun val _ => ⟨val.val, mem_range.mpr val.val_lt, ZMod.natCast_zmod_val val⟩
    · intro idx hi; rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]
  rw [he, sum_eChar_zmod modulus (NeZero.pos _) freq]; simp [hnd]

section Coding

variable {Row Freq Hdr Sym : Type*} [Fintype Hdr] [Fintype Sym]
  {rows : Finset Row} {sample : ℕ} {freqs : Finset Freq}

theorem sample_cost_sum (hn : 0 < rows.card) (hm : 0 < sample) (cost : Row → ℝ) :
    (∑ chosen ∈ rows.powersetCard sample, ∑ row ∈ chosen, cost row) =
      ((rows.powersetCard sample).card : ℝ) * ((sample : ℝ) / rows.card) * ∑ row ∈ rows, cost row := by
  have eqc : ((rows.powersetCard sample).card : ℝ) * ((sample : ℝ) / rows.card) =
      ((rows.card - 1).choose (sample - 1) : ℝ) := by
    rw [card_powersetCard, ← mul_div_assoc, div_eq_iff (by positivity), mul_comm _ (rows.card : ℝ)]
    have he := Nat.add_one_mul_choose_eq (rows.card - 1) (sample - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] at he
    exact_mod_cast he.symm
  have extend (chosen : Finset Row) (hc : chosen ∈ rows.powersetCard sample) :
      (∑ row ∈ chosen, cost row) = ∑ row ∈ rows, if row ∈ chosen then cost row else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hc).1]
  rw [sum_congr rfl extend, sum_comm, eqc, mul_sum]
  refine sum_congr rfl fun row hr => ?_
  have hc := card_filter_powersetCard_subset {row} rows sample (by simpa) (by simpa)
  simp only [card_singleton, singleton_subset_iff] at hc
  rw [← sum_filter, sum_const, hc, nsmul_eq_mul]

private theorem records_weight (chosen : Finset Row) (hdr : Freq → Hdr) (lab : Freq → Row → Sym)
    (prob : Hdr → Row → Sym → ℝ)
    (hpos : ∀ head row sym, 0 ≤ prob head row sym)
    (hmass : ∀ head row, ∑ sym, prob head row sym ≤ 1)
    (hinj : Set.InjOn (fun freq => (hdr freq, fun row : ↥chosen => lab freq row)) ↑freqs) :
    (∑ freq ∈ freqs, ∏ row ∈ chosen, prob (hdr freq) row (lab freq row)) ≤ Fintype.card Hdr := by
  let code := fun freq => (hdr freq, fun row : ↥chosen => lab freq row)
  let weight := fun msg : Hdr × (↥chosen → Sym) => ∏ row : ↥chosen, prob msg.1 row (msg.2 row)
  calc
    _ = ∑ msg ∈ freqs.image code, weight msg := by
      rw [sum_image hinj]
      exact sum_congr rfl fun freq _ => (prod_attach chosen
        (fun row => prob (hdr freq) row (lab freq row))).symm
    _ ≤ ∑ msg, weight msg := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => prod_nonneg fun _ _ => hpos _ _ _
    _ ≤ ∑ _head : Hdr, (1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun head _ => ?_
      change (∑ msg : ↥chosen → Sym, ∏ row : ↥chosen, prob head row (msg row)) ≤ 1
      rw [← Fintype.prod_sum (κ := fun _ : ↥chosen => Sym) (fun row sym => prob head row sym)]
      exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hpos _ _ _) (fun _ _ => hmass _ _)
    _ = _ := by simp

private theorem sample_jensen (hn : 0 < rows.card) (hm : 0 < sample)
    (reliable : Finset (Finset Row)) (hsub : reliable ⊆ rows.powersetCard sample)
    (hhalf : (rows.powersetCard sample).card ≤ 2 * reliable.card) (hr : 0 < reliable.card)
    (chance : Row → ℝ) (hch : ∀ row ∈ rows, 0 < chance row ∧ chance row ≤ 1) :
    Real.exp (-2 * ((sample : ℝ) / rows.card) * ∑ row ∈ rows, -Real.log (chance row)) ≤
      (reliable.card : ℝ)⁻¹ * ∑ chosen ∈ reliable, ∏ row ∈ chosen, chance row := by
  let cost := fun row => -Real.log (chance row)
  let score := fun chosen : Finset Row => ∑ row ∈ chosen, cost row
  have hpos (row) (hrw : row ∈ rows) : 0 ≤ cost row :=
    neg_nonneg.mpr (Real.log_nonpos (hch row hrw).1.le (hch row hrw).2)
  have hr' : (0 : ℝ) < reliable.card := by positivity
  have hsum : ∑ chosen ∈ reliable, score chosen ≤
      2 * (reliable.card : ℝ) * ((sample : ℝ) / rows.card) * ∑ row ∈ rows, cost row := by
    refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
    · exact fun chosen hc _ => sum_nonneg fun row hrw => hpos row ((mem_powersetCard.mp hc).1 hrw)
    · unfold score
      rw [sample_cost_sum hn hm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hhalf)
        (by positivity)) (sum_nonneg hpos)
  have hj := convexOn_exp.map_sum_le (t := reliable) (w := fun _ => (reliable.card : ℝ)⁻¹)
    (p := fun chosen => -score chosen) (fun _ _ => by positivity)
    (by simp [hr'.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, sum_neg_distrib] at hj
  refine le_trans (Real.exp_le_exp.mpr ?_) (hj.trans_eq ?_)
  · rw [inv_mul_eq_div, le_div_iff₀ hr']
    change -2 * _ * (∑ row ∈ rows, cost row) * _ ≤ _
    linarith
  · congr 1
    refine sum_congr rfl fun chosen hc => ?_
    simp only [score, cost, sum_neg_distrib, neg_neg, Real.exp_sum]
    exact prod_congr rfl fun row hrw => Real.exp_log (hch row ((mem_powersetCard.mp (hsub hc)).1 hrw)).1

theorem sampled_row_coding (hn : 0 < rows.card) (hm : 0 < sample) (hle : sample ≤ rows.card)
    (rel : Finset Row → Prop) [DecidablePred rel] (hdr : Freq → Hdr) (lab : Freq → Row → Sym)
    (prob : Hdr → Row → Sym → ℝ) (hpos : ∀ head row sym, 0 ≤ prob head row sym)
    (hmass : ∀ head row, ∑ sym, prob head row sym ≤ 1)
    (hsupp : ∀ freq ∈ freqs, ∀ row ∈ rows, 0 < prob (hdr freq) row (lab freq row))
    (hhalf : (rows.powersetCard sample).card ≤ 2 * ((rows.powersetCard sample).filter rel).card)
    (hinj : ∀ chosen ∈ rows.powersetCard sample, rel chosen →
      Set.InjOn (fun freq => (hdr freq, fun row : ↥chosen => lab freq row)) ↑freqs) :
    (∑ freq ∈ freqs, Real.exp (-2 * ((sample : ℝ) / rows.card) *
      ∑ row ∈ rows, -Real.log (prob (hdr freq) row (lab freq row)))) ≤ Fintype.card Hdr := by
  let good := (rows.powersetCard sample).filter rel
  have hne := card_pos.mpr (powersetCard_nonempty.mpr hle)
  have hg : 0 < good.card := by unfold good; omega
  have hg' : (0 : ℝ) < good.card := by positivity
  refine (sum_le_sum (s := freqs) (fun freq hf => sample_jensen hn hm good (filter_subset _ _)
    hhalf hg (fun row => prob (hdr freq) row (lab freq row)) (fun row hr => ⟨hsupp freq hf row hr,
      le_trans (single_le_sum (fun sym _ => hpos (hdr freq) row sym) (mem_univ _)) (hmass _ _)⟩))).trans ?_
  rw [← mul_sum, sum_comm, inv_mul_eq_div, div_le_iff₀ hg']
  refine (sum_le_sum (s := good) (fun chosen hc => records_weight chosen hdr lab prob hpos hmass
    (hinj chosen (mem_filter.mp hc).1 (mem_filter.mp hc).2))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

end Coding

def permMean (phase : Fin B → ℝ) (offset : Fin B → ℕ) : ℂ :=
  (B.factorial : ℂ)⁻¹ * ∑ perm : Equiv.Perm (Fin B),
    ∏ row, eChar (phase row * (offset (perm row) : ℝ))

private def psum (mat : Fin B → Fin B → ℂ) : ℂ :=
  ∑ perm : Equiv.Perm (Fin B), ∏ col, mat (perm col) col

private def fiberPerm (lab word : Fin B → Fin J) :
    {perm : Equiv.Perm (Fin B) // lab ∘ perm = word} ≃
      ((bin : Fin J) → {idx // word idx = bin} ≃ {idx // lab idx = bin}) where
  toFun perm bin := perm.val.subtypeEquiv (fun idx => by
    change word idx = bin ↔ lab (perm.val idx) = bin
    rw [← congrFun perm.property idx]; rfl)
  invFun family := ⟨Equiv.ofFiberEquiv family, funext (Equiv.ofFiberEquiv_map family)⟩
  left_inv perm := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv family := by
    funext bin
    apply Equiv.ext
    rintro ⟨idx, rfl⟩
    rfl

private theorem count_fiber (lab word : Fin B → Fin J) :
    (univ.filter fun perm : Equiv.Perm (Fin B) => lab ∘ perm = word).card =
      if histogram word = histogram lab then ∏ bin, (histogram lab bin).factorial else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fiberPerm lab word)]
  have he (labels : Fin B → Fin J) (bin : Fin J) :
      Fintype.card {idx // labels idx = bin} = histogram labels bin := Fintype.card_subtype _
  split
  · rename_i hs
    rw [Fintype.card_pi]
    refine prod_congr rfl fun bin _ => ?_
    have hc : Fintype.card {idx // word idx = bin} = Fintype.card {idx // lab idx = bin} := by
      rw [he, he, hs]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), he, hs]
  · rename_i hs
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun family => hs (funext fun bin => (he word bin).symm.trans
      ((Fintype.card_congr (family bin)).trans (he lab bin)))⟩

private def fixedCoeff (lab : Fin B → Fin J) (mat : Fin J → Fin B → ℂ) : ℂ :=
  ∑ word : Fin B → Fin J, if histogram word = histogram lab then
    ∏ col, mat (word col) col else 0

private theorem psum_by_counts (lab : Fin B → Fin J) (mat : Fin J → Fin B → ℂ) :
    psum (fun row => mat (lab row)) =
      (∏ bin, ((histogram lab bin).factorial : ℂ)) * fixedCoeff lab mat := by
  unfold psum fixedCoeff
  rw [← sum_fiberwise univ (fun perm : Equiv.Perm (Fin B) => lab ∘ perm), mul_sum]
  refine sum_congr rfl fun word _ => ?_
  have he : ∀ perm ∈ univ.filter (fun perm : Equiv.Perm (Fin B) => lab ∘ perm = word),
      (∏ col, mat (lab (perm col)) col) = ∏ col, mat (word col) col := by
    intro perm hp
    rw [← (mem_filter.mp hp).2]; rfl
  rw [sum_congr rfl he, sum_const, count_fiber, nsmul_eq_mul]
  split <;> simp

private def rootPhase {num : ℕ} (idx : Fin num) : ℂ := eChar ((idx.val : ℝ) / num)

private theorem phase_pow (num : ℕ) (arg : ℝ) : eChar arg ^ num = eChar (num * arg) := by
  induction num with
  | zero => simp [eChar_zero]
  | succ num ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, eChar_add]

private theorem root_ortho {num alt : ℕ} (hn : num ≤ B) (ha : alt ≤ B) :
    (∑ idx : Fin (B + 1), rootPhase idx ^ num * (rootPhase idx ^ alt)⁻¹) =
      if num = alt then ((B + 1 : ℕ) : ℂ) else 0 := by
  have he (idx : Fin (B + 1)) : rootPhase idx ^ num * (rootPhase idx ^ alt)⁻¹ =
      eChar ((idx.val : ℝ) * ((↑num - ↑alt : ℤ) : ℝ) / ((B + 1 : ℕ) : ℝ)) := by
    rw [rootPhase, phase_pow, phase_pow, ← eChar_neg, ← eChar_add]
    congr 1; push_cast; ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun idx => eChar ((idx : ℝ) * ((↑num - ↑alt : ℤ) : ℝ) /
    ((B + 1 : ℕ) : ℝ))), sum_eChar_zmod _ (by omega)]
  have iff : ((B + 1 : ℕ) : ℤ) ∣ (↑num - ↑alt : ℤ) ↔ num = alt := by
    constructor
    · intro hd
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · rintro rfl; simp
  simp only [iff]

private theorem hist_prod {Val : Type*} [CommMonoid Val] (word : Fin B → Fin J)
    (wt : Fin J → Val) : (∏ col, wt (word col)) = ∏ bin, wt bin ^ histogram word bin := by
  rw [← prod_fiberwise univ word]
  refine prod_congr rfl fun bin _ => ?_
  unfold histogram
  rw [← prod_const]
  exact prod_congr rfl fun col hc => congrArg wt (mem_filter.mp hc).2

private def extractPhase (lab : Fin B → Fin J) (idx : Fin J → Fin (B + 1)) : ℂ :=
  ∏ bin, (rootPhase (idx bin) ^ histogram lab bin)⁻¹

private theorem extract_identity (lab word : Fin B → Fin J) :
    (∑ idx : Fin J → Fin (B + 1), (∏ col, rootPhase (idx (word col))) * extractPhase lab idx) =
      if histogram word = histogram lab then (Fintype.card (Fin J → Fin (B + 1)) : ℂ) else 0 := by
  have hle (labels : Fin B → Fin J) (bin : Fin J) : histogram labels bin ≤ B :=
    Nat.le_of_lt_succ (histogramCode labels bin).isLt
  have he (idx : Fin J → Fin (B + 1)) := hist_prod word (fun bin => rootPhase (idx bin))
  simp_rw [he, extractPhase, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin J => Fin (B + 1)) (fun bin idx =>
    rootPhase idx ^ histogram word bin * (rootPhase idx ^ histogram lab bin)⁻¹)]
  simp_rw [root_ortho (hle word _) (hle lab _)]
  split
  · rename_i he; simp [he]
  · rename_i he
    obtain ⟨bin, hb⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ bin) (by simp [hb])

private def radius (B num : ℕ) : ℝ := Real.sqrt ((num : ℝ) / B)

private theorem radius_prod (hB : 0 < B) (counts : Fin J → ℕ) :
    (∏ bin, radius B (counts bin) ^ counts bin) = Real.exp (-binEntropy B counts / 2) := by
  rw [binEntropy, ← sum_neg_distrib, sum_div, Real.exp_sum]
  refine prod_congr rfl fun bin _ => ?_
  split
  · rename_i he; simp [he]
  · rename_i hn
    have hp : 0 < (counts bin : ℝ) / B := by positivity
    rw [radius, ← Real.exp_log (pow_pos (Real.sqrt_pos.mpr hp) (counts bin)), Real.log_pow,
      Real.log_sqrt hp.le, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    congr 1; ring

private def circlePoint (lab : Fin B → Fin J) (idx : Fin J → Fin (B + 1)) (bin : Fin J) : ℂ :=
  (radius B (histogram lab bin) : ℂ) * rootPhase (idx bin)

private theorem coefficient_bound (hB : 0 < B) (lab : Fin B → Fin J) (mat : Fin J → Fin B → ℂ)
    (hbound : ∀ idx : Fin J → Fin (B + 1),
      ‖∏ col, ∑ bin, circlePoint lab idx bin * mat bin col‖ ≤ 1) :
    ‖fixedCoeff lab mat‖ ≤ Real.exp (binEntropy B (histogram lab) / 2) := by
  let num := Fintype.card (Fin J → Fin (B + 1))
  let term := fun idx => (∏ col, ∑ bin, circlePoint lab idx bin * mat bin col) * extractPhase lab idx
  have he : ∑ idx, term idx =
      (num : ℂ) * (Real.exp (-binEntropy B (histogram lab) / 2) : ℂ) * fixedCoeff lab mat := by
    have hprod (word : Fin B → Fin J) (idx : Fin J → Fin (B + 1)) :
        (∏ col, circlePoint lab idx (word col) * mat (word col) col) * extractPhase lab idx =
        ((∏ col, rootPhase (idx (word col))) * extractPhase lab idx) *
        ((∏ col, (radius B (histogram lab (word col)) : ℂ)) * ∏ col, mat (word col) col) := by
      simp only [circlePoint, prod_mul_distrib]; ring
    unfold term fixedCoeff
    simp_rw [Fintype.prod_sum (κ := fun _ : Fin B => Fin J), sum_mul, hprod]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun word _ => ?_
    rw [← sum_mul, extract_identity, hist_prod word (fun bin => (radius B (histogram lab bin) : ℂ))]
    split
    · rename_i heq
      rw [heq, ← radius_prod hB, Complex.ofReal_prod]
      simp only [Complex.ofReal_pow, num, mul_assoc]
    · simp
  have hnorm : ‖∑ idx, term idx‖ ≤ (num : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans_eq (by simp [num]))
    intro idx _
    simpa only [term, norm_mul, extractPhase, norm_prod, norm_inv, norm_pow, rootPhase,
      norm_eChar, one_pow, inv_one, prod_const_one, mul_one] using hbound idx
  rw [he, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, neg_div, Real.exp_neg, inv_mul_eq_div] at hnorm
  have hnum : (0 : ℝ) < num := by exact_mod_cast Fintype.card_pos
  exact (div_le_one (Real.exp_pos _)).mp ((mul_le_iff_le_one_right hnum).mp hnorm)

private theorem psum_rows (mat : Fin B → Fin B → ℂ) :
    psum mat = ∑ perm : Equiv.Perm (Fin B), ∏ row, mat row (perm row) := by
  unfold psum
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin B)))
    (fun perm => ∏ row, mat row (perm row))]
  refine sum_congr rfl fun perm _ => ?_
  change _ = ∏ row, mat row (perm.symm row)
  rw [← Equiv.prod_comp perm (fun row => mat row (perm.symm row))]
  simp

private theorem psum_swap (mat : Fin B → Fin B → ℂ) (fst snd : Fin B) :
    psum (fun row => mat (Equiv.swap fst snd row)) = psum mat :=
  Equiv.sum_comp (Equiv.mulLeft (Equiv.swap fst snd)) (fun perm => ∏ col, mat (perm col) col)

section Polarization

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]

private theorem max_pair_equal (quad : Space → ℂ) (rest left right : Space) (val : ℂ)
    (hl : ‖left‖ ≤ 1) (hr : ‖right‖ ≤ 1)
    (hpol : quad (left + right) - quad (left - right) = 4 * val)
    (hscale : ∀ (rate : ℝ) vec, quad (rate • vec) = (rate : ℂ) ^ 2 * quad vec)
    (hmax : ∀ vec, ‖vec‖ ≤ 1 → ‖quad vec‖ ≤ ‖val‖)
    (htie : ∀ vec, ‖vec‖ ≤ 1 → ‖quad vec‖ = ‖val‖ →
      ‖rest + (2 : ℝ) • vec‖ ≤ ‖rest + (left + right)‖) : left = right := by
  by_contra hne
  have diag (vec : Space) : ‖quad vec‖ ≤ ‖vec‖ ^ 2 * ‖val‖ := by
    have hu := hmax (‖vec‖⁻¹ • vec) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne vec 0 with he | he
      · simp [he]
      · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)])
    have hid : ‖vec‖ • ‖vec‖⁻¹ • vec = vec := by
      by_cases he : vec = 0
      · simp [he]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he), one_smul]
    have hq := hscale ‖vec‖ (‖vec‖⁻¹ • vec)
    rw [hid] at hq
    rw [hq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have ht := norm_sub_le (quad (left + right)) (quad (left - right))
  rw [hpol, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at ht
  have hpar : ‖left + right‖ ^ 2 + ‖left - right‖ ^ 2 ≤ 4 := by
    rw [parallelogram_law_with_norm ℝ]
    nlinarith [norm_nonneg left, norm_nonneg right]
  have hc := mul_le_mul_of_nonneg_right hpar (norm_nonneg val)
  have hup := diag (left + right)
  have hdown := diag (left - right)
  have hdt := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖left + right‖ < 2 := by nlinarith
  obtain ⟨vec, hv, hq, hrel⟩ : ∃ vec : Space, 0 < ‖vec‖ ∧
      ‖quad vec‖ = ‖vec‖ ^ 2 * ‖val‖ ∧ (left + right = vec ∨ left + right = 0) := by
    by_cases he : left + right = 0
    · exact ⟨left - right, hdt, by linarith, Or.inr he⟩
    · exact ⟨left + right, norm_pos_iff.mpr he, by linarith, Or.inl rfl⟩
  let unit := ‖vec‖⁻¹ • vec
  have hu : ‖unit‖ = 1 := by
    rw [show unit = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
  have hqu : ‖quad unit‖ = ‖val‖ := by
    unfold unit
    rw [hscale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), hq]
    field_simp
  have hp := htie unit hu.le hqu
  have hm := htie (-unit) (by rw [norm_neg, hu]) (by
    rw [← neg_one_smul ℝ unit, hscale]; simpa using hqu)
  rw [smul_neg, ← sub_eq_add_neg] at hm
  have hs := parallelogram_law_with_norm ℝ rest ((2 : ℝ) • unit)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu] at hs
  have hsmall : ‖rest‖ < ‖rest + (left + right)‖ := by
    nlinarith [norm_nonneg (rest + (2 : ℝ) • unit), norm_nonneg (rest - (2 : ℝ) • unit),
      norm_nonneg rest]
  rcases hrel with he | he
  · rw [he] at hp hlt hsmall
    have hcomb : rest + vec = (1 - ‖vec‖ / 2) • rest + (‖vec‖ / 2) • (rest + (2 : ℝ) • unit) := by
      have hid : ‖vec‖ • unit = vec := by
        unfold unit; rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hid]
      module
    have hb := norm_add_le ((1 - ‖vec‖ / 2) • rest) ((‖vec‖ / 2) • (rest + (2 : ℝ) • unit))
    rw [← hcomb, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ‖vec‖ / 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖vec‖ / 2)] at hb
    linarith [mul_lt_mul_of_pos_left hsmall (by linarith : 0 < 1 - ‖vec‖ / 2),
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ‖vec‖ / 2)]
  · rw [he, add_zero] at hsmall; exact lt_irrefl _ hsmall

private def withPair (inputs : Fin B → Space) (fst snd : Fin B) (left right : Space) : Fin B → Space :=
  fun row => if row = fst then left else if row = snd then right else inputs row

private def form (lab : Fin B → Fin J) (ops : Fin J → Fin B → Space →ₗ[ℝ] ℂ)
    (inputs : Fin B → Space) : ℂ := psum (fun row col => ops (lab row) col (inputs row))

private theorem split_pair (lab : Fin B → Fin J) (ops : Fin J → Fin B → Space →ₗ[ℝ] ℂ)
    (inputs : Fin B → Space) {fst snd : Fin B} (hne : fst ≠ snd) (left right : Space) :
    form lab ops (withPair inputs fst snd left right) =
    ∑ perm : Equiv.Perm (Fin B), ops (lab fst) (perm fst) left * ops (lab snd) (perm snd) right *
      ∏ row ∈ (univ.erase fst).erase snd, ops (lab row) (perm row) (inputs row) := by
  rw [form, psum_rows]
  refine sum_congr rfl fun perm _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ fst), ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ snd⟩),
    ← mul_assoc]
  congr 1
  · simp [withPair, hne.symm]
  · refine prod_congr rfl fun row hr => ?_
    simp [withPair, (mem_erase.mp hr).1, (mem_erase.mp (mem_erase.mp hr).2).1]

private theorem form_pair (lab : Fin B → Fin J) (ops : Fin J → Fin B → Space →ₗ[ℝ] ℂ)
    (inputs : Fin B → Space) {fst snd : Fin B} (hne : fst ≠ snd) (he : lab fst = lab snd) :
    let quad := fun vec => form lab ops (withPair inputs fst snd vec vec)
    quad (inputs fst + inputs snd) - quad (inputs fst - inputs snd) = 4 * form lab ops inputs ∧
    ∀ (rate : ℝ) vec, quad (rate • vec) = (rate : ℂ) ^ 2 * quad vec := by
  dsimp only
  have hswap : form lab ops (withPair inputs fst snd (inputs snd) (inputs fst)) = form lab ops inputs := by
    unfold form
    rw [← psum_swap (fun row col => ops (lab row) col (inputs row)) fst snd]
    congr 1; funext row col
    by_cases hf : row = fst
    · simp [hf, withPair, he]
    by_cases hs : row = snd
    · simp [hs, withPair, he, hne.symm]
    simp [withPair, hf, hs, Equiv.swap_apply_of_ne_of_ne hf hs]
  have hid : withPair inputs fst snd (inputs fst) (inputs snd) = inputs := by
    funext row; unfold withPair; split_ifs <;> simp_all only
  constructor
  · calc
      _ = 2 * form lab ops (withPair inputs fst snd (inputs fst) (inputs snd)) +
          2 * form lab ops (withPair inputs fst snd (inputs snd) (inputs fst)) := by
        simp only [split_pair lab ops inputs hne, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun perm _ => ?_
        simp only [map_add, map_sub]; ring
      _ = _ := by rw [hid, hswap]; ring
  · intro rate vec
    rw [split_pair lab ops inputs hne, split_pair lab ops inputs hne, mul_sum]
    refine sum_congr rfl fun perm _ => ?_
    simp only [map_smul, Complex.real_smul]; ring

omit [InnerProductSpace ℝ Space] in
private theorem pair_sum (inputs : Fin B → Space) {fst snd : Fin B} (hne : fst ≠ snd)
    (left right : Space) :
    (∑ row, withPair inputs fst snd left right row) =
      (∑ row ∈ (univ.erase fst).erase snd, inputs row) + (left + right) := by
  rw [← sum_erase_add _ _ (mem_univ fst),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm, mem_univ snd⟩), add_assoc]
  congr 1
  · refine sum_congr rfl fun row hr => ?_
    simp [withPair, (mem_erase.mp hr).1, (mem_erase.mp (mem_erase.mp hr).2).1]
  · simp [withPair, hne.symm, add_comm]

variable [FiniteDimensional ℝ Space]

private theorem polarize (lab : Fin B → Fin J) (ops : Fin J → Fin B → Space →ₗ[ℝ] ℂ)
    (inputs : Fin B → Space) : ∃ common : Fin J → Space, (∀ bin, ‖common bin‖ ≤ 1) ∧
      ‖form lab ops inputs‖ ≤ (∏ row, ‖inputs row‖) * ‖form lab ops (common ∘ lab)‖ := by
  let ball : Set (Fin B → Space) := {vec | ∀ row, ‖vec row‖ ≤ 1}
  have hcompact : IsCompact ball := by
    have hc := isCompact_pi_infinite (s := fun _ : Fin B => Metric.closedBall (0 : Space) 1)
      fun _ => isCompact_closedBall _ _
    simpa only [Metric.mem_closedBall, dist_zero_right] using hc
  have hcont : Continuous (fun vec => ‖form lab ops vec‖) := by
    unfold form psum
    apply Continuous.norm
    refine continuous_finsetSum _ fun perm _ => continuous_finsetProd _ fun col _ => ?_
    exact (ops _ _).continuous_of_finiteDimensional.comp (continuous_apply _)
  obtain ⟨best, hbest, hmax⟩ := hcompact.exists_isMaxOn ⟨0, fun _ => by simp⟩ hcont.continuousOn
  let top := {vec | ‖form lab ops vec‖ = ‖form lab ops best‖}
  have hclosed : IsClosed top := isClosed_eq hcont continuous_const
  obtain ⟨vec, ⟨hv, he⟩, htie⟩ := (hcompact.inter_right hclosed).exists_isMaxOn
    ⟨best, hbest, rfl⟩ (f := fun vec => ‖∑ row, vec row‖) (by fun_prop)
  change ‖form lab ops vec‖ = ‖form lab ops best‖ at he
  have hdiag (fst snd : Fin B) (hsame : lab fst = lab snd) : vec fst = vec snd := by
    by_cases hne : fst = snd
    · rw [hne]
    have hmem (unit : Space) (hu : ‖unit‖ ≤ 1) : withPair vec fst snd unit unit ∈ ball := by
      intro row; unfold withPair; split_ifs <;> first | exact hu | exact hv row
    obtain ⟨hpol, hscale⟩ := form_pair lab ops vec hne hsame
    refine max_pair_equal (fun unit => form lab ops (withPair vec fst snd unit unit))
      (∑ row ∈ (univ.erase fst).erase snd, vec row) _ _ (form lab ops vec) (hv fst) (hv snd)
      hpol hscale (fun unit hu => le_trans (hmax (hmem unit hu)) he.ge) ?_
    intro unit hu heq
    have ht : ‖∑ row, withPair vec fst snd unit unit row‖ ≤ ‖∑ row, vec row‖ :=
      htie (show withPair vec fst snd unit unit ∈ ball ∩ top from ⟨hmem unit hu, heq.trans he⟩)
    have hid : withPair vec fst snd (vec fst) (vec snd) = vec := by
      funext row; unfold withPair; split_ifs <;> simp_all only
    have hsum := pair_sum vec hne (vec fst) (vec snd)
    rw [hid] at hsum
    rw [pair_sum vec hne, hsum, ← two_smul ℝ] at ht
    exact ht
  have hex (bin : Fin J) : ∃ unit : Space, ‖unit‖ ≤ 1 ∧ ∀ row, lab row = bin → unit = vec row := by
    by_cases hh : ∃ row, lab row = bin
    · obtain ⟨row, hr⟩ := hh
      exact ⟨vec row, hv row, fun idx hi => hdiag row idx (hr.trans hi.symm)⟩
    · exact ⟨0, by simp, fun row hr => False.elim (hh ⟨row, hr⟩)⟩
  choose common hunit hcommon using hex
  refine ⟨common, hunit, ?_⟩
  let normalized := fun row => ‖inputs row‖⁻¹ • inputs row
  have hn : normalized ∈ ball := by
    intro row
    by_cases hz : inputs row = 0
    · simp [normalized, hz]
    · simp [normalized, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hid (row) : ‖inputs row‖ • normalized row = inputs row := by
    by_cases hz : inputs row = 0
    · simp [normalized, hz]
    · rw [show normalized row = _ from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have hform : form lab ops inputs = (∏ row, (‖inputs row‖ : ℂ)) * form lab ops normalized := by
    rw [form, form, psum_rows, psum_rows, mul_sum]
    refine sum_congr rfl fun perm _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun row _ => ?_
    rw [← Complex.real_smul, ← map_smul, hid]
  rw [show common ∘ lab = vec from funext fun row => hcommon _ row rfl, he, hform, norm_mul, norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hmax hn) (prod_nonneg fun _ _ => norm_nonneg _)

private theorem energy_product (val : Fin B → ℝ) {loss : ℝ}
    (hval : ∀ idx, 0 ≤ val idx) (hs : ∑ idx, val idx ^ 2 ≤ (B : ℝ) + loss) :
    ∏ idx, val idx ≤ Real.exp (loss / 2) := by
  have hp (idx) : val idx ≤ Real.exp ((val idx ^ 2 - 1) / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (val idx - 1)]
  refine (prod_le_prod₀ (fun idx _ => hval idx) (fun idx _ => hp idx)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, ← sum_div, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

private theorem entropy_of_synthesis (hB : 0 < B) (lab : Fin B → Fin J)
    (ops : Fin J → Fin B → Space →ₗ[ℝ] ℂ) (inputs : Fin B → Space) {loss : ℝ}
    (hcost : ∑ row, ‖inputs row‖ ^ 2 ≤ (B : ℝ) + loss)
    (hsynth : ∀ (unit : Fin J → Space), (∀ bin, ‖unit bin‖ ≤ 1) →
      ∀ idx : Fin J → Fin (B + 1),
      ∑ col, ‖∑ bin, circlePoint lab idx bin * ops bin col (unit bin)‖ ^ 2 ≤ (B : ℝ)) :
    ‖(B.factorial : ℂ)⁻¹ * form lab ops inputs‖ ≤
      Real.exp (-binEntropy B (histogram lab) / 2 + (loss / 2 + J * (1 + Real.log B))) := by
  obtain ⟨unit, hu, hpol⟩ := polarize lab ops inputs
  let mat := fun bin col => ops bin col (unit bin)
  have hcoef := coefficient_bound hB lab mat (fun idx => by
    rw [norm_prod]
    have hh := energy_product (fun col => ‖∑ bin, circlePoint lab idx bin * mat bin col‖) (loss := 0)
      (fun _ => norm_nonneg _) (by rw [add_zero]; exact hsynth unit hu idx)
    simpa using hh)
  have hm := multinomial_entropy_lower hB (histogram lab) (sum_histogram lab)
  have hp : 0 < ∏ bin, ((histogram lab bin).factorial : ℝ) :=
    prod_pos fun _ _ => factorial_pos_real _
  have hf := factorial_pos_real B
  have hdiag : form lab ops (unit ∘ lab) =
      (∏ bin, ((histogram lab bin).factorial : ℂ)) * fixedCoeff lab mat := psum_by_counts lab mat
  rw [hdiag, norm_mul, norm_prod] at hpol
  simp only [Complex.norm_natCast] at hpol
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_iff₀ hf]
  refine hpol.trans ((mul_le_mul (energy_product _ (fun _ => norm_nonneg _) hcost)
    (mul_le_mul_of_nonneg_left hcoef hp.le) (by positivity) (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hm) (Real.exp_pos _).le)
  rw [← mul_assoc, mul_right_comm, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

end Polarization

private def mesh (idx : Fin B) : ℝ := (idx.val : ℝ) / B

private def basisChar (idx col : Fin B) : ℂ := eChar ((col.val : ℝ) * mesh idx)

private def series (coef : Fin B → ℂ) (col : Fin B) : ℂ :=
  ∑ idx, coef idx * basisChar idx col

private def waveCoeff (arg : ℝ) (idx : Fin B) : ℂ :=
  (B : ℂ)⁻¹ * ∑ col : Fin B, eChar ((col.val : ℝ) * (arg - mesh idx))

private theorem basis_symm (idx col : Fin B) : basisChar idx col = basisChar col idx := by
  unfold basisChar mesh; congr 1; ring

private theorem basis_ortho (idx alt : Fin B) :
    (∑ col : Fin B, basisChar idx col * conj (basisChar alt col)) =
      if idx = alt then (B : ℂ) else 0 := by
  have he (col : Fin B) : basisChar idx col * conj (basisChar alt col) =
      eChar ((col.val : ℝ) * ((↑idx.val - ↑alt.val : ℤ) : ℝ) / B) := by
    rw [basisChar, basisChar, eChar_conj, ← eChar_add]
    unfold mesh; congr 1; push_cast; ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun col => eChar ((col : ℝ) * ((↑idx.val - ↑alt.val : ℤ) : ℝ) / B)),
    sum_eChar_zmod B (Nat.zero_lt_of_lt idx.isLt)]
  have iff : (B : ℤ) ∣ (↑idx.val - ↑alt.val : ℤ) ↔ idx = alt := by
    constructor
    · intro hd
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · rintro rfl; simp
  simp only [iff]

private theorem wave_inverse (arg : ℝ) (col : Fin B) :
    series (waveCoeff arg) col = eChar ((col.val : ℝ) * arg) := by
  have hb : 0 < B := Nat.zero_lt_of_lt col.isLt
  have he (idx src : Fin B) : eChar ((src.val : ℝ) * (arg - mesh idx)) * basisChar idx col =
      eChar ((src.val : ℝ) * arg) * (basisChar col idx * conj (basisChar src idx)) := by
    rw [basis_symm col, basis_symm src, basisChar, basisChar, eChar_conj, ← eChar_add,
      ← eChar_add, ← eChar_add]
    congr 1; ring
  unfold series waveCoeff
  simp_rw [mul_assoc, sum_mul, he, ← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, basis_ortho]
  simp [mul_ite]
  field_simp [show (B : ℂ) ≠ 0 by exact_mod_cast hb.ne']

private theorem series_energy (coef : Fin B → ℂ) :
    ∑ col, ‖series coef col‖ ^ 2 = (B : ℝ) * ∑ idx, ‖coef idx‖ ^ 2 := by
  have he (col : Fin B) : ((‖series coef col‖ ^ 2 : ℝ) : ℂ) =
      ∑ idx, ∑ alt, (coef idx * conj (coef alt)) * (basisChar idx col * conj (basisChar alt col)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, series, map_sum, sum_mul]
    refine sum_congr rfl fun idx _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun alt _ => ?_
    rw [map_mul, mul_mul_mul_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun idx _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, basis_ortho]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

private theorem wave_energy_one (hb : 0 < B) (arg : ℝ) :
    ∑ idx : Fin B, ‖waveCoeff arg idx‖ ^ 2 = 1 := by
  have he := series_energy (B := B) (waveCoeff arg)
  simp only [wave_inverse, norm_eChar, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at he
  exact (mul_eq_left₀ (by positivity : (B : ℝ) ≠ 0)).mp he.symm

def gapDist (arg ref : ℝ) := |arg - ref - (round (arg - ref) : ℝ)|

private theorem wave_pointwise (arg : ℝ) (idx : Fin B) :
    ‖waveCoeff arg idx‖ ≤ 1 ∧
    ‖waveCoeff arg idx‖ * ((B : ℝ) * gapDist arg (mesh idx)) ≤ 1 / 2 := by
  have hb : 0 < B := Nat.zero_lt_of_lt idx.isLt
  have hb' : (0 : ℝ) < B := by positivity
  let delta := arg - mesh idx - (round (arg - mesh idx) : ℝ)
  have he (col : Fin B) : eChar ((col.val : ℝ) * (arg - mesh idx)) = eChar ((col.val : ℝ) * delta) := by
    unfold delta
    rw [mul_sub _ (arg - _) _, sub_eq_add_neg (_ * _) _, eChar_add, eChar_neg,
      ← Int.cast_natCast (R := ℝ) col.val,
      ← Int.cast_mul, eChar_int, inv_one, mul_one]
  have ht : ‖waveCoeff arg idx‖ ≤ 1 := by
    rw [waveCoeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hb']
    exact (norm_sum_le _ _).trans (by simp [norm_eChar])
  refine ⟨ht, ?_⟩
  change ‖waveCoeff arg idx‖ * ((B : ℝ) * |delta|) ≤ 1 / 2
  rcases eq_or_lt_of_le (abs_nonneg delta) with hz | hp
  · rw [← hz]; norm_num
  have hs : eChar delta * (∑ col : Fin B, eChar ((col.val : ℝ) * delta)) =
      ∑ pos ∈ Icc 1 B, eChar ((pos : ℝ) * delta) := by
    rw [mul_sum]
    refine sum_bij (fun col _ => col.val + 1) ?_ ?_ ?_ ?_
    · intro col _; rw [mem_Icc]; omega
    · intro col _ alt _ heq; omega
    · intro pos hpos; rw [mem_Icc] at hpos
      exact ⟨⟨pos - 1, by omega⟩, mem_univ _, by simp; omega⟩
    · intro col _; rw [← eChar_add]; congr 1; push_cast; ring
  have hu := norm_geom_sum_eChar_le B delta hp (abs_sub_round _)
  rw [← hs, norm_mul, norm_eChar, one_mul, le_div_iff₀ (by positivity)] at hu
  rw [waveCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  simp_rw [he]
  field_simp
  linarith

section Bins

open scoped Fin.CommRing

variable [NeZero J]

def binOf (origin arg : ℝ) : Fin J := (⌊(J : ℝ) * (arg - origin)⌋ : ℤ)

def binCounts (origin : ℝ) (phase : Fin B → ℝ) : Fin J → ℕ :=
  histogram fun row => binOf origin (phase row)

theorem binOf_add_int (origin arg : ℝ) (shift : ℤ) :
    binOf (J := J) origin (arg + shift) = binOf origin arg := by
  unfold binOf
  rw [show (J : ℝ) * (arg + shift - origin) = (J : ℝ) * (arg - origin) +
    (((J : ℤ) * shift : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  simp

theorem binOf_eq_phaseBin (origin arg : ℝ) : binOf (J := J) origin arg =
    phaseBin J (NeZero.pos J) (arg - origin) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  let bin := phaseBin J (NeZero.pos J) (arg - origin)
  obtain ⟨hl, hr⟩ := (phaseBin_eq_iff (NeZero.pos J) (arg - origin) bin).mp rfl
  rw [div_le_iff₀ hj, mul_comm] at hl
  rw [lt_div_iff₀ hj, mul_comm, Nat.cast_add, Nat.cast_one] at hr
  have he : ⌊(J : ℝ) * Int.fract (arg - origin)⌋ = (bin.val : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨hl, hr⟩
  unfold binOf
  rw [show (J : ℝ) * (arg - origin) = (J : ℝ) * Int.fract (arg - origin) +
      (((J : ℤ) * ⌊arg - origin⌋ : ℤ) : ℝ) by unfold Int.fract; push_cast; ring,
    Int.floor_add_intCast, he]
  simp [bin]

theorem binOf_close {origin arg ref : ℝ} (he : binOf (J := J) origin arg = binOf origin ref) :
    ∃ shift : ℤ, |arg - ref - (shift : ℝ)| < (J : ℝ)⁻¹ := by
  rw [binOf_eq_phaseBin, binOf_eq_phaseBin] at he
  let bin := phaseBin J (NeZero.pos J) (ref - origin)
  obtain ⟨ha, hb⟩ := (phaseBin_eq_iff (NeZero.pos J) (arg - origin) bin).mp he
  obtain ⟨hc, hd⟩ := (phaseBin_eq_iff (NeZero.pos J) (ref - origin) bin).mp rfl
  refine ⟨⌊arg - origin⌋ - ⌊ref - origin⌋, ?_⟩
  simp only [Nat.cast_add, Nat.cast_one, add_div, one_div, Int.fract] at ha hb hc hd
  rw [Int.cast_sub, abs_lt]; constructor <;> linarith

def gridOrigin (B J pos : ℕ) : ℝ := (((B : ℝ) - 1) / B - (pos : ℝ) / B) / J

omit [NeZero J] in
theorem gridOrigin_mem (hj' : 0 < J) {pos : ℕ} (hp : pos < B) :
    0 ≤ gridOrigin B J pos ∧ gridOrigin B J pos < (J : ℝ)⁻¹ := by
  have hb : 0 < B := Nat.zero_lt_of_lt hp
  have hs : (pos : ℝ) + 1 ≤ B := by exact_mod_cast hp
  have hj : (0 : ℝ) < J := by positivity
  unfold gridOrigin
  rw [← sub_div, ← one_div (J : ℝ)]
  exact ⟨by exact div_nonneg (div_nonneg (by linarith) (by positivity)) hj.le,
    (div_lt_div_iff_of_pos_right hj).mpr ((div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) pos]))⟩

def steps (left right : Fin J) : ℕ := min (left - right).val (right - left).val

private theorem steps_int_le (num alt : ℤ) :
    (steps (num : Fin J) (alt : Fin J) : ℝ) ≤ |(num : ℝ) - alt| := by
  have forward (fst snd : ℤ) (hle : snd ≤ fst) :
      (((fst : Fin J) - (snd : Fin J)).val : ℝ) ≤ (fst : ℝ) - snd := by
    rw [← Int.cast_sub, ← Int.cast_sub, ← Int.toNat_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Int.cast_natCast, Fin.val_natCast]
    exact_mod_cast Nat.mod_le (fst - snd).toNat J
  rcases le_total alt num with hn | hn
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn : (alt : ℝ) ≤ num))]
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (forward num alt hn)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn : (num : ℝ) ≤ alt))]
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (forward alt num hn)

private theorem floor_dist (arg ref : ℝ) : |(⌊arg⌋ : ℝ) - ⌊ref⌋| ≤ |arg - ref| + 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le arg, Int.floor_le ref,
    Int.lt_floor_add_one arg, Int.lt_floor_add_one ref, le_abs_self (arg - ref), neg_le_abs (arg - ref)]

private theorem steps_le (origin arg ref : ℝ) :
    (steps (binOf (J := J) origin arg) (binOf origin ref) : ℝ) ≤
      J * gapDist arg ref + 1 := by
  rw [← binOf_add_int origin ref (round (arg - ref))]
  refine (steps_int_le (J := J) _ _).trans ((floor_dist _ _).trans_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    show arg - origin - (ref + ↑(round (arg - ref)) - origin) = arg - ref - ↑(round (arg - ref)) by ring]
  rfl

private theorem sum_floor_distance (arg ref : ℝ) (num : ℕ) :
    ∑ pos ∈ range num, |(⌊arg + (pos : ℝ) / num⌋ : ℝ) - ⌊ref + (pos : ℝ) / num⌋| ≤
      (num : ℝ) * |arg - ref| + 1 := by
  have he (arg : ℝ) : (∑ pos ∈ range num, (⌊arg + (pos : ℝ) / num⌋ : ℝ)) =
      (⌊(num : ℝ) * arg⌋ : ℝ) := by rw [← Int.cast_sum, Int.sum_floor_add_div]
  have hp (arg ref : ℝ) (hle : ref ≤ arg) :
      (∑ pos ∈ range num, |(⌊arg + (pos : ℝ) / num⌋ : ℝ) - ⌊ref + (pos : ℝ) / num⌋|) ≤
        (num : ℝ) * |arg - ref| + 1 := by
    have hpos (pos : ℕ) : (⌊ref + (pos : ℝ) / num⌋ : ℝ) ≤ ⌊arg + (pos : ℝ) / num⌋ :=
      Int.cast_le.mpr (Int.floor_mono (add_le_add_left hle _))
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hpos _))]
    rw [sum_sub_distrib, he, he]
    refine (le_abs_self _).trans ((floor_dist _ _).trans_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rcases le_total ref arg with hle | hle
  · exact hp _ _ hle
  · simpa only [abs_sub_comm] using hp ref arg hle

theorem translated_steps_sum (B : ℕ) (arg ref : ℝ) :
    ∑ pos ∈ range B, (steps (binOf (J := J) (gridOrigin B J pos) arg)
      (binOf (gridOrigin B J pos) ref) : ℝ) ≤ (B : ℝ) * (J * gapDist arg ref) + 1 := by
  let shift := round (arg - ref)
  let base := fun val : ℝ => (J : ℝ) * val - ((B : ℝ) - 1) / B
  have he (val : ℝ) (pos : ℕ) : (J : ℝ) * (val - gridOrigin B J pos) = base val + (pos : ℝ) / B := by
    unfold gridOrigin base
    rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne J) : (J : ℝ) ≠ 0)]; ring
  refine le_trans ?_ ((sum_floor_distance (base arg) (base (ref + shift)) B).trans_eq ?_)
  · refine sum_le_sum fun pos _ => ?_
    rw [← binOf_add_int _ ref shift, binOf, binOf, he, he]
    exact steps_int_le _ _
  · rw [show base arg - base (ref + shift) = (J : ℝ) * (arg - ref - shift) by unfold base; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rfl

private theorem binOf_mesh (idx : Fin J) : binOf 0 (mesh idx) = idx := by
  rw [binOf, mesh, sub_zero, mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne J) : (J : ℝ) ≠ 0)]
  simp

end Bins

private def harmonicCap (num : ℕ) := 1 + Real.log num

private theorem harmonicCap_pos (num : ℕ) : 0 < harmonicCap num := by
  rcases Nat.eq_zero_or_pos num with he | hp
  · simp [he, harmonicCap]
  · exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by exact_mod_cast hp))

private def tailWeight (num : ℕ) : ℝ := ((num : ℝ) + 1)⁻¹

private theorem tailWeight_sum [NeZero J] (center : Fin J) :
    (∑ bin, tailWeight (steps bin center)) ≤ 2 * harmonicCap J := by
  let wt := fun bin : Fin J => tailWeight bin.val
  have hh : (∑ bin, wt bin) ≤ harmonicCap J := by
    unfold wt
    rw [Fin.sum_univ_eq_sum_range tailWeight]
    simpa [tailWeight, harmonic, harmonicCap] using harmonic_le_one_add_log J
  have he (bin : Fin J) : tailWeight (steps bin center) ≤ wt (bin - center) + wt (center - bin) := by
    unfold steps wt
    rcases le_total (bin - center).val (center - bin).val with hle | hle
    · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by unfold tailWeight; positivity)
    · rw [min_eq_right hle]; exact le_add_of_nonneg_left (by unfold tailWeight; positivity)
  refine (sum_le_sum (s := univ) (fun bin _ => he bin)).trans ?_
  have ha : (∑ bin, wt (bin - center)) = ∑ bin, wt bin := (Equiv.subRight center).sum_comp wt
  have hb : (∑ bin, wt (center - bin)) = ∑ bin, wt bin := (Equiv.subLeft center).sum_comp wt
  rw [sum_add_distrib, ha, hb]
  linarith

private theorem wave_mass (hb : 0 < B) (arg : ℝ) :
    (∑ idx : Fin B, ‖waveCoeff arg idx‖) ≤ 6 * harmonicCap B := by
  let : NeZero B := ⟨hb.ne'⟩
  let center : Fin B := binOf 0 arg
  have he (idx : Fin B) : ‖waveCoeff arg idx‖ ≤ 3 * tailWeight (steps idx center) := by
    obtain ⟨hu, ht⟩ := wave_pointwise arg idx
    have hd := steps_le (J := B) 0 arg (mesh idx)
    rw [binOf_mesh, show steps (binOf (J := B) 0 arg) idx = steps idx center from min_comm _ _] at hd
    rw [tailWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (waveCoeff arg idx))]
  refine (sum_le_sum (s := univ) (fun idx _ => he idx)).trans ?_
  rw [← mul_sum]
  linarith [tailWeight_sum center]

private theorem wave_distance (hb : 0 < B) (arg : ℝ) :
    (∑ idx : Fin B, ‖waveCoeff arg idx‖ ^ 2 * (B * gapDist arg (mesh idx))) ≤
      3 * harmonicCap B := by
  have he (idx : Fin B) : ‖waveCoeff arg idx‖ ^ 2 * (B * gapDist arg (mesh idx)) ≤
      ‖waveCoeff arg idx‖ / 2 := by
    linarith [mul_le_mul_of_nonneg_left (wave_pointwise arg idx).2 (norm_nonneg (waveCoeff arg idx))]
  refine (sum_le_sum (s := univ) (fun idx _ => he idx)).trans ?_
  rw [← sum_div]; linarith [wave_mass hb arg]

private def weight [NeZero J] (slack : ℝ) (bin center : Fin J) : ℝ :=
  (if bin = center then 1 - slack else 0) +
    slack / (2 * harmonicCap J) * tailWeight (steps bin center)

section Weights

variable [NeZero J] {slack : ℝ}

private theorem weight_pos (hs : 0 < slack) (hl : slack < 1) (bin center : Fin J) :
    0 < weight slack bin center := by
  have hh := harmonicCap_pos J
  unfold weight tailWeight
  apply add_pos_of_nonneg_of_pos
  · split <;> linarith
  · positivity

private theorem weight_sum_le (hs : 0 < slack) (center : Fin J) :
    (∑ bin, weight slack bin center) ≤ 1 := by
  have hh := harmonicCap_pos J
  unfold weight
  rw [sum_add_distrib, ← mul_sum]
  have ha : (∑ bin : Fin J, if bin = center then 1 - slack else 0) = 1 - slack := by simp
  rw [ha]
  have he := mul_le_mul_of_nonneg_left (tailWeight_sum center)
    (by positivity : 0 ≤ slack / (2 * harmonicCap J))
  rw [div_mul_cancel₀ _ (by positivity)] at he
  linarith

private theorem weight_inv_le (hs : 0 < slack) (hl : slack < 1) (bin center : Fin J) :
    (weight slack bin center)⁻¹ ≤ (1 - slack)⁻¹ + 4 * harmonicCap J / slack * steps bin center := by
  have hh := harmonicCap_pos J
  have hd : 0 < 1 - slack := by linarith
  by_cases he : bin = center
  · refine le_add_of_le_of_nonneg (inv_anti₀ hd ?_) (by positivity)
    simp only [weight, he, ↓reduceIte, le_add_iff_nonneg_right, tailWeight]
    positivity
  · have hp : 1 ≤ steps bin center := by
      have ha : (bin - center).val ≠ 0 := fun hz => he (sub_eq_zero.mp (Fin.ext hz))
      have hb : (center - bin).val ≠ 0 := fun hz => he (sub_eq_zero.mp (Fin.ext hz)).symm
      unfold steps; omega
    have hp' : (1 : ℝ) ≤ steps bin center := by exact_mod_cast hp
    refine le_add_of_nonneg_of_le (by positivity) ?_
    simp only [weight, he, ↓reduceIte, zero_add, tailWeight, mul_inv_rev, inv_inv, inv_div]
    field_simp
    nlinarith

end Weights

def synthesisLoss (B J : ℕ) (slack : ℝ) : ℝ :=
  (B : ℝ) * (1 - slack)⁻¹ + 4 * (1 + Real.log J) / slack *
    (J * (3 * (1 + Real.log B)) + 1) - B

def synthesisErr (B J : ℕ) (slack : ℝ) : ℝ :=
  synthesisLoss B J slack / 2 + J * (1 + Real.log B)

private abbrev Spectrum (B : ℕ) := EuclideanSpace ℂ (Fin B)

section Synthesis

variable [NeZero J] {slack : ℝ}

private def multiplier (origin slack : ℝ) (bin : Fin J) (idx : Fin B) : ℝ :=
  Real.sqrt (weight slack bin (binOf origin (mesh idx)))

private def synthOp (origin slack : ℝ) (bin : Fin J) (col : Fin B) : Spectrum B →ₗ[ℝ] ℂ where
  toFun input := series (fun idx => (multiplier origin slack bin idx : ℂ) * input idx) col
  map_add' left right := by simp [series, mul_add, add_mul, sum_add_distrib]
  map_smul' rate input := by
    simp only [series, PiLp.smul_apply, Complex.real_smul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun idx _ => ?_
    ring

private def preimageVec (J : ℕ) [NeZero J] (origin slack arg : ℝ) : Spectrum B :=
  WithLp.toLp 2 fun idx : Fin B => waveCoeff arg idx /
    (multiplier origin slack (binOf (J := J) origin arg) idx : ℂ)

def rowSynthesisCost (B J : ℕ) [NeZero J] (origin slack arg : ℝ) : ℝ :=
  ‖preimageVec (B := B) J origin slack arg‖ ^ 2

private theorem synth_preimage (hs : 0 < slack) (hl : slack < 1) (origin arg : ℝ) (col : Fin B) :
    synthOp origin slack (binOf (J := J) origin arg) col (preimageVec J origin slack arg) =
      eChar ((col.val : ℝ) * arg) := by
  rw [← wave_inverse arg col]
  change series _ col = _
  congr 1; funext idx
  have hp := Real.sqrt_pos.mpr (weight_pos hs hl (binOf (J := J) origin arg) (binOf origin (mesh idx)))
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

private theorem cost_eq (hs : 0 < slack) (hl : slack < 1) (origin arg : ℝ) :
    rowSynthesisCost B J origin slack arg = ∑ idx : Fin B, ‖waveCoeff arg idx‖ ^ 2 *
      (weight slack (binOf (J := J) origin arg) (binOf origin (mesh idx)))⁻¹ := by
  rw [rowSynthesisCost, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun idx _ => ?_
  simp only [preimageVec, WithLp.ofLp_toLp, multiplier]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (weight_pos hs hl _ _).le, div_eq_mul_inv]

private theorem row_cost_sum (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1) (arg : ℝ) :
    (∑ pos ∈ range B, rowSynthesisCost B J (gridOrigin B J pos) slack arg) ≤
      (B : ℝ) + synthesisLoss B J slack := by
  let factor := 4 * harmonicCap J / slack
  have hh := harmonicCap_pos J
  have hf : 0 ≤ factor := by unfold factor; positivity
  let bill := fun idx : Fin B =>
    ((B : ℝ) * (1 - slack)⁻¹ + factor) * ‖waveCoeff arg idx‖ ^ 2 +
      factor * J * (‖waveCoeff arg idx‖ ^ 2 * (B * gapDist arg (mesh idx)))
  have point (idx : Fin B) :
      (∑ pos ∈ range B, ‖waveCoeff arg idx‖ ^ 2 * (weight slack
        (binOf (J := J) (gridOrigin B J pos) arg) (binOf (gridOrigin B J pos) (mesh idx)))⁻¹) ≤
        bill idx := by
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := range B) (fun pos _ =>
      weight_inv_le hs hl (binOf (J := J) (gridOrigin B J pos) arg)
        (binOf (gridOrigin B J pos) (mesh idx)))) (sq_nonneg _)) ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (translated_steps_sum (J := J) B arg (mesh idx)) hf) _)
      (sq_nonneg _)) ?_
    unfold bill factor; exact le_of_eq (by ring)
  simp_rw [cost_eq hs hl]
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun idx _ => point idx)).trans ?_
  unfold bill
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, wave_energy_one hb]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (wave_distance hb arg)
    (by positivity : 0 ≤ factor * (J : ℝ))) _).trans_eq ?_
  unfold synthesisLoss factor harmonicCap; ring

theorem synthesis_grid_average (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1) (phase : Fin B → ℝ) :
    ∃ pos : Fin B, (∑ row, rowSynthesisCost B J (gridOrigin B J pos.val) slack (phase row)) ≤
      (B : ℝ) + synthesisLoss B J slack := by
  have hle : (∑ pos ∈ range B, ∑ row, rowSynthesisCost B J (gridOrigin B J pos) slack (phase row)) ≤
      ∑ _pos ∈ range B, ((B : ℝ) + synthesisLoss B J slack) := by
    rw [sum_comm]
    refine (sum_le_sum (fun row _ => row_cost_sum (J := J) hb hs hl (phase row))).trans_eq ?_
    simp
  obtain ⟨pos, hp, hc⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hb.ne') hle
  exact ⟨⟨pos, mem_range.mp hp⟩, hc⟩

private theorem synth_column (hs : 0 < slack) (hl : slack < 1) (origin : ℝ)
    (scalar : Fin J → ℂ) (input : Fin J → Spectrum B) (idx : Fin B) :
    ‖∑ bin, (multiplier origin slack bin idx : ℂ) * (scalar bin * input bin idx)‖ ^ 2 ≤
      ∑ bin, ‖scalar bin‖ ^ 2 * ‖input bin idx‖ ^ 2 := by
  let center : Fin J := binOf origin (mesh idx)
  have hm (bin : Fin J) : ‖(multiplier origin slack bin idx : ℂ)‖ ^ 2 = weight slack bin center := by
    rw [Complex.norm_real, multiplier, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (weight_pos hs hl _ _).le]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp_rw [norm_mul]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun bin : Fin J => ‖(multiplier origin slack bin idx : ℂ)‖)
    (fun bin => ‖scalar bin‖ * ‖input bin idx‖)
  simp_rw [hm, mul_pow] at hc
  exact hc.trans (mul_le_of_le_one_left (by positivity) (weight_sum_le hs center))

private theorem synthesis_contraction (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1) (origin : ℝ)
    (lab : Fin B → Fin J) (input : Fin J → Spectrum B) (hu : ∀ bin, ‖input bin‖ ≤ 1)
    (choice : Fin J → Fin (B + 1)) :
    (∑ col : Fin B, ‖∑ bin, circlePoint lab choice bin * synthOp origin slack bin col (input bin)‖ ^ 2) ≤
      (B : ℝ) := by
  let scalar := circlePoint lab choice
  let coef := fun idx : Fin B => ∑ bin, (multiplier origin slack bin idx : ℂ) *
    (scalar bin * input bin idx)
  have he (col : Fin B) : (∑ bin, circlePoint lab choice bin * synthOp origin slack bin col (input bin)) =
      series coef col := by
    change (∑ bin, scalar bin * series (fun idx => (multiplier origin slack bin idx : ℂ) * input bin idx) col) = _
    unfold series coef
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hsc : ∑ bin, ‖scalar bin‖ ^ 2 = 1 := by
    simp only [scalar, circlePoint, norm_mul, rootPhase, norm_eChar, mul_one, Complex.norm_real,
      radius, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity :
        0 ≤ (histogram lab _ : ℝ) / B)]
    rw [← sum_div, ← Nat.cast_sum, sum_histogram, div_self (by positivity)]
  simp_rw [he]
  rw [series_energy]
  apply mul_le_of_le_one_right (by positivity)
  refine (sum_le_sum (s := univ) (fun idx _ => synth_column hs hl origin scalar input idx)).trans ?_
  rw [sum_comm, ← hsc]
  refine sum_le_sum fun bin _ => ?_
  rw [← mul_sum, ← EuclideanSpace.norm_sq_eq]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hu bin))

end Synthesis

theorem permMean_progression (phase : Fin B → ℝ) (offset : Fin B → ℕ) (start stride : ℕ)
    (hap : ∀ col, offset col = start + col.val * stride) :
    permMean phase offset = (∏ row, eChar (phase row * start)) *
      permMean (fun row => phase row * stride) Fin.val := by
  unfold permMean
  rw [mul_left_comm _ (_ : ℂ)⁻¹ _]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun perm _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun row _ => ?_
  rw [hap, ← eChar_add]; congr 1; push_cast; ring

section Progressions

variable [NeZero J] {slack : ℝ}

theorem permMean_entropy_of_cost (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1)
    (phase : Fin B → ℝ) (origin : ℝ)
    (hc : ∑ row, rowSynthesisCost B J origin slack (phase row) ≤ (B : ℝ) + synthesisLoss B J slack) :
    ‖permMean phase Fin.val‖ ≤
      Real.exp (-binEntropy B (binCounts (J := J) origin phase) / 2 + synthesisErr B J slack) := by
  let lab := fun row => binOf (J := J) origin (phase row)
  let input := fun row => preimageVec (B := B) J origin slack (phase row)
  have he : permMean phase Fin.val = (B.factorial : ℂ)⁻¹ * form lab (synthOp origin slack) input := by
    rw [permMean, form, psum_rows]
    congr 1
    refine sum_congr rfl fun perm _ => prod_congr rfl fun row _ => ?_
    rw [mul_comm]
    exact (synth_preimage (J := J) hs hl origin (phase row) (perm row)).symm
  rw [he]
  exact entropy_of_synthesis hb lab (synthOp origin slack) input (loss := synthesisLoss B J slack) hc
    (synthesis_contraction hb hs hl origin lab)

theorem permMean_entropy_grid (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1)
    (phase : Fin B → ℝ) (offset : Fin B → ℕ) (start stride : ℕ)
    (hap : ∀ col, offset col = start + col.val * stride) :
    ∃ pos : Fin B, ‖permMean phase offset‖ ≤ Real.exp
      (-binEntropy B (binCounts (J := J) (gridOrigin B J pos.val) (fun row => phase row * stride)) / 2 +
        synthesisErr B J slack) := by
  obtain ⟨pos, hc⟩ := synthesis_grid_average (J := J) hb hs hl (fun row => phase row * stride)
  refine ⟨pos, ?_⟩
  rw [permMean_progression phase offset start stride hap, norm_mul, norm_prod]
  simp only [norm_eChar, prod_const_one, one_mul]
  exact permMean_entropy_of_cost hb hs hl _ _ hc

theorem permMean_entropy (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1)
    (phase : Fin B → ℝ) (offset : Fin B → ℕ) (start stride : ℕ)
    (hap : ∀ col, offset col = start + col.val * stride) :
    ∃ origin : ℝ, 0 ≤ origin ∧ origin < (J : ℝ)⁻¹ ∧ ‖permMean phase offset‖ ≤ Real.exp
      (-binEntropy B (binCounts (J := J) origin (fun row => phase row * stride)) / 2 +
        synthesisErr B J slack) := by
  obtain ⟨pos, he⟩ := permMean_entropy_grid (J := J) hb hs hl phase offset start stride hap
  obtain ⟨hlo, hhi⟩ := gridOrigin_mem (NeZero.pos J) pos.isLt
  exact ⟨_, hlo, hhi, he⟩

end Progressions

section Histograms

variable {Row Freq Hdr Sym : Type*} [Fintype Hdr] [Fintype Sym] [DecidableEq Sym]
  {rows : Finset Row} {sample : ℕ} {freqs : Finset Freq}

def labelProb (rows : Finset Row) (labels : Row → Sym) (sym : Sym) : ℝ :=
  ((rows.filter fun row => labels row = sym).card : ℝ) / rows.card

def fullEntropy (rows : Finset Row) (labels : Row → Sym) : ℝ :=
  ∑ row ∈ rows, -Real.log (labelProb rows labels (labels row))

theorem binEntropy_eq_fullEntropy (lab : Fin B → Fin J) :
    binEntropy B (histogram lab) = fullEntropy univ lab := by
  rw [fullEntropy, ← sum_fiberwise univ lab]
  refine sum_congr rfl fun bin _ => ?_
  have he : ∀ row ∈ univ.filter (fun row => lab row = bin),
      -Real.log (labelProb univ lab (lab row)) = -Real.log (labelProb univ lab bin) := by
    intro row hr; rw [(mem_filter.mp hr).2]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  have hp : labelProb univ lab bin = (histogram lab bin : ℝ) / B := by
    simp [labelProb, histogram]
  rw [hp]
  change _ = (histogram lab bin : ℝ) * _
  split
  · rename_i hz; simp [hz]
  · rw [← Real.log_inv, inv_div]

theorem sampled_histogram_coding (hn : 0 < rows.card) (hm : 0 < sample) (hle : sample ≤ rows.card)
    (rel : Finset Row → Prop) [DecidablePred rel] (hdr : Freq → Hdr) (lab : Freq → Row → Sym)
    (hsame : ∀ fst ∈ freqs, ∀ snd ∈ freqs, hdr fst = hdr snd →
      labelProb rows (lab fst) = labelProb rows (lab snd))
    (hhalf : (rows.powersetCard sample).card ≤ 2 * ((rows.powersetCard sample).filter rel).card)
    (hinj : ∀ chosen ∈ rows.powersetCard sample, rel chosen →
      Set.InjOn (fun freq => (hdr freq, fun row : ↥chosen => lab freq row)) ↑freqs) :
    (∑ freq ∈ freqs, Real.exp (-2 * ((sample : ℝ) / rows.card) * fullEntropy rows (lab freq))) ≤
      Fintype.card Hdr := by
  let prob := fun (head : Hdr) (_row : Row) =>
    if he : ∃ freq ∈ freqs, hdr freq = head then labelProb rows (lab he.choose) else fun _ => (0 : ℝ)
  have hp (head row sym) : 0 ≤ prob head row sym := by
    unfold prob; split <;> simp only [labelProb] <;> positivity
  have hmass (head row) : ∑ sym, prob head row sym ≤ 1 := by
    unfold prob; split
    · unfold labelProb
      rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
      simp [div_self (by positivity : (rows.card : ℝ) ≠ 0)]
    · simp
  have heq (freq) (hf : freq ∈ freqs) (row : Row) : prob (hdr freq) row = labelProb rows (lab freq) := by
    have hex : ∃ alt ∈ freqs, hdr alt = hdr freq := ⟨freq, hf, rfl⟩
    unfold prob; rw [dite_eq_left hex]
    exact hsame _ hex.choose_spec.1 _ hf hex.choose_spec.2
  have hsupp (freq) (hf : freq ∈ freqs) (row) (hr : row ∈ rows) :
      0 < prob (hdr freq) row (lab freq row) := by
    rw [heq freq hf row, labelProb]
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨row, mem_filter.mpr ⟨hr, rfl⟩⟩)) (by positivity)
  refine le_trans (le_of_eq ?_) (sampled_row_coding hn hm hle rel hdr lab prob hp hmass hsupp hhalf hinj)
  exact sum_congr rfl fun freq hf => by simp only [fullEntropy, heq freq hf]

omit [Fintype Sym] in
theorem fullEntropy_nonneg (rows : Finset Row) (lab : Row → Sym) : 0 ≤ fullEntropy rows lab := by
  refine sum_nonneg fun row _ => neg_nonneg.mpr (Real.log_nonpos ?_ ?_)
  · unfold labelProb; positivity
  · unfold labelProb
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem sampled_histogram_sixteenth (hm : 0 < sample) (hle : 32 * sample ≤ rows.card)
    (rel : Finset Row → Prop) [DecidablePred rel] (hdr : Freq → Hdr) (lab : Freq → Row → Sym)
    (hsame : ∀ fst ∈ freqs, ∀ snd ∈ freqs, hdr fst = hdr snd →
      labelProb rows (lab fst) = labelProb rows (lab snd))
    (hhalf : (rows.powersetCard sample).card ≤ 2 * ((rows.powersetCard sample).filter rel).card)
    (hinj : ∀ chosen ∈ rows.powersetCard sample, rel chosen →
      Set.InjOn (fun freq => (hdr freq, fun row : ↥chosen => lab freq row)) ↑freqs) :
    (∑ freq ∈ freqs, Real.exp (-fullEntropy rows (lab freq) / 16)) ≤ Fintype.card Hdr := by
  have hn : 0 < rows.card := by omega
  refine le_trans (sum_le_sum ?_) (sampled_histogram_coding hn hm (by omega) rel hdr lab hsame hhalf hinj)
  intro freq _
  have hratio : (sample : ℝ) / rows.card ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hle
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hratio (fullEntropy_nonneg rows (lab freq))]

end Histograms

def uniformMean {Choice : Type*} [Fintype Choice] (value : Choice → ℂ) : ℂ :=
  (Fintype.card Choice : ℂ)⁻¹ * ∑ choice, value choice

theorem uniformMean_pi {Index : Type*} [Fintype Index] [DecidableEq Index] {Choice : Index → Type*}
    [∀ idx, Fintype (Choice idx)] (value : ∀ idx, Choice idx → ℂ) :
    uniformMean (fun outcome : ∀ idx, Choice idx => ∏ idx, value idx (outcome idx)) =
      ∏ idx, uniformMean (value idx) := by
  unfold uniformMean
  rw [Fintype.card_pi, Nat.cast_prod, prod_mul_distrib, prod_inv_distrib, Fintype.prod_sum value]

theorem uniformMean_pair {Left Right : Type*} [Fintype Left] [Fintype Right]
    (lhs : Left → ℂ) (rhs : Right → ℂ) :
    uniformMean (fun outcome : Left × Right => lhs outcome.1 * rhs outcome.2) =
      uniformMean lhs * uniformMean rhs := by
  unfold uniformMean
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul, mul_inv]
  ring

theorem spare_char_mean {modulus : ℕ} (hq : 0 < modulus) (freq : ℤ) :
    uniformMean (fun residue : Fin modulus => eChar ((residue.val : ℝ) * freq / modulus)) =
      if (modulus : ℤ) ∣ freq then 1 else 0 := by
  unfold uniformMean
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun idx => eChar ((idx : ℝ) * freq / modulus)),
    sum_eChar_zmod modulus hq freq]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast hq.ne')
  · exact mul_zero _

section Spares

variable {Row : Type*} {pool : Finset Row} {take : ℕ}

def admissibleSpares (pool : Finset Row) (moduli : Row → ℕ) (freq : ℤ) : Finset Row :=
  pool.filter fun row => (moduli row : ℤ) ∣ freq

def conditionalMean (chosen : Finset Row) (moduli : Row → ℕ) (freq : ℤ)
    (phase : Fin B → ℝ) (offset : Fin B → ℕ) : ℂ :=
  uniformMean (fun outcome : Equiv.Perm (Fin B) × ((row : ↥chosen) → Fin (moduli row)) =>
    (∏ row, eChar (phase row * offset (outcome.1 row))) *
    ∏ row : ↥chosen, eChar (((outcome.2 row).val : ℝ) * freq / moduli row))

theorem conditionalMean_eq (moduli : Row → ℕ) (freq : ℤ) (hq : ∀ row ∈ pool, 0 < moduli row)
    (chosen : Finset Row) (hc : chosen ⊆ pool) (phase : Fin B → ℝ) (offset : Fin B → ℕ) :
    conditionalMean chosen moduli freq phase offset =
      if chosen ⊆ admissibleSpares pool moduli freq then permMean phase offset else 0 := by
  let regular := fun perm : Equiv.Perm (Fin B) => ∏ row, eChar (phase row * offset (perm row))
  let spare := fun (row : ↥chosen) (residue : Fin (moduli row)) =>
    eChar ((residue.val : ℝ) * freq / moduli row)
  have hr : uniformMean regular = permMean phase offset := by
    rw [uniformMean, Fintype.card_perm, Fintype.card_fin]; rfl
  have hs (row : ↥chosen) : uniformMean (spare row) = if (moduli row : ℤ) ∣ freq then 1 else 0 :=
    spare_char_mean (hq row (hc row.property)) freq
  unfold conditionalMean
  rw [uniformMean_pair regular (fun residues : (row : ↥chosen) → Fin (moduli row) =>
    ∏ row, spare row (residues row)), uniformMean_pi spare, hr]
  split
  · rename_i hsub
    rw [prod_eq_one (fun row _ => by rw [hs]; simp [(mem_filter.mp (hsub row.property)).2]), mul_one]
  · rename_i hsub
    obtain ⟨row, hrw, hno⟩ := not_subset.mp hsub
    have hnd : ¬ (moduli row : ℤ) ∣ freq := fun hd => hno (mem_filter.mpr ⟨hc hrw, hd⟩)
    rw [prod_eq_zero (mem_univ (⟨row, hrw⟩ : ↥chosen)) (by rw [hs]; simp [hnd]), mul_zero]

def groupMean (pool : Finset Row) (take : ℕ) (moduli : Row → ℕ) (freq : ℤ)
    (phase : Finset Row → Fin B → ℝ) (offset : Fin B → ℕ) : ℂ :=
  ((pool.powersetCard take).card : ℂ)⁻¹ * ∑ chosen ∈ pool.powersetCard take,
    conditionalMean chosen moduli freq (phase chosen) offset

theorem groupMean_eq (moduli : Row → ℕ) (freq : ℤ) (hq : ∀ row ∈ pool, 0 < moduli row)
    (phase : Finset Row → Fin B → ℝ) (offset : Fin B → ℕ) :
    groupMean pool take moduli freq phase offset = ((pool.powersetCard take).card : ℂ)⁻¹ *
      ∑ chosen ∈ (pool.powersetCard take).filter (fun chosen => chosen ⊆ admissibleSpares pool moduli freq),
        permMean (phase chosen) offset := by
  rw [groupMean, sum_filter]
  congr 1
  exact sum_congr rfl fun chosen hc =>
    conditionalMean_eq moduli freq hq chosen (mem_powersetCard.mp hc).1 _ _

theorem groupMean_bound (hn : 0 < pool.card) (ht : take ≤ pool.card)
    (moduli : Row → ℕ) (freq : ℤ) (hq : ∀ row ∈ pool, 0 < moduli row)
    (phase : Finset Row → Fin B → ℝ) (offset : Fin B → ℕ) {bound : ℕ}
    (hk : (admissibleSpares pool moduli freq).card ≤ bound) {limit : ℝ} (hp : 0 ≤ limit)
    (hreg : ∀ chosen ∈ pool.powersetCard take, chosen ⊆ admissibleSpares pool moduli freq →
      ‖permMean (phase chosen) offset‖ ≤ limit) :
    ‖groupMean pool take moduli freq phase offset‖ ≤ ((bound : ℝ) / pool.card) ^ take * limit := by
  let good := (pool.powersetCard take).filter (fun chosen => chosen ⊆ admissibleSpares pool moduli freq)
  have hsum : ‖∑ chosen ∈ good, permMean (phase chosen) offset‖ ≤ (good.card : ℝ) * limit := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => limit) ?_).trans_eq ?_)
    · exact fun chosen hc => hreg chosen (mem_filter.mp hc).1 (mem_filter.mp hc).2
    · rw [sum_const, nsmul_eq_mul]
  rw [groupMean_eq moduli freq hq, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right (spare_hypergeometric hn (filter_subset _ _) hk ht) hp

theorem groupMean_entropy [NeZero J] {slack : ℝ} (hb : 0 < B) (hs : 0 < slack) (hl : slack < 1)
    (hn : 0 < pool.card) (ht : take ≤ pool.card)
    (moduli : Row → ℕ) (freq : ℤ) (hq : ∀ row ∈ pool, 0 < moduli row)
    (phase : Finset Row → Fin B → ℝ) (offset : Fin B → ℕ) (start stride : ℕ)
    (hap : ∀ col, offset col = start + col.val * stride) {bound : ℕ}
    (hk : (admissibleSpares pool moduli freq).card ≤ bound) :
    ∃ chosen ∈ pool.powersetCard take, (chosen ⊆ admissibleSpares pool moduli freq ∨
      groupMean pool take moduli freq phase offset = 0) ∧ ∃ pos : Fin B,
      ‖groupMean pool take moduli freq phase offset‖ ≤ ((bound : ℝ) / pool.card) ^ take *
      Real.exp (-binEntropy B (binCounts (J := J) (gridOrigin B J pos.val)
        (fun row => phase chosen row * stride)) / 2 + synthesisErr B J slack) := by
  let good := (pool.powersetCard take).filter (fun chosen => chosen ⊆ admissibleSpares pool moduli freq)
  rcases good.eq_empty_or_nonempty with hempty | hne
  · obtain ⟨chosen, hc⟩ := powersetCard_nonempty.mpr ht
    have hz : groupMean pool take moduli freq phase offset = 0 := by
      unfold good at hempty
      rw [groupMean_eq moduli freq hq, hempty, sum_empty, mul_zero]
    refine ⟨chosen, hc, Or.inr hz, ⟨0, hb⟩, ?_⟩
    rw [hz, norm_zero]; positivity
  · obtain ⟨chosen, hc, hmax⟩ := good.exists_max_image (fun chosen => ‖permMean (phase chosen) offset‖) hne
    obtain ⟨pos, he⟩ := permMean_entropy_grid (J := J) hb hs hl (phase chosen) offset start stride hap
    refine ⟨chosen, (mem_filter.mp hc).1, Or.inl (mem_filter.mp hc).2, pos,
      groupMean_bound hn ht moduli freq hq phase offset hk (Real.exp_pos _).le ?_⟩
    exact fun alt ha had => (hmax alt (mem_filter.mpr ⟨ha, had⟩)).trans he

theorem groupMean_product_entropy {Group : Type*} [Fintype Group] [NeZero J]
    {slack : ℝ} (hs : 0 < slack) (hl : slack < 1)
    (size take bound : Group → ℕ) (pools : Group → Finset Row)
    (hb : ∀ idx, 0 < size idx) (hn : ∀ idx, 0 < (pools idx).card)
    (ht : ∀ idx, take idx ≤ (pools idx).card) (moduli : Row → ℕ) (freq : ℤ)
    (hq : ∀ idx, ∀ row ∈ pools idx, 0 < moduli row)
    (phase : ∀ idx, Finset Row → Fin (size idx) → ℝ) (offset : ∀ idx, Fin (size idx) → ℕ)
    (start : Group → ℕ) (stride : ℕ) (hap : ∀ idx col, offset idx col = start idx + col.val * stride)
    (hk : ∀ idx, (admissibleSpares (pools idx) moduli freq).card ≤ bound idx) :
    ∃ (chosen : Group → Finset Row) (pos : ∀ idx, Fin (size idx)),
      (∀ idx, chosen idx ∈ (pools idx).powersetCard (take idx)) ∧
      (∀ idx, chosen idx ⊆ admissibleSpares (pools idx) moduli freq ∨
        groupMean (pools idx) (take idx) moduli freq (phase idx) (offset idx) = 0) ∧
      ‖∏ idx, groupMean (pools idx) (take idx) moduli freq (phase idx) (offset idx)‖ ≤
        (∏ idx, ((bound idx : ℝ) / (pools idx).card) ^ take idx) * Real.exp
        (-(∑ idx, binEntropy (size idx) (binCounts (J := J) (gridOrigin (size idx) J (pos idx).val)
          (fun row => phase idx (chosen idx) row * stride))) / 2 + ∑ idx, synthesisErr (size idx) J slack) := by
  choose chosen hc had hex using fun idx => groupMean_entropy (J := J) (hb idx) hs hl (hn idx)
    (ht idx) moduli freq (hq idx) (phase idx) (offset idx) (start idx) stride (hap idx) (hk idx)
  choose pos hp using hex
  refine ⟨chosen, pos, hc, had, ?_⟩
  rw [norm_prod, ← sum_neg_distrib, sum_div, ← sum_add_distrib, Real.exp_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun idx _ => hp idx

end Spares

section Tuning

open Filter Asymptotics
open scoped Topology

private theorem synthesisErr_estimate {scale slack : ℝ} (hx : 2 ≤ scale) (ht : 1 ≤ Real.log scale)
    (hb : 0 < B) (hbx : (B : ℝ) ≤ scale ^ 2) (hj : 1 ≤ (J : ℝ))
    (hjx : (J : ℝ) ≤ 2 * scale * slack ^ 2) (hs : 0 < slack) (hsl : slack ≤ 1 / 2) :
    0 ≤ synthesisErr B J slack ∧ synthesisErr B J slack ≤
      ((B : ℝ) + 126 * scale) * (Real.log scale ^ 2 * slack) := by
  have hx' : 0 < scale := by linarith
  have ht' : 0 < Real.log scale := by linarith
  have hj' : (0 : ℝ) < J := by linarith
  have hjxx : (J : ℝ) ≤ scale ^ 2 := by
    refine hjx.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le (by linarith : slack ≤ 1) (n := 2)) hx'.le]
  have logbound (val : ℝ) (hv : 0 < val) (hle : val ≤ scale ^ 2) :
      1 + Real.log val ≤ 3 * Real.log scale := by
    have hu := Real.log_le_log hv hle
    rw [Real.log_pow, Nat.cast_ofNat] at hu; linarith
  have hblog := logbound B (by positivity) hbx
  have hjlog := logbound J hj' hjxx
  have hbp : 0 < 1 + Real.log B := harmonicCap_pos B
  have hjp : 0 < 1 + Real.log J := harmonicCap_pos J
  have hd : 0 < 1 - slack := by linarith
  have hlo : (B : ℝ) ≤ B * (1 - slack)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have hhi : (B : ℝ) * (1 - slack)⁻¹ ≤ B * (1 + 2 * slack) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
    rw [← one_div, div_le_iff₀ hd]; nlinarith
  have hfactor : 4 * (1 + Real.log J) / slack * (J * (3 * (1 + Real.log B)) + 1) ≤
      240 * scale * slack * Real.log scale ^ 2 := by
    calc
      _ ≤ 4 * (3 * Real.log scale) / slack * (J * (10 * Real.log scale)) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · gcongr
        · nlinarith [mul_le_mul_of_nonneg_left hblog hj'.le]
      _ ≤ 4 * (3 * Real.log scale) / slack * ((2 * scale * slack ^ 2) * (10 * Real.log scale)) := by
        gcongr
      _ = _ := by field_simp; ring
  have hhead : (J : ℝ) * (1 + Real.log B) ≤ 6 * scale * slack * Real.log scale ^ 2 := by
    refine (mul_le_mul hjx hblog hbp.le (by positivity)).trans ?_
    calc
      _ ≤ (2 * scale * slack) * (3 * Real.log scale ^ 2) := by
        have he : slack ^ 2 ≤ slack := by nlinarith
        gcongr; nlinarith
      _ = _ := by ring
  unfold synthesisErr synthesisLoss
  constructor
  · have hn : 0 ≤ 4 * (1 + Real.log J) / slack * (J * (3 * (1 + Real.log B)) + 1) := by positivity
    linarith [mul_nonneg hj'.le hbp.le]
  · have hbase := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log scale ^ 2 by nlinarith)
      (by positivity : 0 ≤ (B : ℝ) * slack)
    linarith

private theorem tuned_bins {scale : ℝ} (hx : 2 ≤ scale) :
    1 ≤ (⌈scale ^ (1 - 1 / 40000 : ℝ)⌉₊ : ℝ) ∧
    (⌈scale ^ (1 - 1 / 40000 : ℝ)⌉₊ : ℝ) ≤ 2 * scale * (scale ^ (-(1 / 80000 : ℝ))) ^ 2 := by
  have hp : 0 < scale := by linarith
  have hlow := Real.one_le_rpow (by linarith : 1 ≤ scale) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 40000)
  have he : scale ^ (1 - 1 / 40000 : ℝ) = scale * (scale ^ (-(1 / 80000 : ℝ))) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hp.le, show (1 - 1 / 40000 : ℝ) = 1 + -(1 / 80000) * 2
      by norm_num, Real.rpow_add hp, Real.rpow_one]
  refine ⟨hlow.trans (Nat.le_ceil _), ?_⟩
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ scale ^ (1 - 1 / 40000 : ℝ))
  rw [mul_assoc, ← he]; linarith

theorem synthesisErr_isLittleO (size : ℕ → ℕ) {factor : ℝ} (hf : 0 < factor)
    (hlow : ∀ᶠ num : ℕ in atTop, (num : ℝ) ≤ factor * size num)
    (hhigh : ∀ᶠ num : ℕ in atTop, (size num : ℝ) ≤ factor * num) :
    (fun num : ℕ => synthesisErr (size num) ⌈(num : ℝ) ^ (1 - 1 / 40000 : ℝ)⌉₊
      ((num : ℝ) ^ (-(1 / 80000 : ℝ)))) =o[atTop] fun num => (size num : ℝ) := by
  have ht : Tendsto (fun num : ℕ => (num : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : 0 < (1 / 80000 : ℝ) := by norm_num
  have hs := (tendsto_rpow_neg_atTop he).comp ht
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 he).comp_tendsto ht
  apply IsLittleO.of_bound
  intro eps hpos
  have hc : 0 < 1 + 126 * factor := by positivity
  filter_upwards [hlow, hhigh, ht.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop factor),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    hs.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog.bound (div_pos hpos hc)] with num hlo hhi hx hxf ht' hs' hlog'
  have hx' : (0 : ℝ) < num := by linarith
  have hb : 0 < size num := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at hlo; linarith
  have hb' : (size num : ℝ) ≤ (num : ℝ) ^ 2 := by nlinarith
  obtain ⟨hj, hjx⟩ := tuned_bins hx
  obtain ⟨hn, hu⟩ := synthesisErr_estimate hx ht' hb hb' hj hjx (by positivity) hs'
  simp only [Function.comp_apply, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hlog'
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine hu.trans ?_
  have hrate : Real.log (num : ℝ) ^ 2 * (num : ℝ) ^ (-(1 / 80000 : ℝ)) ≤ eps / (1 + 126 * factor) := by
    rw [Real.rpow_neg hx'.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr hlog'
  refine (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ (size num : ℝ) + 126 * num)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right hlo hpos.le]

end Tuning

end

end Conjectures.Erdos.P1101

import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P019
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P014

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks.
Source SHA256 c9cff77079d259cb3f89ae9a31acae584c5e13b33ee4598d3da234019653d15d; Git blob 0b902468f1b5060af44bb65808389d1e2629bacd.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Facts about the admissible family and the mark sets (owner MN), shared by all the
B-Min blocks: positivity and spacing of the scales, disjointness of the mark sets,
and the product description of `InA`. The product lemma for distinct primes is
`squarefree_prod_distinct_primes` of Minor/Red/Common.lean (forked from
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) < Real.log (N : ℝ) := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma lam_one_pos {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : 0 < lam 1 := by
  have hL := one_lt_log_of_three_le hN
  have hlogL : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hL
  exact lt_of_lt_of_le (mul_pos hB hlogL) hF.1

lemma lam_one_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
  have h1 := lam_one_pos hF hB hN
  intro i hi hik
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · have ihn := ih hn (by omega)
      have h7 := hF.2.2 n hn (by omega)
      linarith

lemma lam_seven_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  have h1 := lam_one_pos hF hB hN
  have hle := lam_one_le hF hB hN
  intro i j hi hij hjk
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with hlt | hge
    · have ihn := ih hlt (by omega)
      have h7 := hF.2.2 n (by omega) (by omega)
      have hpos : 0 ≤ lam n := le_trans h1.le (hle n (by omega) (by omega))
      linarith
    · have hin : i = n := by omega
      subst hin
      exact hF.2.2 i hi (by omega)

lemma mem_markSet {N k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSet N k lam i ↔ (1 ≤ ℓ ∧ ℓ ≤ N) ∧ Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
  unfold markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma markSet_disjoint {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet N k lam i) (markSet N k lam j) := by
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  rw [mem_markSet] at hi hj
  have h1 := lam_one_pos hF hB hN
  have hle := lam_one_le hF hB hN
  have h7 := lam_seven_le hF hB hN
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt' : (i : ℕ) < (j : ℕ) := hlt
    have hs := h7 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((i : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hgt' : (j : ℕ) < (i : ℕ) := hgt
    have hs := h7 ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((j : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((j : ℕ) + 1)) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hj.2.2.2.2, hi.2.2.2.1]

/-- `InA` is the set of products of one mark from each `P i`, given disjoint mark sets. -/
lemma inA_iff_prod {N k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (a : ℕ) :
    InA N k lam a ↔ ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet N k lam i) ∧ a = ∏ i, f i := by
  classical
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ markSet N k lam i) → Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · rintro ⟨hsq, hcard, hone⟩
    have hex : ∀ i : Fin k, ∃ x, a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i) = {x} :=
      fun i => Finset.card_eq_one.mp (hone i)
    choose f hf using hex
    have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSet N k lam i := by
      intro i
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp this
    have hinj := hinj_of f (fun i => (hfmem i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hfmem i).1
    have hcardim : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
    refine ⟨f, fun i => (hfmem i).2, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
    intro x _ y _ hxy
    exact hinj hxy
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (mem_markSet.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext x
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

lemma lam_mono {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
  intro i j hi hij hjk
  rcases Nat.lt_or_ge i j with hlt | hge
  · have h7 := lam_seven_le hF hB hN i j hi hlt hjk
    have hpos : 0 < lam i :=
      lt_of_lt_of_le (lam_one_pos hF hB hN) (lam_one_le hF hB hN i hi (by omega))
    linarith
  · have : i = j := by omega
    subst this; exact le_rfl

lemma primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hprod_le : 2 ^ n.primeFactors.card ≤ n := by
    have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
              Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    exact h1.trans h2
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast hprod_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

/-- Crude bounds `1/30 ≤ V_i ≤ 6` (forked from `Vj_bounds` of ChowlaMinorArcDeterminantForm). -/
lemma Vi_bounds {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 4 ≤ N) (hT40 : 40 ≤ lam 1)
    (hlamk : 2 * lam k ≤ Real.log (N : ℝ))
    (hHsub : 2 * Real.log (N : ℝ) * Real.exp (-(lam 1)) ≤ 1 / 120) :
    (∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6) ∧
      ((1 : ℝ) / 30) ^ k ≤ Vmass N k lam ∧ Vmass N k lam ≤ (6 : ℝ) ^ k := by
  have hN3 : 3 ≤ N := by omega
  set L := Real.log (N : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_three_le hN3
  have hLpos : (0 : ℝ) < L := by linarith
  have hper : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6 := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := lam_one_le hF hB hN3 _ (by omega) (by omega)
    have hT_ge : 40 ≤ T := le_trans hT40 hT1
    have hTk : T ≤ lam k := lam_mono hF hB hN3 _ _ (by omega) (by omega) le_rfl
    have h2T_le : 2 * T ≤ L := by linarith
    have hexp2T_le_H : Real.exp (2 * T) ≤ (N : ℝ) := by
      calc Real.exp (2 * T) ≤ Real.exp L := Real.exp_le_exp.mpr h2T_le
        _ = (N : ℝ) := Real.exp_log (by positivity)
    set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ))
    have hPsub : markSet N k lam i ⊆ Full := by
      intro p hp
      rcases mem_markSet.mp hp with ⟨hI, hpr, _, hgt, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, ?_⟩, hpr, hgt⟩
      exact Nat.le_floor hle
    set Hbad : Finset ℕ := N.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ))
    have hFsub : Full ⊆ markSet N k lam i ∪ Hbad := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
      have hp_le_H : p ≤ N := by
        have : (p : ℝ) ≤ (N : ℝ) := hp_le_exp.trans hexp2T_le_H
        exact_mod_cast this
      by_cases hdvd : p ∣ N
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hgt⟩)
      · exact Finset.mem_union_left _ (mem_markSet.mpr
          ⟨⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, hpr, hdvd, hgt, hp_le_exp⟩)
    have hupper : ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ 6 := by
      calc ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
        _ ≤ 6 := sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T)
    have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
      have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(lam 1)) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hge : Real.exp (lam 1) < (p : ℝ) :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr hT1) hgt
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hge.le
      calc
        ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Hbad, Real.exp (-(lam 1)) := Finset.sum_le_sum hterm
        _ = (Hbad.card : ℝ) * Real.exp (-(lam 1)) := by simp
        _ ≤ (N.primeFactors.card : ℝ) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ (2 * L) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log (by omega)) (by positivity)
        _ ≤ 1 / 120 := hHsub
    have hlower : (1 : ℝ) / 30 ≤ ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
      have hF_ge := sum_inv_primes_exp_interval_ge hT_ge
      have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ markSet N k lam i ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
      have hunion := Finset.sum_union_inter (s₁ := markSet N k lam i) (s₂ := Hbad)
        (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have hinter : 0 ≤ ∑ p ∈ markSet N k lam i ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hper, ?_, ?_⟩
  · unfold Vmass
    calc ((1 : ℝ) / 30) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 30) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin k, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) :=
          prod_le_prod_nonneg (fun _ _ => by positivity) (fun i _ => (hper i).1)
  · unfold Vmass
    calc ∏ i : Fin k, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) ≤ ∏ _i : Fin k, (6 : ℝ) :=
          prod_le_prod_nonneg (fun i _ => by linarith [(hper i).1]) (fun i _ => (hper i).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma exp_twenty_ge : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

/-- For `log N ≥ e^20` an admissible family satisfies the size hypotheses of `Vi_bounds`. -/
lemma family_large {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log (N : ℝ)) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log (N : ℝ) ∧
      2 * Real.log (N : ℝ) * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log (N : ℝ) with hLdef
  have h1296 := exp_twenty_ge
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    have hLL : 0 < L * L := by positivity
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

end KcThm26.MinRed

end
end SourcePart001


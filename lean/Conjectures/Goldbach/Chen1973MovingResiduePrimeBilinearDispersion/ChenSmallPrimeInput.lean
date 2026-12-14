import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallHyperbola
 
open Finset Filter MeasureTheory
open scoped BigOperators Classical
namespace ChenMoving.SmallPrimeInput
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma li2_eq_integral {x : ℝ} (hx : 2 ≤ x) :
    ChenCore.li2 x = ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹ := by
  unfold ChenCore.li2
  split_ifs with h
  · have hx2 : x = 2 := le_antisymm h hx
    subst hx2
    simp
  · rfl

lemma li2_nonneg (x : ℝ) : 0 ≤ ChenCore.li2 x := by
  unfold ChenCore.li2
  split_ifs with h
  · exact le_rfl
  · push Not at h
    refine intervalIntegral.integral_nonneg h.le fun u hu => ?_
    have hlog : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    exact inv_nonneg.mpr hlog.le

lemma continuousOn_inv_log {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Icc a b) := by
  intro u hu
  have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
  have hu0 : u ≠ 0 := by linarith
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
  exact ((Real.continuousAt_log hu0).inv₀ hlog).continuousWithinAt

lemma li2_le_div_log_two {x : ℝ} (hx : 0 ≤ x) :
    ChenCore.li2 x ≤ x / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ChenCore.li2
  split_ifs with h
  · positivity
  · push Not at h
    have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 x :=
      (continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc h.le
    have hi2 : IntervalIntegrable (fun _ : ℝ => (Real.log 2)⁻¹) volume 2 x :=
      intervalIntegrable_const
    have hle : ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹ ≤ ∫ _u in (2 : ℝ)..x, (Real.log 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on h.le hi1 hi2 fun u hu => ?_
      have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu.1
      exact inv_anti₀ hlog2 hlog_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hsub : (x - 2) * (Real.log 2)⁻¹ ≤ x / Real.log 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlog2.le)
    exact hle.trans hsub

lemma primeAPCount_nat_le (N : ℕ) (q c : ℕ) :
    ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card ≤ N / q + 1 := by
  let S := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p q = c)
  have hcard : S.card ≤ (Finset.range (N / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p / q)
    · intro p hp
      have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpN))
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2
      change p₁ / q = p₂ / q at heq
      calc p₁ = Nat.mod p₁ q + q * (p₁ / q) := (Nat.mod_add_div p₁ q).symm
        _ = Nat.mod p₂ q + q * (p₂ / q) := by rw [h1, h2, heq]
        _ = p₂ := Nat.mod_add_div p₂ q
  simpa [S] using hcard

lemma primeAPCount_le_div_add_one {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    (ChenCore.primeAPCount x q c : ℝ) ≤ x / (q : ℝ) + 1 := by
  unfold ChenCore.primeAPCount
  have hnat : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card : ℝ) ≤
      ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast primeAPCount_nat_le ⌊x⌋₊ q c
  have hdiv : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfl : (⌊x⌋₊ : ℝ) / (q : ℝ) ≤ x / (q : ℝ) :=
    div_le_div_of_nonneg_right (Nat.floor_le hx) (by positivity)
  linarith

lemma primeAPCount_le_floor (x : ℝ) (q c : ℕ) :
    ChenCore.primeAPCount x q c ≤ ⌊x⌋₊ := by
  unfold ChenCore.primeAPCount
  calc ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card
      ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊x⌋₊ := by simp

lemma primeAPError_le_trivial {X x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (q : ℕ) :
    ChenCore.primeAPError x q ≤ (⌊X⌋₊ : ℝ) + X / Real.log 2 := by
  have hX0 : 0 ≤ X := hx0.trans hxX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ChenCore.primeAPError
  split_ifs with hq
  · positivity
  · apply Finset.sup'_le
    intro c _
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcnt : (ChenCore.primeAPCount x q c : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (primeAPCount_le_floor x q c).trans (Nat.floor_mono hxX)
    have hli : ChenCore.li2 x / (q.totient : ℝ) ≤ X / Real.log 2 := by
      calc ChenCore.li2 x / (q.totient : ℝ)
          ≤ ChenCore.li2 x / 1 := div_le_div_of_nonneg_left (li2_nonneg x) zero_lt_one htot1
        _ = ChenCore.li2 x := div_one _
        _ ≤ x / Real.log 2 := li2_le_div_log_two hx0
        _ ≤ X / Real.log 2 := div_le_div_of_nonneg_right hxX hlog2.le
    have hcnt_nn : (0 : ℝ) ≤ (ChenCore.primeAPCount x q c : ℝ) := by positivity
    have hli_nn : 0 ≤ ChenCore.li2 x / (q.totient : ℝ) :=
      div_nonneg (li2_nonneg x) (by positivity)
    rw [abs_le]
    constructor <;> linarith

lemma bddAbove_primeAPError_image (X : ℝ) (q : ℕ) :
    BddAbove (Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X)) := by
  refine ⟨(⌊X⌋₊ : ℝ) + max X 0 / Real.log 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hX : 0 ≤ X := hx.1.trans hx.2
  have h := primeAPError_le_trivial hx.1 hx.2 q
  rwa [max_eq_left hX]

lemma maxPrimeAPError_nonneg (X : ℝ) (q : ℕ) :
    0 ≤ ChenCore.maxPrimeAPError X q := by
  unfold ChenCore.maxPrimeAPError
  by_cases hX : 0 ≤ X
  · have hmem : ChenCore.primeAPError 0 q ∈
        Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X) :=
      ⟨0, ⟨le_rfl, hX⟩, rfl⟩
    exact (ChenCore.primeAPError_nonneg 0 q).trans (le_csSup (bddAbove_primeAPError_image X q) hmem)
  · push Not at hX
    have hempty : Set.Icc (0 : ℝ) X = ∅ := Set.Icc_eq_empty_of_lt hX
    rw [hempty, Set.image_empty, Real.sSup_empty]

lemma primeAPError_le_maxPrimeAPError {X x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (q : ℕ) :
    ChenCore.primeAPError x q ≤ ChenCore.maxPrimeAPError X q := by
  unfold ChenCore.maxPrimeAPError
  exact le_csSup (bddAbove_primeAPError_image X q) ⟨x, ⟨hx0, hxX⟩, rfl⟩

lemma abs_primeAPCount_sub_li2_le_primeAPError (x : ℝ) {q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |(ChenCore.primeAPCount x q c : ℝ) - ChenCore.li2 x / (q.totient : ℝ)| ≤
      ChenCore.primeAPError x q := by
  have hq : q ≠ 0 := by omega
  unfold ChenCore.primeAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a => |(ChenCore.primeAPCount x q a : ℝ) - ChenCore.li2 x / (q.totient : ℝ)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

noncomputable def maskSumA (I : Finset ℕ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ m ∈ I.filter (fun m => m.Prime ∧ Nat.Coprime m t), ψ (m : ZMod r)

private lemma primeFactors_card_le_log {t : ℕ} (ht : 1 ≤ t) :
    (t.primeFactors.card : ℝ) ≤ Real.log (t : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpowR : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by
    calc (2 : ℝ) ^ t.primeFactors.card
        = ∏ _p ∈ t.primeFactors, (2 : ℝ) := by simp
      _ ≤ ∏ p ∈ t.primeFactors, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = ((∏ p ∈ t.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ t.primeFactors.card) hpowR
  rwa [Real.log_pow] at hlog

private lemma coprime_mod_iff (p r : ℕ) : Nat.Coprime (Nat.mod p r) r ↔ Nat.Coprime p r := by
  change (p % r).Coprime r ↔ p.Coprime r
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm p r, Nat.gcd_rec r p, Nat.gcd_comm]

private lemma norm_prime_sum_le_totient_mul_error (Y : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    ‖∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      (r.totient : ℝ) * ChenCore.primeAPError (Y : ℝ) r := by
  have : NeZero r := ⟨by omega⟩
  let R := (Finset.range r).filter (fun c => Nat.Coprime c r)
  have hsum_zero : ∑ c ∈ R, ψ (c : ZMod r) = 0 := by
    have h0 := char_sum_range_zero hψ
    rw [← h0]
    dsimp [R]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcop : Nat.Coprime c r
    · rw [ite_eq_left hcop]
    · have hnu : ¬ IsUnit (c : ZMod r) := fun hu => hcop ((ZMod.isUnit_iff_coprime c r).mp hu)
      rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]
  have hgroup :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ) := by
    have hfilt_cop :
        ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
        ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r), ψ (p : ZMod r) := by
      have h1 : (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r) =
          ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => Nat.Coprime p r) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [h1]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hcop : Nat.Coprime p r
      · rw [ite_eq_left hcop]
      · have hnu : ¬ IsUnit (p : ZMod r) := fun hu => hcop ((ZMod.isUnit_iff_coprime p r).mp hu)
        rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]
    rw [hfilt_cop]
    have hmaps : ∀ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r),
        Nat.mod p r ∈ R := by
      intro p hp
      have hcop : Nat.Coprime p r := (Finset.mem_filter.mp hp).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hr),
        (coprime_mod_iff p r).mpr hcop⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcopc : Nat.Coprime c r := (Finset.mem_filter.mp hc).2
    have hclt : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hfib : ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c) =
        (Finset.Icc 1 ⌊(Y : ℝ)⌋₊).filter (fun p => p.Prime ∧ Nat.mod p r = c) := by
      rw [Nat.floor_natCast]
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨⟨hI, hp, _⟩, hmod⟩; exact ⟨hI, hp, hmod⟩
      · intro ⟨hI, hp, hmod⟩
        refine ⟨⟨hI, hp, ?_⟩, hmod⟩
        exact (coprime_mod_iff p r).mp (hmod.symm ▸ hcopc)
    have hconst : ∀ p ∈ ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c), ψ (p : ZMod r) = ψ (c : ZMod r) := by
      intro p hp
      have hmod : Nat.mod p r = c := (Finset.mem_filter.mp hp).2
      have hz : (p : ZMod r) = (c : ZMod r) := by
        rw [ZMod.natCast_eq_natCast_iff']
        change p % r = c % r
        rw [Nat.mod_eq_of_lt hclt]
        exact hmod
      rw [hz]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib]
    unfold ChenCore.primeAPCount
    ring
  have hsub :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) *
        (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
          ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
    rw [hgroup]
    have hzero : ∑ c ∈ R, ψ (c : ZMod r) * ((ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    calc ∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ)
        = (∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ)) -
          ∑ c ∈ R, ψ (c : ZMod r) * ((ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
          rw [hzero, sub_zero]
      _ = ∑ c ∈ R, ψ (c : ZMod r) *
            (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
              ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  have hcardR : R.card = r.totient := by
    dsimp [R]
    rw [Nat.totient]
    congr 1
    ext c
    simp [Nat.coprime_comm]
  rw [hsub]
  calc ‖∑ c ∈ R, ψ (c : ZMod r) *
          (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
            ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ c ∈ R, ‖ψ (c : ZMod r) *
          (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
            ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ R, ChenCore.primeAPError (Y : ℝ) r := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖ψ (c : ZMod r)‖ *
            |(ChenCore.primeAPCount (Y : ℝ) r c : ℝ) - ChenCore.li2 (Y : ℝ) / (r.totient : ℝ)| ≤
            |(ChenCore.primeAPCount (Y : ℝ) r c : ℝ) - ChenCore.li2 (Y : ℝ) / (r.totient : ℝ)| :=
          mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)
        have h2 := abs_primeAPCount_sub_li2_le_primeAPError (Y : ℝ)
          (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2
        exact h1.trans h2
    _ = (r.totient : ℝ) * ChenCore.primeAPError (Y : ℝ) r := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardR]

theorem norm_maskSumA_Ioc_le (M₁ M₂ : ℕ) {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ≤
      (r.totient : ℝ) *
        (ChenCore.primeAPError (M₂ : ℝ) r +
          if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
      Real.log (t : ℝ) / Real.log 2 := by
  have hmask_diff :
      ‖maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      Real.log (t : ℝ) / Real.log 2 := by
    have hsplit :
        (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)) =
        maskSumA (Finset.Ioc M₁ M₂) t ψ +
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r) := by
      unfold maskSumA
      have h1 := (Finset.sum_filter_add_sum_filter_not ((Finset.Ioc M₁ M₂).filter Nat.Prime)
        (fun p => Nat.Coprime p t) (fun p => ψ (p : ZMod r))).symm
      have hf1 : ((Finset.Ioc M₁ M₂).filter Nat.Prime).filter (fun p => Nat.Coprime p t) =
          (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ Nat.Coprime p t) := by
        ext p; simp only [Finset.mem_filter]; tauto
      have hf2 : ((Finset.Ioc M₁ M₂).filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p t) =
          (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rwa [hf1, hf2] at h1
    have heq : maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r) =
        -(∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t),
          ψ (p : ZMod r)) := by
      linear_combination -hsplit
    rw [heq, norm_neg]
    have hsub : (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) ⊆ t.primeFactors := by
      intro p hp
      obtain ⟨_, hpP, hncop⟩ := Finset.mem_filter.mp hp
      have hdvd : p ∣ t := by
        by_contra hndvd
        exact hncop (hpP.coprime_iff_not_dvd.mpr hndvd)
      exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩
    calc ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r)‖
        ≤ ∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ‖ψ (p : ZMod r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => ψ.norm_le_one _
      _ = (((Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t)).card : ℝ) := by simp
      _ ≤ (t.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ Real.log (t : ℝ) / Real.log 2 := primeFactors_card_le_log ht
  have hunmask :
      ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      (r.totient : ℝ) *
        (ChenCore.primeAPError (M₂ : ℝ) r +
          if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) := by
    by_cases hM : M₁ ≤ M₂
    · have hIoc : (Finset.Ioc M₁ M₂).filter Nat.Prime =
          (Finset.Icc 1 M₂).filter Nat.Prime \ (Finset.Icc 1 M₁).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
        by_cases hp : p.Prime <;> simp [hp]; omega
      have hsubI : (Finset.Icc 1 M₁).filter Nat.Prime ⊆ (Finset.Icc 1 M₂).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM)
      have hdiff_sum :
          ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r) =
          (∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)) -
          (∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r)) := by
        rw [hIoc, Finset.sum_sdiff_eq_sub hsubI]
      rw [hdiff_sum]
      have h2 := norm_prime_sum_le_totient_mul_error M₂ hr hψ
      by_cases hM1 : M₁ = 0
      · subst hM1
        simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.filter_empty, Finset.sum_empty,
          sub_zero, ↓reduceIte, add_zero]
        exact h2
      · rw [ite_eq_right hM1]
        have h1 := norm_prime_sum_le_totient_mul_error M₁ hr hψ
        calc ‖(∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)) -
              (∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r))‖
            ≤ ‖∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)‖ +
              ‖∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r)‖ := norm_sub_le _ _
          _ ≤ (r.totient : ℝ) * ChenCore.primeAPError (M₂ : ℝ) r +
              (r.totient : ℝ) * ChenCore.primeAPError (M₁ : ℝ) r := (add_le_add h2 h1)
          _ = (r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r + ChenCore.primeAPError (M₁ : ℝ) r) := by ring
    · have hempty : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
      have hnn1 : 0 ≤ ChenCore.primeAPError (M₂ : ℝ) r := ChenCore.primeAPError_nonneg _ _
      have hnn2 : 0 ≤ (if M₁ = 0 then (0 : ℝ) else ChenCore.primeAPError (M₁ : ℝ) r) := by
        split_ifs
        · exact le_rfl
        · exact ChenCore.primeAPError_nonneg _ _
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hnn1 hnn2)
  have htri : ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ≤
      ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ +
      ‖maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ := by
    have h := norm_add_le
      (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r))
      (maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r))
    simpa only [add_sub_cancel] using h
  linarith

end ChenMoving.SmallPrimeInput

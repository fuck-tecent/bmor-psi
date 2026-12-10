import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# Steps 2--3 of Proposition 11.10 (`BlkA2U`): upper bound for `Mfun`
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA2U

/-! ## Largest prime factor helpers -/

lemma le_Pplus (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ Pplus n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  unfold Pplus
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ hp

lemma Pplus_prime_dvd (n : ℕ) (h : (Pplus n).Prime) : Pplus n ∣ n ∧ n ≠ 0 := by
  unfold Pplus at h ⊢
  split_ifs at h ⊢ with hne
  · have hm := Finset.max'_mem _ hne
    exact ⟨Nat.dvd_of_mem_primeFactors hm, (Nat.mem_primeFactors.mp hm).2.2⟩
  · exact absurd h Nat.not_prime_one

lemma Pplus_mul_prime (e q : ℕ) (he : e ≠ 0) (hq : q.Prime) (h : Pplus e ≤ q) :
    Pplus (e * q) = q := by
  have hqmem : q ∈ (e * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, mul_ne_zero he hq.ne_zero⟩
  apply le_antisymm _ (le_Pplus _ _ hqmem)
  have hne : (e * q).primeFactors.Nonempty := ⟨q, hqmem⟩
  unfold Pplus
  simp only [hne, ↓reduceDIte]
  apply Finset.max'_le
  intro p hp
  rw [Nat.primeFactors_mul he hq.ne_zero, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact le_trans (le_Pplus _ _ hp) h
  · rw [hq.primeFactors, Finset.mem_singleton] at hp; omega

lemma Pplus_le_of_dvd (d e : ℕ) (he : e ≠ 0) (hd : d ∣ e) : Pplus d ≤ Pplus e := by
  have hd0 : d ≠ 0 := by rintro rfl; exact he (zero_dvd_iff.mp hd)
  by_cases hne : d.primeFactors.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hsub : d.primeFactors ⊆ e.primeFactors := Nat.primeFactors_mono hd he
    have hne1 : d.primeFactors.Nonempty := ⟨p, hp⟩
    have hne2 : e.primeFactors.Nonempty := ⟨p, hsub hp⟩
    unfold Pplus
    simp only [hne1, hne2, ↓reduceDIte]
    exact Finset.max'_subset _ hsub
  · have h1 : Pplus d = 1 := by
      unfold Pplus; simp only [hne, ↓reduceDIte]
    rw [h1]
    unfold Pplus
    split_ifs with h2
    · exact (Nat.mem_primeFactors.mp (Finset.max'_mem _ h2)).1.one_lt.le
    · exact le_refl _

/-! ## `piLam` as a sum over `n = e * q` -/

/-- The condition on `q` in `piLam lam η b x e`. -/
def Qc (lam η : ℝ) (b : ℤ) (x e q : ℕ) : Prop :=
  Nat.Prime q ∧
  η * (x : ℝ) ≤ ((e * q : ℕ) : ℝ) + (b : ℝ) ∧
  ((e * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
  (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus e ≤ q

lemma piLam_eq (lam η : ℝ) (b : ℤ) (x e : ℕ) (he : 1 ≤ e) :
    (piLam lam η b x e : ℝ) =
      ∑ n ∈ Finset.range (x + Int.natAbs b + 1),
        if e ∣ n ∧ Qc lam η b x e (n / e) then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold piLam
  apply Finset.card_nbij' (fun q => e * q) (fun n => n / e)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    dsimp only
    have he0 : 0 < e := he
    have hle : ((e * q : ℕ) : ℝ) ≤ (x : ℝ) + (Int.natAbs b : ℝ) := by
      have hb : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
        have := neg_abs_le (b : ℝ)
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
      linarith [hq.2.2.2.1]
    have hleN : e * q ≤ x + Int.natAbs b := by
      have : ((e * q : ℕ) : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by
        rw [Nat.cast_add]; exact hle
      exact_mod_cast this
    refine ⟨by omega, dvd_mul_right e q, ?_⟩
    rw [Nat.mul_div_cancel_left q he0]
    exact hq.2
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    dsimp only
    refine ⟨?_, hn.2.2⟩
    have := Nat.div_le_self n e
    omega
  · intro q _
    dsimp only
    exact Nat.mul_div_cancel_left q he
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    dsimp only
    exact Nat.mul_div_cancel' hn.2.1

/-! ## `rhoFn` and `Sbe` bounds -/

lemma rhoFn_ge_one (e : ℕ) : 1 ≤ rhoFn e := by
  unfold rhoFn
  apply Finset.one_le_prod₀
  intro p hp
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]; linarith

lemma rhoFn_nonneg (e : ℕ) : 0 ≤ rhoFn e := le_trans zero_le_one (rhoFn_ge_one e)

lemma rhoFn_mono (e n : ℕ) (hn : n ≠ 0) (hd : e ∣ n) : rhoFn e ≤ rhoFn n := by
  unfold rhoFn
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Nat.primeFactors_mono hd hn hp.1, hp.2⟩
  · intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]; linarith

lemma Sbe_nonneg (b : ℤ) (e : ℕ) : 0 ≤ Sbe b e := by
  unfold Sbe
  split_ifs
  · exact mul_nonneg (Sb_nonneg b) (rhoFn_nonneg e)
  · exact le_rfl

lemma Sbe_le_rho (b : ℤ) (e : ℕ) : Sbe b e ≤ Sb b * rhoFn e := by
  unfold Sbe
  split_ifs
  · exact le_refl _
  · exact mul_nonneg (Sb_nonneg b) (rhoFn_nonneg e)

lemma Sbe_le (b : ℤ) (e n : ℕ) (hn : n ≠ 0) (hd : e ∣ n)
    (hc : Nat.Coprime e (Int.natAbs b) → Nat.Coprime n (Int.natAbs b)) :
    Sbe b e ≤ Sbe b n := by
  unfold Sbe
  by_cases h : Nat.Coprime e (Int.natAbs b) ∧ Even (b * (e : ℤ))
  · have hev : Even (b * (n : ℤ)) := by
      obtain ⟨c, rfl⟩ := hd
      push_cast
      rw [← mul_assoc]
      exact h.2.mul_right (c : ℤ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hc h.1, hev⟩)]
    exact mul_le_mul_of_nonneg_left (rhoFn_mono e n hn hd) (Sb_nonneg b)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    split_ifs
    · exact mul_nonneg (Sb_nonneg b) (rhoFn_nonneg n)
    · exact le_refl _

lemma sum_odd_inv_split (e : ℕ) (he : e ≠ 0) (Y : ℝ) (hY : 2 ≤ Y) :
    (∑ p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc 0 (Nat.floor Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        Real.log (e : ℝ) / (Y * Real.log 2) := by
  have hY0 : 0 < Y := by linarith
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hd0 : 0 < Y * Real.log 2 := mul_pos hY0 hl2
  set D := e.primeFactors.filter (fun p => 2 < p) with hD
  have hsmall : (∑ p ∈ D, if (p : ℝ) ≤ Y then (1 : ℝ) / (p : ℝ) else 0) ≤
      ∑ p ∈ (Finset.Ioc 0 (Nat.floor Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpD, hpy⟩ := Finset.mem_filter.mp hp
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpD).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP.pos, ?_⟩, hpP⟩
      exact (Nat.le_floor_iff hY0.le).mpr hpy
    · intro p _ _; positivity
  have hlogs : (∑ p ∈ D, Real.log (p : ℝ)) ≤ Real.log (e : ℝ) := by
    have h1 : (∑ p ∈ D, Real.log (p : ℝ)) ≤ ∑ p ∈ e.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => Real.log_natCast_nonneg p)
    refine h1.trans ?_
    rw [← Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero he) (Nat.prod_primeFactors_dvd e)
  have hpwise : ∀ p ∈ D, (1 : ℝ) / (p : ℝ) ≤
      (if (p : ℝ) ≤ Y then (1 : ℝ) / (p : ℝ) else 0) + Real.log (p : ℝ) / (Y * Real.log 2) := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    by_cases hpy : (p : ℝ) ≤ Y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpy)]
      have hn := div_nonneg (Real.log_natCast_nonneg p) hd0.le
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpy), zero_add]
      calc (1 : ℝ) / (p : ℝ) ≤ 1 / Y := one_div_le_one_div_of_le hY0 (le_of_not_ge hpy)
        _ = Real.log 2 / (Y * Real.log 2) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
            (Real.log_le_log (by norm_num) (by exact_mod_cast hpP.two_le)) hd0.le
  calc ∑ p ∈ D, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ D, ((if (p : ℝ) ≤ Y then (1 : ℝ) / (p : ℝ) else 0) +
          Real.log (p : ℝ) / (Y * Real.log 2)) := Finset.sum_le_sum hpwise
    _ = (∑ p ∈ D, if (p : ℝ) ≤ Y then (1 : ℝ) / (p : ℝ) else 0) +
          (∑ p ∈ D, Real.log (p : ℝ)) / (Y * Real.log 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ _ := add_le_add hsmall (div_le_div_of_nonneg_right hlogs hd0.le)

lemma rhoFn_le_exp (e : ℕ) :
    rhoFn e ≤ Real.exp (3 * ∑ p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) := by
  unfold rhoFn
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
      rw [one_add_div hne]; congr 1; ring
    rw [h1]
    refine le_trans (Real.add_one_le_exp _ |>.trans' (by rw [add_comm])) ?_
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by linarith), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- `rhoFn e ≤ log x` for all `1 ≤ e ≤ 2 x`, once `x` is large. -/
lemma rho_le_log : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → ∀ e : ℕ, 1 ≤ e → e ≤ 2 * x →
    rhoFn e ≤ Real.log (x : ℝ) := by
  obtain ⟨Cm, hCm⟩ := Mertens.sum_prime_div_eq_log_log
  set C : ℝ := max Cm 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  set K : ℝ := Real.exp (3 * (C + 2 / Real.log 2)) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / K) (by positivity)
  have hlog2 := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlog1 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := (hlog1.eventually (ho.and (eventually_ge_atTop (3 : ℝ)))).and
    (hlog2.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨x0, fun x hx e he1 he2x => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx0 x hx
  simp only [Function.comp, id] at h1 h2 h3
  set L := Real.log (x : ℝ) with hL
  have hL0 : 0 < L := by linarith
  have hsplit := sum_odd_inv_split e (by omega) L (by linarith)
  have hxpos : (0 : ℝ) < x := by
    by_contra hc; push Not at hc
    have : (x : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
    rw [hL, this, Real.log_zero] at h2; linarith
  have hle : Real.log (e : ℝ) ≤ 2 * L := by
    have hlog2_le : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have he2 : (e : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast he2x
    calc Real.log (e : ℝ) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (by exact_mod_cast he1) he2
      _ = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ 2 * L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htail : Real.log (e : ℝ) / (L * Real.log 2) ≤ 2 / Real.log 2 := by
    rw [div_le_div_iff₀ (by positivity) hl2]; nlinarith
  have hmer : (∑ p ∈ (Finset.Ioc 0 (Nat.floor L)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log L) + C := by
    have := (abs_le.mp (le_trans (hCm L (by linarith)) (le_max_left Cm 0))).2
    linarith
  have hs : (∑ p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log L) + (C + 2 / Real.log 2) := by linarith
  have hL2pos : 0 < Real.log L := by linarith
  have hexp : Real.exp (3 * ∑ p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) ≤
      Real.log L ^ 3 * K := by
    calc Real.exp (3 * ∑ p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ))
        ≤ Real.exp (3 * Real.log (Real.log L) + 3 * (C + 2 / Real.log 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.log L ^ 3 * K := by
          rw [Real.exp_add, hK, ← Real.log_rpow hL2pos, Real.exp_log (by positivity)]
          norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg hL0.le] at h1
  have hKL : Real.log L ^ 3 * K ≤ L := by
    have := mul_le_mul_of_nonneg_right h1 hK0.le
    rwa [mul_assoc, mul_comm L K, ← mul_assoc, one_div_mul_cancel hK0.ne', one_mul] at this
  exact le_trans (rhoFn_le_exp e) (le_trans hexp hKL)

/-! ## Term-by-term rewriting of `Mfun` -/

def Tm (lam η : ℝ) (b : ℤ) (x : ℕ) (cs : ℕ → ℝ) (a n d : ℕ) : ℝ :=
  cs d * Sbe b (a * d) * (if a * d ∣ n ∧ Qc lam η b x (a * d) (n / (a * d)) then (1 : ℝ) else 0)

lemma Tm_spec (lam η : ℝ) (b : ℤ) (x : ℕ) (cs : ℕ → ℝ) (a n d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (h : Tm lam η b x cs a n d ≠ 0) :
    Qc lam η b x (n / Pplus n) (Pplus n) ∧ a ∣ n ∧ n / Pplus n = a * d ∧
      cLam lam x cs (n / a) = cs d := by
  unfold Tm at h
  by_cases hc : a * d ∣ n ∧ Qc lam η b x (a * d) (n / (a * d))
  · obtain ⟨hdv, hQ⟩ := hc
    set q := n / (a * d) with hq
    have had0 : a * d ≠ 0 := by positivity
    have hn : n = a * d * q := (Nat.mul_div_cancel' hdv).symm
    have hqp : q.Prime := hQ.1
    have hPq : Pplus n = q := by rw [hn]; exact Pplus_mul_prime _ _ had0 hqp hQ.2.2.2.2
    have he : n / Pplus n = a * d := by rw [hPq, hn]; exact Nat.mul_div_cancel _ hqp.pos
    refine ⟨by rw [he, hPq]; exact hQ, ⟨d * q, by rw [hn]; ring⟩, he, ?_⟩
    have hna : n / a = d * q := by rw [hn, mul_assoc]; exact Nat.mul_div_cancel_left _ ha
    have hd0 : d ≠ 0 := by omega
    have hPd : Pplus d ≤ q :=
      le_trans (Pplus_le_of_dvd d (a * d) had0 (dvd_mul_left d a)) hQ.2.2.2.2
    have hPdq : Pplus (d * q) = q := Pplus_mul_prime d q hd0 hqp hPd
    unfold cLam
    rw [hna, hPdq, ite_eq_left_of_eq_true _ _ (eq_true hQ.2.2.2.1), Nat.mul_div_cancel _ hqp.pos]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero] at h
    exact absurd rfl h

lemma sum_Tm_le (lam η : ℝ) (b : ℤ) (x : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d)
    (a n : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b), Tm lam η b x cs a n d ≤
      if Qc lam η b x (n / Pplus n) (Pplus n) then
        (if a ∣ n then cLam lam x cs (n / a) else 0) * Sbe b (n / Pplus n) else 0 := by
  have hR0 : 0 ≤ (if Qc lam η b x (n / Pplus n) (Pplus n) then
        (if a ∣ n then cLam lam x cs (n / a) else 0) * Sbe b (n / Pplus n) else 0) := by
    split_ifs
    · exact mul_nonneg (cLam_nonneg _ _ _ hcs _) (Sbe_nonneg _ _)
    · simp
    · exact le_refl _
  set d0 := n / Pplus n / a with hd0
  have hsingle : ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b), Tm lam η b x cs a n d =
      if d0 ∈ Finset.Icc 1 (x + Int.natAbs b) then Tm lam η b x cs a n d0 else 0 := by
    split_ifs with hmem
    · apply Finset.sum_eq_single_of_mem d0 hmem
      intro d hd hne
      by_contra hT
      obtain ⟨-, -, he, -⟩ := Tm_spec lam η b x cs a n d ha (Finset.mem_Icc.mp hd).1 hT
      apply hne
      rw [hd0, he]; exact (Nat.mul_div_cancel_left d ha).symm
    · apply Finset.sum_eq_zero
      intro d hd
      by_contra hT
      obtain ⟨-, -, he, -⟩ := Tm_spec lam η b x cs a n d ha (Finset.mem_Icc.mp hd).1 hT
      apply hmem
      rw [hd0, he, Nat.mul_div_cancel_left d ha]; exact hd
  rw [hsingle]
  by_cases hmem : d0 ∈ Finset.Icc 1 (x + Int.natAbs b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    by_cases hT : Tm lam η b x cs a n d0 = 0
    · rw [hT]; exact hR0
    · obtain ⟨hQ, han, he, hc⟩ := Tm_spec lam η b x cs a n d0 ha (Finset.mem_Icc.mp hmem).1 hT
      rw [ite_eq_left_of_eq_true _ _ (eq_true hQ), ite_eq_left_of_eq_true _ _ (eq_true han), hc]
      unfold Tm
      rw [← he]
      have : (if n / Pplus n ∣ n ∧ Qc lam η b x (n / Pplus n) (n / (n / Pplus n)) then (1 : ℝ) else 0)
          ≤ 1 := by split_ifs <;> norm_num
      have h0 : 0 ≤ cs d0 * Sbe b (n / Pplus n) := mul_nonneg (hcs _) (Sbe_nonneg _ _)
      nlinarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]; exact hR0

lemma Mfun_eq (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) :
    Mfun flat lam η b x k j = ∑ n ∈ Finset.range (x + Int.natAbs b + 1),
      ∑ J ∈ chains k (BOf x), ∑ a ∈ AJ (lam0Of x) b J,
        ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          Tm lam η b x (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) a n d := by
  unfold Mfun rhs118
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  set cs := cStar flat (lam0Of x) b (BOf x) k (j - 1) J
  calc ∑ a ∈ AJ (lam0Of x) b J, ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          cs d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ)
      = ∑ a ∈ AJ (lam0Of x) b J, ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          ∑ n ∈ Finset.range (x + Int.natAbs b + 1), Tm lam η b x cs a n d := by
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro d hd
        have had : 1 ≤ a * d := Nat.one_le_iff_ne_zero.mpr
          (mul_ne_zero (by have := AJ_pos ha; omega) (by have := (Finset.mem_Icc.mp hd).1; omega))
        rw [piLam_eq lam η b x (a * d) had, Finset.mul_sum]
        rfl
    _ = ∑ a ∈ AJ (lam0Of x) b J, ∑ n ∈ Finset.range (x + Int.natAbs b + 1),
          ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b), Tm lam η b x cs a n d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma Fn_le (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j n : ℕ) :
    (∑ J ∈ chains k (BOf x), ∑ a ∈ AJ (lam0Of x) b J,
        ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          Tm lam η b x (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) a n d) ≤
      if Qc lam η b x (n / Pplus n) (Pplus n) then
        Sbe b (n / Pplus n) * Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x n else 0 := by
  have hT := fun J a (ha : a ∈ AJ (lam0Of x) b J) =>
    sum_Tm_le lam η b x (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)
      (fun d => cStar_nonneg _ _ _ _ _ _ _ d) a n (AJ_pos ha)
  by_cases hQ : Qc lam η b x (n / Pplus n) (Pplus n)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]
    unfold Wfun
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro J _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum; intro a ha
    refine le_trans (hT J a ha) (le_of_eq ?_)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]; split_ifs <;> ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]
    apply Finset.sum_nonpos; intro J _
    apply Finset.sum_nonpos; intro a ha
    refine le_trans (hT J a ha) (le_of_eq ?_)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]

/-! ## Pointwise comparison -/

/-- Integers divisible by the square of a prime `> exp(lam0)`. -/
def badP (lam0 : ℝ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ n

/-- Summand of `Sj`. -/
def Gn (flat : Bool) (η : ℝ) (b : ℤ) (x j n : ℕ) : ℝ :=
  if η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧ (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
      ArithmeticFunction.cardFactors n = j then rSel flat b n else 0

lemma rSel_nonneg (flat : Bool) (b : ℤ) (n : ℕ) : 0 ≤ rSel flat b n := by
  unfold rSel
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Sbe_nonneg _ _
  · simp only [↓reduceIte]; exact mul_nonneg (by split_ifs <;> norm_num) (Sbe_nonneg _ _)

lemma Gn_nonneg (flat : Bool) (η : ℝ) (b : ℤ) (x j n : ℕ) : 0 ≤ Gn flat η b x j n := by
  unfold Gn; split_ifs
  · exact rSel_nonneg _ _ _
  · exact le_rfl

lemma sum_Gn (flat : Bool) (η : ℝ) (b : ℤ) (x j : ℕ) :
    ∑ n ∈ Finset.range (x + Int.natAbs b + 1), Gn flat η b x j n = Sj flat η b x j := by
  unfold Sj Gn
  rw [Finset.sum_filter]

lemma pointwise (flat : Bool) (lam η lam0 L : ℝ) (b : ℤ) (hb : b ≠ 0) (x j n : ℕ) (Wn : ℝ)
    (_hW0 : 0 ≤ Wn) (hW1 : Wn ≤ 1)
    (hWs : n ≠ 0 → Wn ≠ 0 → ArithmeticFunction.cardFactors n = j ∧
      (flat = true → Squarefree n ∨ ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ n))
    (_hlam : Real.exp lam0 < (x : ℝ) ^ lam) (hb_lam : (Int.natAbs b : ℝ) < (x : ℝ) ^ lam)
    (hrho : ∀ e : ℕ, 1 ≤ e → e ≤ 2 * x → rhoFn e ≤ L) (hL0 : 0 ≤ L) (hxb : Int.natAbs b ≤ x) :
    (if Qc lam η b x (n / Pplus n) (Pplus n) then Sbe b (n / Pplus n) * Wn else 0) ≤
      Gn flat η b x j n + (if badP lam0 n then Sb b * L else 0) := by
  have hG0 := Gn_nonneg flat η b x j n
  have hB0 : 0 ≤ (if badP lam0 n then Sb b * L else 0) := by
    split_ifs
    · exact mul_nonneg (Sb_nonneg b) hL0
    · exact le_refl _
  by_cases hQ : Qc lam η b x (n / Pplus n) (Pplus n)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]; linarith
  rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]
  obtain ⟨hq, hI1, hI2, hqlam, -⟩ := hQ
  set q := Pplus n with hqdef
  set e := n / q with hedef
  obtain ⟨hqn, hn0⟩ := Pplus_prime_dvd n hq
  have hn : n = e * q := (Nat.div_mul_cancel hqn).symm
  have he0 : e ≠ 0 := by rintro h; rw [h, zero_mul] at hn; exact hn0 hn
  have hnle : n ≤ x + Int.natAbs b := by
    have hle : (n : ℝ) ≤ (x : ℝ) + (Int.natAbs b : ℝ) := by
      have hb : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
        have := neg_abs_le (b : ℝ)
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
      rw [← hn] at hI2
      linarith
    exact_mod_cast (by push_cast; exact hle : (n : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ))
  have he2x : e ≤ 2 * x := by
    have : e ≤ n := Nat.div_le_self n q
    omega
  have hSle : Sbe b e * Wn ≤ Sbe b e := mul_le_of_le_one_right (Sbe_nonneg _ _) hW1
  by_cases hWz : Wn = 0
  · rw [hWz, mul_zero]; linarith
  obtain ⟨hΩ, hflat⟩ := hWs hn0 hWz
  by_cases hbad : badP lam0 n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)]
    have h1 : Sbe b e ≤ Sb b * L :=
      le_trans (Sbe_le_rho b e) (mul_le_mul_of_nonneg_left
        (hrho e (Nat.one_le_iff_ne_zero.mpr he0) he2x) (Sb_nonneg b))
    linarith
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)]
  have hqb : ¬ q ∣ Int.natAbs b := by
    intro h
    have hle : q ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h
    have hleR : (q : ℝ) ≤ (Int.natAbs b : ℝ) := by exact_mod_cast hle
    linarith
  have hcop : Nat.Coprime e (Int.natAbs b) → Nat.Coprime n (Int.natAbs b) := by
    intro hc
    rw [hn]
    exact Nat.coprime_mul_iff_left.mpr ⟨hc, (Nat.Prime.coprime_iff_not_dvd hq).mpr hqb⟩
  have hSn : Sbe b e ≤ Sbe b n := Sbe_le b e n hn0 ⟨q, hn⟩ hcop
  rw [← hn] at hI1 hI2
  have hGn : Gn flat η b x j n = rSel flat b n := by
    unfold Gn
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hI1, hI2, hΩ⟩)]
  have hr : Sbe b n ≤ rSel flat b n := by
    unfold rSel
    cases flat
    · simp
    · simp only [↓reduceIte]
      rcases hflat rfl with hsq | ⟨l, hl, hle, hl2⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), one_mul]
      · exfalso
        exact hbad ⟨hn0, l, hl, hle, hl2⟩
  linarith

end KOA2U

open KOA2U

/-! ## Proof of `BlkA2U` -/

theorem blkA2U_proof : BlkA2U := by
  intro b hb flat R hR _ k hk η hη _ lam hl _ ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨x1, hx1⟩ := sb_small b (1 / 2) (by norm_num)
  obtain ⟨x2, hx2⟩ := rho_le_log
  obtain ⟨x3, hx3⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x4, hx4⟩ := ev_exp_lam0_ge (κ + 2) (4 / ε) (by positivity) (by positivity)
  have hxr : Tendsto (fun x : ℕ => (x : ℝ) ^ lam) atTop atTop :=
    (tendsto_rpow_atTop hl).comp tendsto_natCast_atTop_atTop
  obtain ⟨x5, hx5⟩ := eventually_atTop.mp (hxr.eventually (eventually_gt_atTop (Int.natAbs b : ℝ)))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (max (Int.natAbs b) 1)), ?_⟩
  intro x hx j hj1 hj2
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hxb : Int.natAbs b ≤ x := by omega
  have hxone : 1 ≤ x := by omega
  obtain ⟨hL2one, hsb⟩ := hx1 x hx1'
  have hLbig := hx3 x hx3'
  have hLl : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := le_trans (le_max_left _ _) hLbig
  have hL1 : 1 ≤ Real.log (x : ℝ) := le_trans (le_max_right _ _) hLbig
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  obtain ⟨_, hlam04, hexp_ge⟩ := hx4 x hx4'
  have hblam : (Int.natAbs b : ℝ) < (x : ℝ) ^ lam := hx5 x hx5'
  set r' := j - 1 - varpi b with hr'
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr', rp_cast j (varpi b) hj1]; exact hj2
  have hm : Real.log (Real.log (x : ℝ)) / 2 ≤ mb b x := by unfold mb; linarith
  have hHL := HL_lower b R hR x r' hL0 hL2one hj1 hr'R hm
  have hS0 := Sb_nonneg b
  set P : ℝ := Real.log (x : ℝ) ^ (-κ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hlow0 : 0 ≤ Sb b * (x : ℝ) * P / Real.log (x : ℝ) := by positivity
  have hSj0 : 0 ≤ Sj flat η b x j := Finset.sum_nonneg (fun n _ => rSel_nonneg _ _ _)
  by_cases hkB : BOf x < k
  · have : Mfun flat lam η b x k j = 0 := by
      unfold Mfun; rw [chains_empty hkB, Finset.sum_empty]
    rw [this]
    have : 0 ≤ ε * HL b x r' := mul_nonneg hε.le (le_trans hlow0 hHL)
    linarith
  push Not at hkB
  have hM : MarksBelow lam (lam0Of x) x (BOf x) :=
    marks_below lam x hL1 hxpos (small_pow5 lam _ hl hL1 hLl)
  have hexp : Real.exp (lam0Of x) < (x : ℝ) ^ lam := by
    have h1 := hM 1 le_rfl (by omega)
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) h1
    push_cast; linarith
  have hx1r : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hxone) hl.le
  set W := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x with hWdef
  have hj : j - 1 + 1 = j := by omega
  have hpt : ∀ n ∈ Finset.range (x + Int.natAbs b + 1),
      (∑ J ∈ chains k (BOf x), ∑ a ∈ AJ (lam0Of x) b J,
          ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
            Tm lam η b x (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) a n d) ≤
        Gn flat η b x j n + (if badP (lam0Of x) n then Sb b * Real.log (x : ℝ) else 0) := by
    intro n _
    refine le_trans (Fn_le flat lam η b x k j n) ?_
    apply pointwise flat lam η (lam0Of x) (Real.log (x : ℝ)) b hb x j n (W n)
      (Wfun_nonneg _ _ _ _ _ _ _ _ _)
      (Wfun_le_one flat lam _ b _ k _ x n hk hb (by linarith) hx1r hM)
    · intro hn0 hW
      have := Wfun_spec flat lam _ b _ k (j - 1) x n hn0 hk (by linarith) hx1r hM hW
      rw [hj] at this
      exact this
    · exact hexp
    · exact hblam
    · intro e he1 he2x; exact hx2 x hx2' e he1 he2x
    · exact hL0.le
    · exact hxb
  have hsum : Mfun flat lam η b x k j ≤ Sj flat η b x j +
      Sb b * Real.log (x : ℝ) *
        ((((Finset.range (x + Int.natAbs b + 1)).filter (badP (lam0Of x))).card : ℕ) : ℝ) := by
    rw [Mfun_eq]
    refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, sum_Gn, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  set Y : ℕ := Nat.floor (Real.exp (lam0Of x)) with hYdef
  have hexp1 : 2 ≤ Real.exp (lam0Of x) := by
    have := Real.add_one_le_exp (lam0Of x); linarith
  have hY1 : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hYle : (Y : ℝ) ≤ Real.exp (lam0Of x) := Nat.floor_le (Real.exp_pos _).le
  have hYge : Real.exp (lam0Of x) / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of x)); linarith
  have hsub : (Finset.range (x + Int.natAbs b + 1)).filter (badP (lam0Of x)) ⊆
      (Finset.range (x + Int.natAbs b + 1)).filter (fun n => n ≠ 0 ∧
        ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnr, hn0, l, hl, hle, hl2⟩ := hn
    refine ⟨hnr, hn0, l, hl, ?_, hl2⟩
    have : (Y : ℝ) < (l : ℝ) := lt_of_le_of_lt hYle hle
    exact_mod_cast this
  have hcnt : ((((Finset.range (x + Int.natAbs b + 1)).filter (badP (lam0Of x))).card : ℕ) : ℝ) ≤
      ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) (bad_count (x + Int.natAbs b) Y hY1)
  have hxadd : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    push_cast
    have : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxb
    linarith
  have hLpow : Real.log (x : ℝ) ^ (κ + 2) * P = Real.log (x : ℝ) ^ 2 := by
    rw [hP, ← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have htail : Sb b * Real.log (x : ℝ) * (((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ)) ≤
      ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) := by
    have hYpos : 0 < (Y : ℝ) := by linarith
    have h1 : ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ) ≤ 4 * (x : ℝ) / Real.exp (lam0Of x) := by
      calc ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ)
          ≤ (2 * (x : ℝ)) / (Real.exp (lam0Of x) / 2) :=
            div_le_div₀ (by positivity) hxadd (by positivity) hYge
        _ = 4 * (x : ℝ) / Real.exp (lam0Of x) := by ring
    have h2 : 4 * (x : ℝ) / Real.exp (lam0Of x) ≤ ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2) := by
      calc 4 * (x : ℝ) / Real.exp (lam0Of x)
          ≤ 4 * (x : ℝ) / (4 / ε * Real.log (x : ℝ) ^ (κ + 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
        _ = ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2) := by field_simp
    have h3 : Sb b * Real.log (x : ℝ) * (ε * (x : ℝ) / Real.log (x : ℝ) ^ (κ + 2)) =
        ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) := by
      have hne1 : Real.log (x : ℝ) ^ (κ + 2) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
      have hne2 : Real.log (x : ℝ) ≠ 0 := hL0.ne'
      have hPeq : P = Real.log (x : ℝ) ^ 2 / Real.log (x : ℝ) ^ (κ + 2) := by
        rw [eq_div_iff hne1, mul_comm]; exact hLpow
      rw [hPeq]; field_simp
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hS0 hL0.le)
    linarith
  have hmul_cnt := mul_le_mul_of_nonneg_left hcnt (mul_nonneg hS0 hL0.le)
  have h3 : ε * (Sb b * (x : ℝ) * P / Real.log (x : ℝ)) ≤ ε * HL b x r' :=
    mul_le_mul_of_nonneg_left hHL hε.le
  linarith

end

end KcSatheShift

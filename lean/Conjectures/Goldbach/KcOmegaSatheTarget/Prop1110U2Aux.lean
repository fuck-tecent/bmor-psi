import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110UDefs
import Conjectures.Goldbach.KcOmegaSatheTarget.HypH
import Conjectures.Goldbach.KcTargetLem105MertensShort

/-!
# Auxiliary bounds for case (2) of Section 11.9 (KOC)

* the number of prime factors of `N` is at most `2 log N`;
* the marks of one dyadic interval have `Σ 1/p ≥ log 2 - 1/2 - 2 log N / y` (Mertens, from the
  verified KcTargetLem105MertensShort under GRH);
* the blocks `[blkA i, blkB i]` lie in `[1, B]` and have `B/k - 3` indices.
-/

namespace KcSatheTarget

namespace U1110

noncomputable section

open Finset Filter
open scoped Classical

lemma card_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    ((N.primeFactors.card : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : ((2 : ℝ)) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h1.trans h2
  have h4 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have h5 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h6 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  nlinarith

/-- Mertens for the primes of `(y, y²]` not dividing `N`. -/
lemma mertens_mark_lower : ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → ∀ N : ℕ, 1 ≤ N →
    Real.log 2 - 1 / 2 - 2 * Real.log (N : ℝ) / y ≤
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
        (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ ¬ (p ∣ N)), (1 : ℝ) / (p : ℝ) := by
  obtain ⟨Cm, hCm, hMert⟩ :=
    Conjectures.Goldbach.KcTargetLem105MertensShort (1 / 2) (by norm_num) nonvanish_half
  obtain ⟨Y₀, hY₀3, hY₀⟩ := mertens_err_small Cm hCm
  refine ⟨Y₀, hY₀3, fun y hy N hN => ?_⟩
  have hy3 : 3 ≤ y := le_trans hY₀3 hy
  have hM := (abs_le.mp (hMert y hy3)).1
  have hE := hY₀ y hy
  set S := (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))
  have hsplit : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ S.filter (fun p => ¬ (p ∣ N)), (1 : ℝ) / (p : ℝ) +
      ∑ p ∈ S.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hfilt : S.filter (fun p => ¬ (p ∣ N)) = (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ ¬ (p ∣ N)) := by
    rw [Finset.filter_filter]
    congr 1
    ext p
    tauto
  have hdiv : ∑ p ∈ S.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) / y := by
    have hsub : S.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp' := (Finset.mem_filter.mp hp.1).2
      rw [Nat.mem_primeFactors]
      exact ⟨hp'.1, hp.2, by omega⟩
    have hy0 : 0 < y := by linarith
    calc ∑ p ∈ S.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S.filter (fun p => p ∣ N), (1 : ℝ) / y := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact one_div_le_one_div_of_le hy0 hp'.2.le
      _ = ((S.filter (fun p => p ∣ N)).card : ℝ) / y := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((N.primeFactors.card : ℕ) : ℝ) / y := by
          apply div_le_div_of_nonneg_right _ hy0.le
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * Real.log (N : ℝ) / y :=
          div_le_div_of_nonneg_right (card_primeFactors_le N hN) hy0.le
  rw [← hfilt]
  linarith

lemma mark_sq (lam0 : ℝ) (h : ℕ) (hh : 1 ≤ h) :
    Real.exp (((2:ℕ)^(h-1) : ℝ) * lam0) ^ 2 = Real.exp (((2:ℕ)^h : ℝ) * lam0) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

lemma markP_lower (lam0 : ℝ) (N h : ℕ) (hh : 1 ≤ h) (c : ℝ)
    (hc : c ≤ ∑ p ∈ (Finset.Icc 1 (Nat.floor (Real.exp (((2:ℕ)^(h-1) : ℝ) * lam0) ^ 2))).filter
        (fun p : ℕ => Nat.Prime p ∧ Real.exp (((2:ℕ)^(h-1) : ℝ) * lam0) < (p : ℝ) ∧ ¬ (p ∣ N)),
        (1 : ℝ) / (p : ℝ)) :
    c ≤ ∑ p ∈ markP lam0 N h, (1 : ℝ) / (p : ℝ) := by
  refine le_trans hc (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨_, hp2⟩, hpr, hlo, hN⟩ := hp
  rw [mark_sq lam0 h hh] at hp2
  have hpos : 0 ≤ Real.exp (((2:ℕ)^h : ℝ) * lam0) := (Real.exp_pos _).le
  unfold markP
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hpr, hlo, le_trans (Nat.cast_le.mpr hp2) (Nat.floor_le hpos), ?_⟩
  rw [Int.natCast_dvd_natCast]
  exact hN

lemma markP_disj (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (N : ℕ) {h h' : ℕ} (hh : 1 ≤ h) (hlt : h < h') :
    Disjoint (markP lam0 N h) (markP lam0 N h') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  have h1 : (p : ℝ) ≤ Real.exp (((2:ℕ)^h : ℝ) * lam0) := (Finset.mem_filter.mp hp).2.2.2.1
  have h2 : Real.exp (((2:ℕ)^(h'-1) : ℝ) * lam0) < (p : ℝ) := (Finset.mem_filter.mp hp').2.2.1
  have hpow : (((2:ℕ)^h : ℕ) : ℝ) ≤ (((2:ℕ)^(h'-1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have : Real.exp (((2:ℕ)^h : ℝ) * lam0) ≤ Real.exp (((2:ℕ)^(h'-1) : ℝ) * lam0) := by
    apply Real.exp_le_exp.mpr
    push_cast at hpow ⊢
    exact mul_le_mul_of_nonneg_right hpow hlam0
  linarith

/-- the set `V_i` of (11.19): the marks with index in the `i`-th block -/
def Vset (lam0 : ℝ) (N B k i : ℕ) : Finset ℕ :=
  (Finset.Icc (blkA B k i) (blkB B k i)).biUnion (markP lam0 N)

lemma Vset_sum (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (N B k i : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Vset lam0 N B k i, f p =
      ∑ h ∈ Finset.Icc (blkA B k i) (blkB B k i), ∑ p ∈ markP lam0 N h, f p := by
  unfold Vset
  rw [Finset.sum_biUnion]
  intro h hh h' hh' hne
  have h1 : 1 ≤ h := le_trans (by unfold blkA; omega) (Finset.mem_Icc.mp hh).1
  have h1' : 1 ≤ h' := le_trans (by unfold blkA; omega) (Finset.mem_Icc.mp hh').1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact markP_disj lam0 hlam0 N h1 hlt
  · exact (markP_disj lam0 hlam0 N h1' hgt).symm

lemma blk_card (B k i : ℕ) : (Finset.Icc (blkA B k i) (blkB B k i)).card = B / k - 3 := by
  rw [Nat.card_Icc]
  unfold blkA blkB
  generalize i * (B / k) = t
  omega

lemma blk_le (B k i : ℕ) (hk : 1 ≤ k) (hi : i < k) : blkB B k i ≤ B := by
  unfold blkB
  have h1 : (i + 1) * (B / k) ≤ k * (B / k) := Nat.mul_le_mul_right _ (by omega)
  have h2 : k * (B / k) ≤ B := Nat.mul_div_le B k
  rw [add_mul, one_mul] at h1
  generalize i * (B / k) = t at h1 ⊢
  generalize k * (B / k) = w at h1 h2
  generalize B / k = u at h1 ⊢
  omega

lemma mem_Vset (lam0 : ℝ) (N B k i p : ℕ) (hp : p ∈ Vset lam0 N B k i) :
    ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧ p ∈ markP lam0 N h := by
  unfold Vset at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨h, hh, hp⟩ := hp
  exact ⟨h, (Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2, hp⟩

/-- if `e` misses the `i`-th block, no element of `V_i` divides `e` -/
lemma not_dvd_of_miss (lam0 : ℝ) (N B k i e : ℕ) (he : 1 ≤ e)
    (hmiss : ∀ h, blkA B k i ≤ h → h ≤ blkB B k i → omegaI lam0 N h e = 0) :
    ∀ p ∈ Vset lam0 N B k i, ¬ (p ∣ e) := by
  intro p hp hpe
  obtain ⟨h, h1, h2, hph⟩ := mem_Vset lam0 N B k i p hp
  have h0 := hmiss h h1 h2
  unfold omegaI at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hm := Finset.mem_filter.mp hph
  apply h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hpe)))
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hpe⟩

/-- the weight `t_p` of Lemma 11.5 at the base point `b = N` -/
def tpN (N : ℕ) (p : ℕ) : ℝ :=
  if p = 2 then (if Odd (N : ℤ) then 1 / 2 else 0)
  else if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) else 0

lemma tp_ge (N p : ℕ) (hp : 2 < p) (hpN : ¬ ((p : ℤ) ∣ (N : ℤ))) : 1 / (p : ℝ) ≤ tpN N p := by
  unfold tpN
  rw [if_neg (by omega), if_pos ⟨hp, hpN⟩]
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

lemma mark_gt (lam0 : ℝ) (hl : 1 ≤ lam0) (N h p : ℕ) (hp : p ∈ markP lam0 N h) :
    Real.exp lam0 < (p : ℝ) ∧ 2 < p ∧ Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := by
  have hm := Finset.mem_filter.mp hp
  have h1 := exp_le_mark lam0 (by linarith) (h - 1)
  have hlt : Real.exp lam0 < (p : ℝ) := lt_of_le_of_lt h1 hm.2.2.1
  have he : (2 : ℝ) < Real.exp lam0 := by
    have := Real.add_one_lt_exp (show lam0 ≠ 0 by linarith)
    linarith
  refine ⟨hlt, ?_, hm.2.1, hm.2.2.2.2⟩
  have : (2 : ℝ) < p := by linarith
  exact_mod_cast this

lemma Vset_tp (lam0 : ℝ) (hl : 1 ≤ lam0) (N B k i : ℕ) (hN : 1 ≤ N) (Y₀ : ℝ)
    (hYm : ∀ y : ℝ, Y₀ ≤ y → ∀ N : ℕ, 1 ≤ N →
      Real.log 2 - 1 / 2 - 2 * Real.log (N : ℝ) / y ≤
        ∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
          (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ ¬ (p ∣ N)), (1 : ℝ) / (p : ℝ))
    (hY : Y₀ ≤ Real.exp lam0) :
    ((B / k - 3 : ℕ) : ℝ) * (Real.log 2 - 1 / 2 - 2 * Real.log (N : ℝ) / Real.exp lam0) ≤
      ∑ p ∈ Vset lam0 N B k i, tpN N p := by
  have hge : ∑ p ∈ Vset lam0 N B k i, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Vset lam0 N B k i, tpN N p := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h, _, _, hph⟩ := mem_Vset lam0 N B k i p hp
    obtain ⟨_, hp2, _, hpN⟩ := mark_gt lam0 hl N h p hph
    exact tp_ge N p hp2 hpN
  refine le_trans ?_ hge
  rw [Vset_sum lam0 (by linarith) N B k i, ← blk_card B k i, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun h hh => ?_
  have h1 : 1 ≤ h := le_trans (by unfold blkA; omega) (Finset.mem_Icc.mp hh).1
  set y := Real.exp (((2:ℕ)^(h-1) : ℝ) * lam0) with hy
  have hyl : Real.exp lam0 ≤ y := exp_le_mark lam0 (by linarith) (h - 1)
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hc : Real.log 2 - 1 / 2 - 2 * Real.log (N : ℝ) / Real.exp lam0 ≤
      Real.log 2 - 1 / 2 - 2 * Real.log (N : ℝ) / y := by
    have : 2 * Real.log (N : ℝ) / y ≤ 2 * Real.log (N : ℝ) / Real.exp lam0 :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hyl
    linarith
  exact markP_lower lam0 N h h1 _ (le_trans hc (hYm y (le_trans hY hyl) N hN))

/-- `(2 + t/2)^2 e^{-t/2} ≤ 72 e^{-t/3}` for `t ≥ 0` -/
lemma poly_exp (t : ℝ) (ht : 0 ≤ t) :
    (2 + t / 2) ^ 2 * Real.exp (-(t / 2)) ≤ 72 * Real.exp (-(t / 3)) := by
  have h1 : 1 + t / 6 + (t / 6) ^ 2 / 2 ≤ Real.exp (t / 6) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 6 by positivity)
    linarith
  have h2 : (2 + t / 2) ^ 2 ≤ 72 * Real.exp (t / 6) := by nlinarith
  have h3 : Real.exp (-(t / 3)) = Real.exp (t / 6) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  have := Real.exp_pos (-(t / 2))
  nlinarith

lemma B_lower (Bs : ℝ) (hBs : 1 ≤ Bs) (k : ℕ) (hk : 1 ≤ k) : ∃ T : ℝ, 1 ≤ T ∧ ∀ N : ℕ,
    T ≤ Real.log (Real.log (N : ℝ)) →
      Real.log (Real.log (N : ℝ)) / (400 * k) ≤ ((BOf Bs N / k - 3 : ℕ) : ℝ) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 400 by norm_num))
  have hlB : 0 ≤ Real.log Bs := Real.log_nonneg hBs
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨max (max T₁ 1) (max (400 * Real.log Bs) (216 * (1 + 4 * (k : ℝ)))), le_max_of_le_left
    (le_max_right _ _), fun N hN => ?_⟩
  set L := Real.log (N : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hT1 : T₁ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hL21 : 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hLB : 400 * Real.log Bs ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hLk : 216 * (1 + 4 * (k : ℝ)) ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · have : L2 = 0 := by rw [hL2def, ← h, Real.log_zero]
      linarith
  have hlogL2 : Real.log L2 ≤ L2 / 400 := by
    have := hT₁ L2 hT1
    simp only [id, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (Real.log_nonneg hL21), abs_of_nonneg (by linarith)] at this
    linarith
  have hlam0 : 0 < lam0Of Bs N := by unfold lam0Of; positivity
  set X := L ^ ((1 : ℝ) / 100) / lam0Of Bs N with hX
  have hlogX : L2 / 200 ≤ Real.log X := by
    rw [hX, Real.log_div (Real.rpow_pos_of_pos hLpos _).ne' hlam0.ne', Real.log_rpow hLpos,
      lam0Of, ← hLdef, Real.log_mul (by linarith) (by linarith)]
    linarith
  have hlog2 : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBge : L2 / 140 - 1 ≤ (BOf Bs N : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.log X / Real.log 2)
    have h2 : L2 / 140 ≤ Real.log X / Real.log 2 := by
      rw [le_div_iff₀ hlog2p]
      nlinarith
    have : (BOf Bs N : ℝ) = (Nat.floor (Real.log X / Real.log 2) : ℝ) := rfl
    linarith
  have hdiv : (BOf Bs N : ℝ) / k - 1 ≤ ((BOf Bs N / k : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod (BOf Bs N) k
    have h2 := Nat.mod_lt (BOf Bs N) (show k > 0 by omega)
    have h3 : (BOf Bs N : ℝ) < ((BOf Bs N / k : ℕ) : ℝ) * k + k := by
      have : BOf Bs N < BOf Bs N / k * k + k := by
        have := Nat.mul_comm k (BOf Bs N / k)
        omega
      exact_mod_cast this
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hsub : ((BOf Bs N / k : ℕ) : ℝ) - 3 ≤ ((BOf Bs N / k - 3 : ℕ) : ℝ) := by
    have : BOf Bs N / k ≤ (BOf Bs N / k - 3) + 3 := by omega
    have : ((BOf Bs N / k : ℕ) : ℝ) ≤ ((BOf Bs N / k - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  have hfin : L2 / (400 * k) ≤ (L2 / 140 - 1) / k - 4 := by
    rw [div_sub' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmono : (L2 / 140 - 1) / k ≤ (BOf Bs N : ℝ) / k :=
    div_le_div_of_nonneg_right hBge (by positivity)
  linarith

/-! ## The cofactor -/

lemma Pplus_spec (n : ℕ) (hn : 2 ≤ n) :
    Pplus n ∈ n.primeFactors ∧ ∀ p ∈ n.primeFactors, p ≤ Pplus n := by
  have hne : n.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]
    omega
  unfold Pplus
  rw [dif_pos hne]
  exact ⟨Finset.max'_mem _ _, fun p hp => Finset.le_max' _ p hp⟩

lemma cofactor_facts (n : ℕ) (hn : 2 ≤ n) :
    let q := Pplus n
    let e := n / q
    q.Prime ∧ e * q = n ∧ 1 ≤ e ∧ e.primeFactors.sup id ≤ q ∧
      ArithmeticFunction.cardFactors e + 1 = ArithmeticFunction.cardFactors n := by
  intro q e
  obtain ⟨hq, hmax⟩ := Pplus_spec n hn
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have heq : e * q = n := Nat.div_mul_cancel hqd
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heq
    omega
  refine ⟨hqp, heq, Nat.one_le_iff_ne_zero.mpr he0, ?_, ?_⟩
  · apply Finset.sup_le
    intro p hp
    have hpn : p ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, Dvd.dvd.trans hp.2.1 ⟨q, heq.symm⟩, by omega⟩
    exact hmax p hpn
  · rw [← heq, ArithmeticFunction.cardFactors_mul he0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp]



lemma cofE_dvd (N p : ℕ) : cofE N p ∣ N - p := by
  unfold cofE
  by_cases hn : 2 ≤ N - p
  · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (Pplus_spec (N - p) hn).1)
  · have hP : Pplus (N - p) = 1 := by
      unfold Pplus
      rw [dif_neg]
      rw [Finset.not_nonempty_iff_eq_empty, Nat.primeFactors_eq_empty]
      omega
    rw [hP, Nat.div_one]

/-- (2a) `(e, N) > 1` forces `p ∣ N`. -/
lemma count_ncop (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (hS : ∀ p ∈ S, p < N ∧ p.Prime) :
    (((S.filter (fun p => ¬ Nat.Coprime (cofE N p) N)).card : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  refine le_trans ?_ (card_primeFactors_le N hN)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpN, hpp⟩ := hS p hp.1
  rw [Nat.Prime.not_coprime_iff_dvd] at hp
  obtain ⟨l, hl, hle, hlN⟩ := hp.2
  have hln : l ∣ N - p := Dvd.dvd.trans hle (cofE_dvd N p)
  have hlp : l ∣ p := by
    have := Nat.dvd_sub hlN hln
    rwa [Nat.sub_sub_self hpN.le] at this
  have := (Nat.prime_dvd_prime_iff_eq hl hpp).mp hlp
  subst this
  rw [Nat.mem_primeFactors]
  exact ⟨hl, hlN, by omega⟩

/-- (2a') `N e` odd forces `p = 2`. -/
lemma count_odd (S : Finset ℕ) (N j : ℕ) (hj : 3 ≤ j ∨ Even N)
    (hS : ∀ p ∈ S, p < N ∧ p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = j) (hj2 : 2 ≤ j) :
    (((S.filter (fun p => ¬ Even (N * cofE N p))).card : ℕ) : ℝ) ≤ 1 := by
  have hsub : S.filter (fun p => ¬ Even (N * cofE N p)) ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpN, hpp, hΩ⟩ := hS p hp.1
    rw [Finset.mem_singleton]
    by_contra hp2
    have hce : cofE N p = (N - p) / Pplus (N - p) := rfl
    have hodd : ¬ Even N ∧ ¬ Even (cofE N p) := by
      rw [Nat.even_mul] at hp
      push_neg at hp
      exact ⟨Nat.not_even_iff_odd.mpr hp.2.1, Nat.not_even_iff_odd.mpr hp.2.2⟩
    have hj3 : 3 ≤ j := by rcases hj with h | h; exact h; exact absurd h hodd.1
    have hn2 : 2 ≤ N - p := by
      by_contra h
      have : N - p = 0 ∨ N - p = 1 := by omega
      rcases this with h0 | h0 <;> rw [h0] at hΩ <;> simp at hΩ <;> omega
    obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts (N - p) hn2
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    have hneven : Even (N - p) := by
      rw [Nat.not_even_iff_odd] at hodd
      exact Nat.Odd.sub_odd hodd.1 hpodd
    have h2q : 2 ∣ Pplus (N - p) := by
      have h2n : 2 ∣ cofE N p * Pplus (N - p) := by
        rw [cofE, heq]; exact even_iff_two_dvd.mp hneven
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2n with h | h
      · exact absurd (even_iff_two_dvd.mpr h) hodd.2
      · exact h
    have hq2 : Pplus (N - p) = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q).symm
    have he1' : cofE N p = 1 := by
      by_contra hne
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show cofE N p ≠ 1 from hne)
      have hrle : r ≤ 2 := by
        have : r ∈ (cofE N p).primeFactors := by
          rw [Nat.mem_primeFactors]; exact ⟨hr, hrd, by rw [hce]; omega⟩
        have := Finset.le_sup (f := id) this
        rw [hce] at this
        exact le_trans this (hsup.trans (le_of_eq hq2))
      have hr2 : r = 2 := le_antisymm hrle hr.two_le
      subst hr2
      exact hodd.2 (even_iff_two_dvd.mpr hrd)
    have : N - p = 2 := by
      rw [hce] at he1'
      rw [← heq, he1', hq2]
    rw [this, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at hΩ
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  exact_mod_cast this

/-- (2b) flawed integers. -/
lemma count_flawed (S : Finset ℕ) (N : ℕ) (lam0 : ℝ) (hY : 1 ≤ Nat.floor (Real.exp lam0))
    (hS : ∀ p ∈ S, p < N) :
    (((S.filter (fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ N - p)).card : ℕ) : ℝ)
      ≤ (N : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := by
  refine le_trans ?_ (bad_count N _ hY)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpN := hS p hp'.1
    obtain ⟨l, hl, hlY, hld⟩ := hp'.2
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
    exact ⟨by omega, by omega, l, hl, (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
  · intro p hp q hq hpq
    have h1 := hS p (Finset.mem_filter.mp hp).1
    have h2 := hS q (Finset.mem_filter.mp hq).1
    have : N - p = N - q := hpq
    omega


lemma Mx_le_Mr (x : ℝ) (hx : 1 ≤ x) (r : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) (S : ℕ → Prop)
    (V : Finset ℕ) (hSV : ∀ d, 1 ≤ d → S d → ∀ p ∈ V, ¬ p ∣ d) :
    (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then w d / (d : ℝ) else 0) ≤
      ∑ d ∈ (Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0 := by
  set P : ℕ → Prop := fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e)
    with hP
  have hf2 : ∀ d, 0 ≤ (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) := by
    intro d
    split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg _)
  calc (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then w d / (d : ℝ) else 0)
      ≤ ∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
          if P d then (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0)
          else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases hc : 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        · have hPd : P d := ⟨hc.2.2.2, hSV d hc.1 hc.2.1⟩
          rw [if_pos hc, if_pos hPd, if_pos ⟨hc.1, hc.2.2.1⟩]
        · rw [if_neg hc]
          split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg _)
    _ = ∑ d ∈ (Finset.range (Nat.floor (x ^ (r : ℝ)) + 1)).filter P,
          (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) := by
        rw [Finset.sum_filter]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hf2 d)
        apply Finset.filter_subset_filter
        intro d hd
        rw [Finset.mem_range] at hd ⊢
        have hle : Nat.floor (x ^ (r : ℝ)) ≤ Nat.floor ((3 * x) ^ (r : ℝ)) := by
          apply Nat.floor_le_floor
          exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _)
        omega

end

end U1110

end KcSatheTarget

import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P079
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII.
Source SHA256 5c073e94a56f181df6a442ac020b0b2bc6c0367f9c4fd4f6f08fcb94a21432fd; Git blob 647d149af45f3aeeac9d7b98e287314f0ad5e5ff.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001


/-! The Type II part of Proposition 7.1 (paper p. 37) from blockII with the factor `ς(c)`
(owner KSA).  `T₃(F)` is split into dyadic ranges `d ∼ M₁`, `r ∼ M₂` with
`M = 2^j ⌊x^(1/10)⌋`; each pair with `x^(3/4) ≤ M₁ M₂ ≤ x` is bounded by BlockIISigma with
`ζβ = ζ'`, `δ = 1/11`, `c = W 1_primes`, `ς = 2 L^(-1/2)`, `β_r = L^(C-1) c_V(r) R_z(r)`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftP71

namespace T2

open KcShiftTII KcShiftTII.HA

/-! ## The mark exponent -/

lemma t_mono {F₁ F₂ c : ℝ} (h : F₁ ≤ F₂) :
    F₁ + min 1 ((1 / 2) * (c - F₁)) ≤ F₂ + min 1 ((1 / 2) * (c - F₂)) := by
  rw [show F₂ + min 1 ((1 / 2) * (c - F₂)) = min (F₂ + 1) (F₂ + (1 / 2) * (c - F₂)) from
    (min_add_add_left _ _ _).symm]
  exact le_min (by linarith [min_le_left 1 ((1 / 2) * (c - F₁))])
    (by linarith [min_le_right 1 ((1 / 2) * (c - F₁))])

lemma B0_le {θ₂ ζ ι ϱ C E ζ' : ℝ} {k : ℕ} (hζ : ζ ≤ ζ') :
    B0par (1 / 11) C E ζ' ζ' ι ϱ k ≤ B071 θ₂ ζ ι ϱ C E k := by
  have hF : Fpar C E ζ' ζ' ≤ E + 4 * C - 2 * ζ := by unfold Fpar; linarith
  have ht := t_mono (c := (1 / 2) * (ι * (k : ℝ) - ϱ)) hF
  simp only [B071, B0par, A0par, A2par, tpar]
  refine max_le_max (max_le_max ?_ ?_) ?_
  · linarith
  · linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith

/-! ## The objects of blockII and of the frozen statement -/

section Sets

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}

lemma markSet_eq (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (i : Fin k) :
    KcShiftTII.markSet x N k lam i = markSet71 k lam i := by
  have hik : lam ((i : ℕ) + 1) ≤ lam k := lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) :=
    Real.exp_le_exp.mpr (by linarith)
  ext ℓ
  simp only [KcShiftTII.markSet, markSet71, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi⟩
    refine ⟨⟨h1, ?_⟩, hp, hlo, hhi⟩
    have : (ℓ : ℝ) ≤ (Nat.ceil (Real.exp (2 * lam k)) : ℝ) :=
      le_trans (le_trans hhi hexp) (Nat.le_ceil _)
    exact_mod_cast this
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi⟩
    refine ⟨⟨h1, ?_⟩, hp, hlo, hhi⟩
    have : ℓ ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans (le_trans hhi hexp) h5)
    omega

lemma Vmass_eq (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) : KcShiftTII.Vmass x N k lam = Vmass71 k lam := by
  unfold KcShiftTII.Vmass Vmass71
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [markSet_eq hF hB hL h5 i]

lemma InA_iff (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔ InA71 k lam a := by
  have hfe : ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k lam i)).card =
      (a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam i)).card := by
    intro i
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, markSet_eq hF hB hL h5 i]
  unfold KcShiftTII.InA InA71
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => by rw [← hfe i]; exact h3 i⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => by rw [hfe i]; exact h3 i⟩

lemma Aset_eq (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x)
    (h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x) :
    KcShiftTII.Aset x N k lam = Aset71 k lam := by
  ext a
  simp only [KcShiftTII.Aset, Aset71, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hA⟩
    have hb := (InA_exp_bounds hF hB hL hk hA).2
    refine ⟨⟨h1, ?_⟩, (InA_iff (N := N) hF hB hL h5 a).mp hA⟩
    have : (a : ℝ) ≤ (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)) : ℝ) :=
      le_trans hb (Nat.le_ceil _)
    exact_mod_cast this
  · rintro ⟨⟨h1, _⟩, hA⟩
    have hA' := (InA_iff (N := N) hF hB hL h5 a).mpr hA
    have hb := (InA_exp_bounds hF hB hL hk hA').2
    refine ⟨⟨h1, ?_⟩, hA'⟩
    have : a ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans hb h5')
    omega

end Sets

/-! ## The function `F` -/

section F

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}

lemma F71_zero_of_lt (hWJ : WJ71 x k lam W u v) {n : ℕ} (hn : x < (n : ℝ)) :
    F71 x N k lam W u v n = 0 := by
  unfold F71
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, _, h⟩
  have := (hWJ.2.2 a ha).2.2
  linarith

lemma F71_zero_of_small (hWJ : WJ71 x k lam W u v) {n : ℕ}
    (hn : (n : ℝ) < 4 * x ^ (3 / 4 : ℝ)) : F71 x N k lam W u v n = 0 := by
  unfold F71
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, h, _⟩
  have := (hWJ.2.2 a ha).1
  linarith

/-- The inner sum over `q` for one multiplier `a`. -/
lemma sum_q_eq (a n : ℕ) (ha : 1 ≤ a) (hnx : u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → (n : ℝ) ≤ x) :
    (∑ q ∈ rng x N, if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧
        (n : ℝ) ≤ v a) then W (q : ℝ) else 0) =
      if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a then
        (if Nat.Prime (((n : ℤ) - N).toNat / a) then W ((((n : ℤ) - N).toNat / a : ℕ) : ℝ)
          else 0) else 0 := by
  classical
  by_cases hI : u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
  swap
  · rw [if_neg (fun h => hI h.2.2)]
    exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hI h.2.2)
  have hnx' := hnx hI.1 hI.2
  by_cases hd : 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
  · rw [if_pos ⟨hd.1, hd.2, hI⟩]
    obtain ⟨q₀, hq₀⟩ := hd.2
    have ha0 : 0 < a := ha
    have hdiv : ((n : ℤ) - N).toNat / a = q₀ := by rw [hq₀, Nat.mul_div_cancel_left _ ha0]
    rw [hdiv]
    have hq₀Z : (a : ℤ) * (q₀ : ℤ) = (n : ℤ) - N := by
      have : (((n : ℤ) - N).toNat : ℤ) = (n : ℤ) - N := Int.toNat_of_nonneg hd.1.le
      rw [← this, hq₀]; push_cast; ring
    have hq₀rng : q₀ ∈ rng x N := by
      unfold rng
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have h1 : q₀ ≤ ((n : ℤ) - N).toNat := by
        rw [hq₀]; exact Nat.le_mul_of_pos_left q₀ ha0
      have h2 : ((((n : ℤ) - N).toNat : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by
        have : (((n : ℤ) - N).toNat : ℤ) = (n : ℤ) - N := Int.toNat_of_nonneg hd.1.le
        have h' : ((((n : ℤ) - N).toNat : ℤ) : ℝ) = (((n : ℤ) - N : ℤ) : ℝ) := by rw [this]
        push_cast at h'; exact h'
      have h3 : (q₀ : ℝ) ≤ (n : ℝ) - (N : ℝ) := by rw [← h2]; exact_mod_cast h1
      have h4 : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have := neg_abs_le (N : ℝ)
        rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      linarith
    rw [Finset.sum_eq_single q₀]
    · by_cases hp : Nat.Prime q₀
      · rw [if_pos ⟨hp, hq₀Z, hI⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1), if_neg hp]
    · intro q _ hq
      refine if_neg fun h => hq ?_
      have : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by rw [h.2.1, hq₀Z]
      exact_mod_cast mul_left_cancel₀ (by exact_mod_cast ha0.ne' : (a : ℤ) ≠ 0) this
    · intro h; exact absurd hq₀rng h
  · rw [if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
    refine Finset.sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨hp, hq, _⟩
    apply hd
    have hpos : 0 < (a : ℤ) * (q : ℤ) := by
      have : (2 : ℤ) ≤ q := by exact_mod_cast hp.two_le
      have : (1 : ℤ) ≤ a := by exact_mod_cast ha
      nlinarith
    refine ⟨by rw [← hq]; exact hpos, q, ?_⟩
    have : ((n : ℤ) - N).toNat = ((a * q : ℕ) : ℤ).toNat := by rw [← hq]; push_cast; rfl
    rw [this, Int.toNat_natCast]

end F

/-! ## The coefficients -/

/-- `c(q) = W(q) 1_(q prime)`. -/
noncomputable def cP (W : ℝ → ℝ) (q : ℕ) : ℂ := if Nat.Prime q then ((W q : ℝ) : ℂ) else 0

/-- `β_r = L^(C-1) c_V(r) R_z(r)` on `(M₂, 2M₂]`, `r ≤ x`, prime to `N`. -/
noncomputable def betaR (x : ℝ) (N : ℤ) (z Vc L C : ℝ) (M₂ n : ℕ) : ℂ :=
  if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧
      n ≤ Nat.floor x
  then ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) else 0

lemma cV_nonneg (Vc : ℝ) (n : ℕ) : 0 ≤ cV Vc n :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma cV_le_log (Vc : ℝ) (n : ℕ) : cV Vc n ≤ Real.log (n : ℝ) := by
  unfold cV
  rw [← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma rough_coprime {N : ℤ} {z : ℝ} (hN : N ≠ 0) (hz : (N.natAbs : ℝ) < z) {n : ℕ}
    (hn : n = 1 ∨ z < (n.minFac : ℝ)) : Nat.Coprime n N.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpN
  rcases hn with h | h
  · rw [h] at hpn; exact hp.one_lt.ne' (Nat.dvd_one.mp hpn)
  · have h1 : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
    have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
    have : (n.minFac : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h1.trans h2
    linarith

/-- `F` as the inner sum of blockII. -/
lemma F71_cplx {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v u' v' : ℕ → ℝ}
    (hWJ : WJ71 x k lam W u v) (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam)
    (hu' : ∀ a ∈ Aset71 k lam, u' a = u a) (hv' : ∀ a ∈ Aset71 k lam, v' a = v a) (n : ℕ) :
    ((F71 x N k lam W u v n : ℝ) : ℂ) = (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
      ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
          a' ∣ ((n : ℤ) - N).toNat ∧ u' a' ≤ (n : ℝ) ∧ (n : ℝ) ≤ v' a'),
        cP W (((n : ℤ) - N).toNat / a') := by
  classical
  unfold F71
  rw [hV, hAset, Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [← Complex.ofReal_sum, sum_q_eq a n ha1 (fun _ h => le_trans h (hWJ.2.2 a ha).2.2),
    hu' a ha, hv' a ha]
  unfold cP
  split_ifs <;> simp

/-! ## Dyadic decomposition and counting -/

lemma dyadic_sum (M0 : ℕ) (f : ℕ → ℝ) (I : ℕ) :
    ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ I), f d =
      ∑ i ∈ Finset.range I, ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)), f d := by
  induction I with
  | zero => simp only [pow_zero, mul_one, Finset.Ioc_self,
      Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : M0 ≤ M0 * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : M0 * 2 ^ n ≤ M0 * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show 2 * (M0 * 2 ^ n) = M0 * 2 ^ (n + 1) by ring]
    rw [Finset.sum_Ioc_consecutive _ h1 h2]

lemma geom_le (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (I : ℕ) :
    ∑ j ∈ Finset.range I, (if c * 2 ^ j ≤ A then c * 2 ^ j else 0) ≤ 2 * A := by
  classical
  rw [← Finset.sum_filter]
  set S := (Finset.range I).filter (fun j => c * 2 ^ j ≤ A)
  by_cases hne : S.Nonempty
  · set m := S.max' hne
    have hm : c * 2 ^ m ≤ A := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hsub : S ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
    calc ∑ j ∈ S, c * 2 ^ j ≤ ∑ j ∈ Finset.range (m + 1), c * 2 ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = c * (2 ^ (m + 1) - 1) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
      _ ≤ 2 * A := by rw [pow_succ]; nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith

lemma count_le (A : ℝ) (hA : 1 ≤ A) (I : ℕ) :
    (((Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A)).card : ℝ) ≤ 2 * Real.log A + 1 := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set K := ⌊Real.log A / Real.log 2⌋₊
  have hsub : (Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A) ⊆ Finset.range (K + 1) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have h1 : (i : ℝ) * Real.log 2 ≤ Real.log A := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h
    have h2 : (i : ℝ) ≤ Real.log A / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]; exact h1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h2))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hK : (K : ℝ) ≤ Real.log A / Real.log 2 := Nat.floor_le (by positivity)
  have hK2 : Real.log A / Real.log 2 ≤ 2 * Real.log A := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have : (((Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A)).card : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast hc
  linarith

lemma double_le (c A : ℝ) (hc : 1 ≤ c) (hA : 1 ≤ A) (I : ℕ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range I,
      (if (c * 2 ^ i) * (c * 2 ^ j) ≤ A then (c * 2 ^ i) * (c * 2 ^ j) else 0) ≤
      2 * A * (2 * Real.log A + 1) := by
  classical
  have hinner : ∀ i, ∑ j ∈ Finset.range I,
      (if (c * 2 ^ i) * (c * 2 ^ j) ≤ A then (c * 2 ^ i) * (c * 2 ^ j) else 0) ≤
      if (2 : ℝ) ^ i ≤ A then 2 * A else 0 := by
    intro i
    split_ifs with hi
    · have := geom_le (c * 2 ^ i * c) A (by positivity) (by linarith) I
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show c * 2 ^ i * (c * 2 ^ j) = c * 2 ^ i * c * 2 ^ j by ring]
    · refine le_of_eq (Finset.sum_eq_zero fun j _ => if_neg ?_)
      intro h
      apply hi
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) < 2 ^ i := by positivity
      have h3 : 1 ≤ c * 2 ^ j := by nlinarith
      have h4 : (2 : ℝ) ^ i ≤ c * 2 ^ i := by nlinarith
      have h5 : c * 2 ^ i ≤ (c * 2 ^ i) * (c * 2 ^ j) :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
  calc _ ≤ ∑ i ∈ Finset.range I, (if (2 : ℝ) ^ i ≤ A then 2 * A else 0) := Finset.sum_le_sum fun i _ => hinner i
    _ = (((Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A)).card : ℝ) * (2 * A) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log A + 1) * (2 * A) :=
        mul_le_mul_of_nonneg_right (count_le A hA I) (by linarith)
    _ = 2 * A * (2 * Real.log A + 1) := by ring


/-! ## One pair of ranges -/

lemma block_eq {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v u' v' : ℕ → ℝ}
    (hN : N ≠ 0) (hx0 : 0 ≤ x) (hWJ : WJ71 x k lam W u v)
    (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam)
    (hu' : ∀ a ∈ Aset71 k lam, u' a = u a) (hv' : ∀ a ∈ Aset71 k lam, v' a = v a)
    {z Vc L C : ℝ} (hz : (N.natAbs : ℝ) < z) (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ)
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        betaR x N z Vc L C M₂ n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u' a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v' a'),
            cP W ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * F71 x N k lam W u v (d * r) : ℝ) : ℂ) := by
  classical
  have key : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
      (if Nat.Coprime n N.natAbs then betaR x N z Vc L C M₂ n *
        (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u' a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v' a'),
            cP W ((((m * n : ℕ) : ℤ) - N).toNat / a') else 0) =
      ((L ^ (C - 1) * (cV Vc n * Rz z n * F71 x N k lam W u v (m * n)) : ℝ) : ℂ) := by
    intro m hm n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
    · have hcop := rough_coprime hN hz hr.1
      rw [if_pos hcop]
      have hb : betaR x N z Vc L C M₂ n = ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) := by
        unfold betaR; rw [if_pos ⟨hn1, hn2, hcop, hr.1, hr.2⟩]
      have hRz : Rz z n = 1 := by unfold Rz; rw [if_pos hr.1]
      rw [hb, hRz, mul_assoc, ← F71_cplx hWJ hAset hV hu' hv' (m * n)]
      push_cast; ring
    · have hb : betaR x N z Vc L C M₂ n = 0 := by
        unfold betaR; rw [if_neg]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hR0 : cV Vc n * Rz z n * F71 x N k lam W u v (m * n) = 0 := by
        by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
        · have hgt : Nat.floor x < n := by
            by_contra h; exact hr ⟨hro, by omega⟩
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
          have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            nlinarith
          rw [F71_zero_of_lt hWJ (lt_of_lt_of_le hxn hmn), mul_zero]
        · have : Rz z n = 0 := by unfold Rz; rw [if_neg hro]
          rw [this, mul_zero, zero_mul]
      rw [hR0, mul_zero, Complex.ofReal_zero, hb]
      split_ifs <;> simp
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * F71 x N k lam W u v (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV Vc n * Rz z n * F71 x N k lam W u v (m * n)) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hν : (if m = 1 ∨ z < (m.minFac : ℝ)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
    unfold nuz Rz
    split_ifs <;> simp
  rw [hν, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun n hn => key m hm n hn


lemma box_bounds {M₁ M₂ d r : ℕ} (hd : d ∈ Finset.Ioc M₁ (2 * M₁))
    (hr : r ∈ Finset.Ioc M₂ (2 * M₂)) :
    (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧ ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
  obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  have a1 : (M₁ : ℝ) < d := by exact_mod_cast hd1
  have a2 : (d : ℝ) ≤ 2 * M₁ := by exact_mod_cast hd2
  have b1 : (M₂ : ℝ) < r := by exact_mod_cast hr1
  have b2 : (r : ℝ) ≤ 2 * M₂ := by exact_mod_cast hr2
  have p1 : (0 : ℝ) ≤ M₁ := by positivity
  have p2 : (0 : ℝ) ≤ M₂ := by positivity
  push_cast
  constructor <;> nlinarith

lemma M_ge (M0 i : ℕ) : (M0 : ℝ) ≤ (M0 : ℝ) * 2 ^ i := by
  have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ M0 := by positivity
  nlinarith

lemma prod_gt {x : ℝ} (hx : 0 ≤ x) {X d r : ℕ} (hX : X = Nat.floor x) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (h : X < d ∨ X < r) : x < ((d * r : ℕ) : ℝ) := by
  push_cast
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases h with h | h
  · have := (Nat.floor_lt hx).mp (hX ▸ h); nlinarith
  · have := (Nat.floor_lt hx).mp (hX ▸ h); nlinarith

/-! ## The Type II part -/

/-- The set `A` of blockII with its (constructive) decidability instance. -/
noncomputable def AsetI (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun a : ℕ => Squarefree a ∧
    a.primeFactors.card = k ∧ ∀ i : Fin k,
      ((a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k lam i)).card = 1))

lemma AsetI_eq (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) :
    AsetI x N k lam = KcShiftTII.Aset x N k lam := by
  ext a
  simp only [AsetI, KcShiftTII.Aset, Finset.mem_filter, KcShiftTII.InA]

/-- The hypothesis on `ς(c)` for `c = W 1_primes` (KcShiftP71.sigma_primes). -/
def SigmaPrimesHyp : Prop :=
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ W : ℝ → ℝ, (∀ y, 0 ≤ W y ∧ W y ≤ 1) →
    ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
        (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q

set_option maxHeartbeats 4000000 in
theorem typeIIPart_core (hB : BlockIISigmaStmt) (hsig : SigmaPrimesHyp) : TypeIIPartStmt := by
  classical
  intro θ₂ ζ ι ϱ C E ζ' k hH hζ' hζ'1 hF' N hN _
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hC, hE, hF, hk, hιk⟩ := hH
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hP : ParamHyp θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hC, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith⟩
  have hB0 := B0par_ge_two hP
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hB θ₂ ζ' ι ϱ hθ hθ2 hθζ' hζ'1 h12 hι hϱ1 hϱ2 (1 / 11) C E
    (by norm_num) (by norm_num) hC hE ζ' (Or.inr rfl) (by linarith) k hk
    (by linarith) N hN
  have hBlk : ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ,
      Family x k lam (B0par (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → β n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (AsetI x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx lam hFl M₁ M₂ h1 h2 h3 h4 u v huv β hβ hβs c hc ς hς hcς
    exact hmain x hx lam hFl.1 hFl.2.1 hFl.2.2 M₁ M₂ h1 h2 h3 h4 M₁ (2 * M₁) le_rfl le_rfl
      u v huv β hβ hβs c hc ς hς hcς
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large (ζ := ζ') N hθ (by linarith) hθζ' hk
  obtain ⟨x₂, _, hsig'⟩ := hsig
  refine ⟨18 * C₀, by positivity,
    max (max x₀ x₁) (max x₂ (Real.exp (((N.natAbs : ℝ) + 1) ^ 2))),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : Real.exp (((N.natAbs : ℝ) + 1) ^ 2) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  intro lam hFam W u v hWJ
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hLN2 : ((N.natAbs : ℝ) + 1) ^ 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hFl : Family x k lam (B0par (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (B0_le hζζ'.le) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0par (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  -- the roughness cut
  set z := Real.exp (L ^ ζ') with hzdef
  have hzN : (N.natAbs : ℝ) < z := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L ^ ζ' := Real.rpow_le_rpow_of_exponent_le hL1.le h12.le
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hLN2
    have h3 := Real.add_one_le_exp (L ^ ζ')
    linarith
  -- the ranges
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := F71 x N k lam W u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => F71_zero_of_lt hWJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => F71_zero_of_small hWJ h
  -- T₃ as a sum over the dyadic boxes
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  -- the bound for one pair
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    -- apply blockII
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hc : ∀ w, ‖cP W w‖ ≤ 1 := by
      intro w; unfold cP; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
      · simp
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂ W hWJ.1
    have hb := hBlk x hxx₀ lam hFl M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge) hsmall hbig
      u' v' huv (betaR x N z Vc L C M₂) hβ hβs (cP W) hc _ hς hcς
    rw [AsetI_eq, block_eq hN hxpos.le hWJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    set Bk := ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
      nuz z d * cV Vc r * Rz z r * F (d * r) with hBk
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
  -- summing over the pairs
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, ← e, hSdef]
        unfold Sbound Scl71
        ring


/- Uniform TypeII part from the uniform weighted Cor62 statement. -/
set_option maxHeartbeats 4000000 in
theorem typeIIPart_uniformN (hC : KcCor82Uniform.Cor62SigmaUniform) (hsig : SigmaPrimesHyp) :
    KcCor82Uniform.TypeIIPartUniform := by
  classical
  intro θ₂ ζ ι ϱ C E ζ' k hHyp hζ' hζ'1 hF' H hH
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hCparam, hE, hF, hk, hιk⟩ := hHyp
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hP : ParamHyp θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hCparam, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith⟩
  have hB0 := B0par_ge_two hP
  obtain ⟨Bb, hBb2, hBbbase, hblock⟩ := hC θ₂ ζ' ι ϱ (1 / 11) C E ζ' k hP H hH
  let B₂ := max (B071 θ₂ ζ ι ϱ C E k) (max Bb (H + 1))
  have hbase : B071 θ₂ ζ ι ϱ C E k ≤ B₂ := le_max_left _ _
  refine ⟨B₂, hBb2.trans ((le_max_left _ _).trans (le_max_right _ _)), hbase, ?_⟩
  intro B hBB
  have hBb : Bb ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hBB
  have hBH : H < B := by
    have := ((le_max_right Bb (H + 1)).trans (le_max_right (B071 θ₂ ζ ι ϱ C E k) (max Bb (H + 1)))).trans hBB
    linarith
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hblock B hBb
  have hBlk : ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H → ∀ lam : ℕ → ℝ,
      Family x k lam B θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → β n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (AsetI x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx N hN hNlog lam hFl M₁ M₂ h1 h2 h3 h4 u v huv β hβ hβs c hc ς hς hcς
    simpa only [AsetI_eq] using hmain x hx N hN hNlog lam hFl M₁ M₂
      ⟨h1, h2, h3, h4, le_rfl, le_rfl, le_rfl, le_rfl⟩ M₁ (2 * M₁) le_rfl le_rfl
      u v huv β hβ hβs c hc ς hς hcς
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large (ζ := ζ') (0 : ℤ) hθ (by linarith) hθζ' hk
  obtain ⟨x₂, _, hsig'⟩ := hsig
  obtain ⟨xr, hxr, hrange⟩ := KcCor82Uniform.uniform_shift_ranges H (ζ' / 2) B hH (by linarith) hBH
  refine ⟨18 * C₀, by positivity,
    max (max x₀ x₁) (max x₂ xr),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx N hN _hNe hNlog => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : xr ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  intro lam hFam W u v hWJ
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hFl : Family x k lam (B0par (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right ((B0_le hζζ'.le).trans (hbase.trans hBB)) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0par (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  -- the roughness cut
  set z := Real.exp (L ^ ζ') with hzdef
  have hshift := hrange x hxx₃ N hNlog (lam 1) hFam.1
  have hzN : (N.natAbs : ℝ) < z :=
    hshift.2.1.trans_lt (Real.exp_lt_exp.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hL1 (by linarith : ζ' / 2 < ζ')))
  -- the ranges
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := F71 x N k lam W u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => F71_zero_of_lt hWJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => F71_zero_of_small hWJ h
  -- T₃ as a sum over the dyadic boxes
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  -- the bound for one pair
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    -- apply blockII
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hc : ∀ w, ‖cP W w‖ ≤ 1 := by
      intro w; unfold cP; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
      · simp
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂ W hWJ.1
    have hb := hBlk x hxx₀ N hN hNlog lam hFam M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge) hsmall hbig
      u' v' huv (betaR x N z Vc L C M₂) hβ hβs (cP W) hc _ hς hcς
    rw [AsetI_eq, block_eq hN hxpos.le hWJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    set Bk := ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
      nuz z d * cV Vc r * Rz z r * F (d * r) with hBk
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
  -- summing over the pairs
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, ← e, hSdef]
        unfold Sbound Scl71
        ring

end T2

/-- The Type II part of Proposition 7.1 from blockII with the factor `ς(c)`. -/
theorem typeIIPart_of_blockII (hB : KcShiftTII.BlockIISigmaStmt) : TypeIIPartStmt :=
  T2.typeIIPart_core hB sigma_primes

end KcShiftP71

end
end SourcePart001


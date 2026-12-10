import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass

/-!
# Canonical disjoint chain bijection and cofactor `L²` density

For every good 13-cell profile `v ∈ Vec n` with canonical threshold `r = canonIdx v`,
decomposes each separated product `e ∈ E_good_sep x g n` of profile `v` uniquely as
`e = a * b` where:
- `J ∈ ValidChain (Real.log x) r` is the strictly increasing `kThr r`-tuple of the
  `kThr r` smallest block indices of `e`,
- `a ∈ Aset71 (kThr r) (lamJ x J)` is the product of the `kThr r` primes in blocks `J`,
- `b ∈ Bset x g n v r J` is the product of the remaining `n - kThr r` primes of `e`.

Also proves `Fam71` for `lamJ x J`, `Vmass71 ≤ C_v^(kThr r)`, `ValidChain.card ≤ (2 L₂)^(kThr r)`,
uniqueness of `(b, q)` from `w = b * q` (`q > zHi x g`), and the uniform `L²` density bound
`ς = C_s * L₂^n * L^(-1/2)` for the cofactor indicator `cCofactor`.
-/

noncomputable section

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellBijection

open KcShiftP71 Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
  Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass

/-! ### 1. Valid block chains and induced `Fam71` sequences -/

open Classical in
def ValidChain (L : ℝ) (r : Fin 12) : Finset (Fin (kThr r) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (kThr r) => Finset.Icc 0 (cutM L r))).filter (fun J =>
    ∀ t : Fin (kThr r), ∀ h : t.val + 1 < kThr r, J t + 3 ≤ J ⟨t.val + 1, h⟩)

lemma ValidChain_le_cutM {L : ℝ} {r : Fin 12} {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain L r) (t : Fin (kThr r)) : J t ≤ cutM L r :=
  (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1 t)).2

lemma ValidChain_step {L : ℝ} {r : Fin 12} {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain L r) (t : Fin (kThr r)) (h : t.val + 1 < kThr r) :
    J t + 3 ≤ J ⟨t.val + 1, h⟩ :=
  (Finset.mem_filter.mp hJ).2 t h

lemma ValidChain_strictMono {L : ℝ} {r : Fin 12} {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain L r) : StrictMono J := by
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ (a' : Fin (kThr r)), (ha' : a'.val + d < kThr r) →
      J a' + 3 * d ≤ J ⟨a'.val + d, ha'⟩ := by
    intro d
    induction d with
    | zero => intro a' _; simp
    | succ m ih =>
      intro a' ha'
      have h1 := ih a' (by omega)
      have h2 := ValidChain_step hJ ⟨a'.val + m, by omega⟩ (by simpa [Nat.add_assoc] using ha')
      have heq : (⟨(⟨a'.val + m, by omega⟩ : Fin (kThr r)).val + 1,
          by simpa [Nat.add_assoc] using ha'⟩ : Fin (kThr r)) = ⟨a'.val + (m + 1), ha'⟩ :=
        Fin.ext (by simp; omega)
      rw [heq] at h2
      omega
  have hd := hrec (b.val - a.val) a (by omega)
  have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (kThr r)) = b := Fin.ext (by simp; omega)
  rw [hb_eq] at hd
  have hpos : 1 ≤ b.val - a.val := by omega
  omega

lemma ValidChain_gap {L : ℝ} {r : Fin 12} {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain L r) {a b : Fin (kThr r)} (hab : a ≠ b) :
    3 ≤ Nat.dist (J a) (J b) := by
  have hrec : ∀ d : ℕ, ∀ (a' : Fin (kThr r)), (ha' : a'.val + d < kThr r) →
      J a' + 3 * d ≤ J ⟨a'.val + d, ha'⟩ := by
    intro d
    induction d with
    | zero => intro a' _; simp
    | succ m ih =>
      intro a' ha'
      have h1 := ih a' (by omega)
      have h2 := ValidChain_step hJ ⟨a'.val + m, by omega⟩ (by simpa [Nat.add_assoc] using ha')
      have heq : (⟨(⟨a'.val + m, by omega⟩ : Fin (kThr r)).val + 1,
          by simpa [Nat.add_assoc] using ha'⟩ : Fin (kThr r)) = ⟨a'.val + (m + 1), ha'⟩ :=
        Fin.ext (by simp; omega)
      rw [heq] at h2
      omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hd := hrec (b.val - a.val) a (by omega)
    have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (kThr r)) = b := Fin.ext (by simp; omega)
    rw [hb_eq] at hd
    rw [Nat.dist]; omega
  · have hd := hrec (a.val - b.val) b (by omega)
    have ha_eq : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (kThr r)) = a := Fin.ext (by simp; omega)
    rw [ha_eq] at hd
    rw [Nat.dist]; omega

lemma cutM_le_lastM_of_good {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) :
    cutM (Real.log x) r ≤ lastM (Real.log x) g := by
  by_cases hr : r = ⟨11, by decide⟩
  · rw [hr]; exact le_of_lt hc.hcutLast
  · have hlt : r < ⟨11, by decide⟩ := lt_of_le_of_ne (Fin.le_last r) hr
    exact (hc.hcutStrict hlt).le.trans (le_of_lt hc.hcutLast)

lemma ValidChain_card_le {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) :
    ((ValidChain (Real.log x) r).card : ℝ) ≤ (2 * Real.log (Real.log x)) ^ (kThr r) := by
  set L := Real.log x
  set L₂ := Real.log L
  have hLpos := hc.hL_pos
  have hL2 := hc.hL2
  have hL2pos : 0 < L₂ := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hθ_le : thetaR r ≤ 3 / 5 := by
    fin_cases r <;> unfold thetaR thetaQ thetaN <;> norm_num
  have hcut_le : (cutM L r : ℝ) + 1 ≤ 2 * L₂ := by
    unfold cutM
    have hnum : Real.log (L ^ thetaR r / L₂ ^ 2) ≤ thetaR r * L₂ := by
      rw [Real.log_div (Real.rpow_pos_of_pos hLpos _).ne' (by positivity),
        Real.log_rpow hLpos, Real.log_pow]
      have hlogL2 : 0 ≤ Real.log L₂ := Real.log_nonneg (by linarith)
      push_cast; linarith
    have hq_le : Real.log (L ^ thetaR r / L₂ ^ 2) / Real.log 2 ≤ (6 / 5 : ℝ) * L₂ := by
      have h1 : Real.log (L ^ thetaR r / L₂ ^ 2) / Real.log 2 ≤ (thetaR r * L₂) / Real.log 2 :=
        div_le_div_of_nonneg_right hnum (by linarith)
      have h2 : (thetaR r * L₂) / Real.log 2 ≤ (thetaR r * L₂) / (1 / 2) := by
        have hθnn : 0 ≤ thetaR r := by fin_cases r <;> unfold thetaR thetaQ thetaN <;> norm_num
        exact div_le_div_of_nonneg_left (mul_nonneg hθnn hL2pos.le) (by norm_num) hlog2.le
      nlinarith
    have hfl : ((Nat.floor (Real.log (L ^ thetaR r / L₂ ^ 2) / Real.log 2) : ℕ) : ℝ) ≤
        max 0 ((6 / 5 : ℝ) * L₂) := by
      by_cases hneg : 0 ≤ Real.log (L ^ thetaR r / L₂ ^ 2) / Real.log 2
      · exact (Nat.floor_le hneg).trans (hq_le.trans (le_max_right _ _))
      · rw [Nat.floor_eq_zero.mpr (lt_of_lt_of_le (lt_of_not_ge hneg) zero_le_one)]; simp
    have hmax : max 0 ((6 / 5 : ℝ) * L₂) = (6 / 5 : ℝ) * L₂ := max_eq_right (by positivity)
    rw [hmax] at hfl
    linarith
  have hcard : (ValidChain L r).card ≤ (cutM L r + 1) ^ (kThr r) := by
    calc (ValidChain L r).card
        ≤ (Fintype.piFinset (fun _ : Fin (kThr r) => Finset.Icc 0 (cutM L r))).card :=
          Finset.card_filter_le _ _
      _ = (cutM L r + 1) ^ (kThr r) := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Nat.card_Icc]; simp
  calc ((ValidChain L r).card : ℝ) ≤ ((cutM L r + 1 : ℕ) : ℝ) ^ (kThr r) := by exact_mod_cast hcard
    _ = ((cutM L r : ℝ) + 1) ^ (kThr r) := by push_cast; rfl
    _ ≤ (2 * L₂) ^ (kThr r) := pow_le_pow_left₀ (by positivity) hcut_le _

def lamJ (x : ℝ) {k : ℕ} (J : Fin k → ℕ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ k then blkLam (Real.log (Real.log x)) (J ⟨i - 1, by omega⟩) else 0

lemma lamJ_apply {x : ℝ} {k : ℕ} {J : Fin k → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    lamJ x J i = blkLam (Real.log (Real.log x)) (J ⟨i - 1, by omega⟩) := by
  unfold lamJ; rw [dif_pos ⟨hi1, hik⟩]

lemma lamJ_fam71 {x g B₀ : ℝ} (hc : GoodCutoff x g) (r : Fin 12) {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain (Real.log x) r) (hB₀ : B₀ ≤ Real.log (Real.log x)) :
    Fam71 x (kThr r) (lamJ x J) B₀ (thetaR r) := by
  set L := Real.log x
  set L₂ := Real.log L
  have hL2pos : 0 < L₂ := by linarith [hc.hL2]
  have hk1 : 1 ≤ kThr r := by unfold kThr; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [lamJ_apply le_rfl hk1]
    unfold blkLam
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (J ⟨0, by omega⟩) := one_le_pow₀ (by norm_num)
    have h1 : B₀ * L₂ ≤ L₂ ^ 2 := by nlinarith
    nlinarith
  · rw [lamJ_apply hk1 le_rfl]
    have hle : J ⟨kThr r - 1, by omega⟩ ≤ cutM L r := ValidChain_le_cutM hJ _
    exact ((blkLam_strictMono hL2pos).monotone hle).trans (hc.hcutBnd r).2
  · intro i hi1 hik
    rw [lamJ_apply hi1 (by omega), lamJ_apply (by omega) (by omega)]
    have hstep := ValidChain_step hJ ⟨i - 1, by omega⟩ (by simp; omega)
    have heq : (⟨(⟨i - 1, by omega⟩ : Fin (kThr r)).val + 1, by simp; omega⟩ : Fin (kThr r)) =
        ⟨i + 1 - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [heq] at hstep
    unfold blkLam
    have hpow : (8 : ℝ) * (2 : ℝ) ^ (J ⟨i - 1, by omega⟩) ≤ (2 : ℝ) ^ (J ⟨i + 1 - 1, by omega⟩) := by
      calc (8 : ℝ) * (2 : ℝ) ^ (J ⟨i - 1, by omega⟩)
          = (2 : ℝ) ^ (J ⟨i - 1, by omega⟩ + 3) := by rw [pow_add]; norm_num; ring
        _ ≤ (2 : ℝ) ^ (J ⟨i + 1 - 1, by omega⟩) := pow_le_pow_right₀ (by norm_num) hstep
    nlinarith [sq_nonneg L₂, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (J ⟨i - 1, by omega⟩)]

lemma markSet71_lamJ_eq_Blk {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain (Real.log x) r) (t : Fin (kThr r)) :
    markSet71 (kThr r) (lamJ x J) t = Blk x (J t) := by
  set L := Real.log x
  set L₂ := Real.log L
  have hL2pos : 0 < L₂ := by linarith [hc.hL2]
  have hk1 : 1 ≤ kThr r := by unfold kThr; omega
  have ht_eq : lamJ x J (t.val + 1) = blkLam L₂ (J t) := by
    rw [lamJ_apply (by omega) (by omega)]; congr 1
  have hk_eq : lamJ x J (kThr r) = blkLam L₂ (J ⟨kThr r - 1, by omega⟩) :=
    lamJ_apply hk1 le_rfl
  have hJt_le_Jk : J t ≤ J ⟨kThr r - 1, by omega⟩ :=
    (ValidChain_strictMono hJ).monotone (Fin.mk_le_mk.mpr (by omega))
  have hJt_last : J t ≤ lastM L g := (ValidChain_le_cutM hJ t).trans (cutM_le_lastM_of_good hc r)
  have hlam_le : blkLam L₂ (J t) ≤ blkLam L₂ (J ⟨kThr r - 1, by omega⟩) :=
    (blkLam_strictMono hL2pos).monotone hJt_le_Jk
  ext p
  simp only [markSet71, Blk, Finset.mem_filter, Finset.mem_Icc, ht_eq, hk_eq]
  constructor
  · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
    have hpx : (p : ℝ) ≤ x := hhi.trans (hc.hblk_exp_le_x hJt_last)
    exact ⟨⟨hp1, Nat.le_floor hpx⟩, hpr, hlo, hhi⟩
  · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
    have hpk : (p : ℝ) ≤ Real.exp (2 * blkLam L₂ (J ⟨kThr r - 1, by omega⟩)) :=
      hhi.trans (Real.exp_le_exp.mpr (by linarith))
    exact ⟨⟨hp1, Nat.cast_le.mp (hpk.trans (Nat.le_ceil _))⟩, hpr, hlo, hhi⟩

lemma Vmass71_lamJ_bounds :
    ∃ C_v : ℝ, 0 < C_v ∧ ∀ x g : ℝ, GoodCutoff x g → ∀ r : Fin 12,
      ∀ J ∈ ValidChain (Real.log x) r,
        0 ≤ Vmass71 (kThr r) (lamJ x J) ∧ Vmass71 (kThr r) (lamJ x J) ≤ C_v ^ (kThr r) := by
  obtain ⟨C_b, hCb, hblk⟩ := blk_inv_sum_le
  refine ⟨C_b, by linarith, fun x g hc r J hJ => ?_⟩
  unfold Vmass71
  have hrew : ∀ t : Fin (kThr r),
      ∑ p ∈ markSet71 (kThr r) (lamJ x J) t, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ Blk x (J t), (1 : ℝ) / (p : ℝ) := fun t => by
    rw [markSet71_lamJ_eq_Blk hc r hJ t]
  simp_rw [hrew]
  constructor
  · exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  · calc ∏ t : Fin (kThr r), ∑ p ∈ Blk x (J t), (1 : ℝ) / (p : ℝ)
        ≤ ∏ _t : Fin (kThr r), C_b :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun t _ => hblk x g hc (J t) ((ValidChain_le_cutM hJ t).trans (cutM_le_lastM_of_good hc r)))
      _ = C_b ^ (kThr r) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma Aset71_lamJ_mem_iff {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain (Real.log x) r) (a : ℕ) :
    a ∈ Aset71 (kThr r) (lamJ x J) ↔
      Squarefree a ∧ a.primeFactors.card = kThr r ∧
      ∀ t : Fin (kThr r), (a.primeFactors.filter (fun p => p ∈ Blk x (J t))).card = 1 := by
  unfold Aset71 InA71
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hrew : ∀ t : Fin (kThr r),
      (a.primeFactors.filter (fun p => p ∈ markSet71 (kThr r) (lamJ x J) t)).card =
        (a.primeFactors.filter (fun p => p ∈ Blk x (J t))).card := fun t => by
    rw [markSet71_lamJ_eq_Blk hc r hJ t]
  simp_rw [hrew]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hsq, hcard, hfilt⟩
    refine ⟨⟨?_, ?_⟩, hsq, hcard, hfilt⟩
    · exact Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
    · -- Show `a ≤ exp(2 * ∑_{i=1}^k lamJ x J i)`.
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (kThr r)))
          (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t))) := by
        intro s _ t _ hst
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hne : J s ≠ J t := (ValidChain_strictMono hJ).injective.ne hst
        exact Finset.disjoint_left.mp (Blk_disjoint hc.hL2_pos hne)
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hbiU_sub : Finset.univ.biUnion
          (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t))) ⊆ a.primeFactors := by
        intro p hp
        obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hp').1
      have hbiU_card : (Finset.univ.biUnion
          (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t)))).card = kThr r := by
        rw [Finset.card_biUnion hdisj]
        simp [hfilt]
      have hbiU_eq : Finset.univ.biUnion
          (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t))) = a.primeFactors :=
        Finset.eq_of_subset_of_card_le hbiU_sub (by rw [hbiU_card, hcard])
      have ha_prod : (a : ℝ) = ∏ t : Fin (kThr r),
          ∏ p ∈ a.primeFactors.filter (fun p => p ∈ Blk x (J t)), (p : ℝ) := by
        have hnat : a = ∏ t : Fin (kThr r),
            ∏ p ∈ a.primeFactors.filter (fun p => p ∈ Blk x (J t)), p := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, ← hbiU_eq]
          exact Finset.prod_biUnion hdisj
        conv_lhs => rw [hnat]
        push_cast; rfl
      have hprod_le : (a : ℝ) ≤ ∏ t : Fin (kThr r), Real.exp (2 * blkLam (Real.log (Real.log x)) (J t)) := by
        rw [ha_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun t _ => ?_
        obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hfilt t)
        rw [hp₀, Finset.prod_singleton]
        have hp₀_mem : p₀ ∈ a.primeFactors.filter (fun p => p ∈ Blk x (J t)) := by
          rw [hp₀]; exact Finset.mem_singleton_self p₀
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).2).2.2.2
      have hsum_eq : ∑ t : Fin (kThr r), 2 * blkLam (Real.log (Real.log x)) (J t) =
          2 * ∑ i ∈ Finset.Icc 1 (kThr r), lamJ x J i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (t : Fin (kThr r)) _ => t.val + 1) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro s _ t _ h; exact Fin.ext (by omega)
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by simp only [Fin.val_mk]; omega⟩
        · intro t _
          rw [lamJ_apply (by omega) (by omega)]; congr 2
      have hle_exp : (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 (kThr r), lamJ x J i) := by
        calc (a : ℝ) ≤ ∏ t : Fin (kThr r), Real.exp (2 * blkLam (Real.log (Real.log x)) (J t)) := hprod_le
          _ = Real.exp (∑ t : Fin (kThr r), 2 * blkLam (Real.log (Real.log x)) (J t)) :=
              (Real.exp_sum _ _).symm
          _ = Real.exp (2 * ∑ i ∈ Finset.Icc 1 (kThr r), lamJ x J i) := by rw [hsum_eq]
      exact Nat.cast_le.mp (hle_exp.trans (Nat.le_ceil _))

lemma Aset71_lamJ_props {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) {J : Fin (kThr r) → ℕ}
    (hJ : J ∈ ValidChain (Real.log x) r) {a : ℕ} (ha : a ∈ Aset71 (kThr r) (lamJ x J)) :
    a.primeFactors ⊆ allCellPrimes x g ∧
    IsSep x g a ∧
    a.primeFactors.image (blkOf x g) = Finset.univ.image J ∧
    ∀ p ∈ a.primeFactors, blkOf x g p ≤ J ⟨kThr r - 1, by unfold kThr; omega⟩ := by
  obtain ⟨hsq, hcard, hfilt⟩ := (Aset71_lamJ_mem_iff hc r hJ a).mp ha
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (kThr r)))
      (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t))) := by
    intro s _ t _ hst
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp (Blk_disjoint hc.hL2_pos ((ValidChain_strictMono hJ).injective.ne hst))
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hbiU_eq : Finset.univ.biUnion
      (fun t : Fin (kThr r) => a.primeFactors.filter (fun p => p ∈ Blk x (J t))) = a.primeFactors := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp; obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hp').1
    · rw [Finset.card_biUnion hdisj]; simp [hfilt, hcard]
  have hp_blk : ∀ p ∈ a.primeFactors, ∃ t : Fin (kThr r), p ∈ Blk x (J t) := by
    intro p hp
    rw [← hbiU_eq] at hp
    obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hp
    exact ⟨t, (Finset.mem_filter.mp hpt).2⟩
  have hsub : a.primeFactors ⊆ allCellPrimes x g := by
    intro p hp
    obtain ⟨t, hpt⟩ := hp_blk p hp
    exact Finset.mem_biUnion.mpr ⟨J t, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (ValidChain_le_cutM hJ t).trans (cutM_le_lastM_of_good hc r)⟩, hpt⟩
  have hp_blkOf : ∀ p ∈ a.primeFactors, ∃ t : Fin (kThr r), blkOf x g p = J t := by
    intro p hp
    obtain ⟨t, hpt⟩ := hp_blk p hp
    refine ⟨t, blkOf_eq_of_mem hc (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (ValidChain_le_cutM hJ t).trans (cutM_le_lastM_of_good hc r)⟩) hpt⟩
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨tp, hpt⟩ := hp_blk p hp
    obtain ⟨tq, hqt⟩ := hp_blk q hq
    have hbp : blkOf x g p = J tp := blkOf_eq_of_mem hc (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (ValidChain_le_cutM hJ tp).trans (cutM_le_lastM_of_good hc r)⟩) hpt
    have hbq : blkOf x g q = J tq := blkOf_eq_of_mem hc (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (ValidChain_le_cutM hJ tq).trans (cutM_le_lastM_of_good hc r)⟩) hqt
    have hne : tp ≠ tq := by
      intro heq; subst heq
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hfilt tp)
      have h1 : p ∈ ({p₀} : Finset ℕ) := hp₀ ▸ Finset.mem_filter.mpr ⟨hp, hpt⟩
      have h2 : q ∈ ({p₀} : Finset ℕ) := hp₀ ▸ Finset.mem_filter.mpr ⟨hq, hqt⟩
      exact hpq ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    rw [hbp, hbq]
    exact ValidChain_gap hJ hne
  · ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, ht⟩ := hp_blkOf p hp
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hfilt t)
      have hmem : p₀ ∈ a.primeFactors.filter (fun p => p ∈ Blk x (J t)) := by
        rw [hp₀]; exact Finset.mem_singleton_self p₀
      obtain ⟨hp₀a, hp₀b⟩ := Finset.mem_filter.mp hmem
      exact ⟨p₀, hp₀a, blkOf_eq_of_mem hc (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (ValidChain_le_cutM hJ t).trans (cutM_le_lastM_of_good hc r)⟩) hp₀b⟩
  · intro p hp
    obtain ⟨t, ht⟩ := hp_blkOf p hp
    rw [ht]
    exact (ValidChain_strictMono hJ).monotone (Fin.mk_le_mk.mpr (by omega))

/-! ### 2. Complementary factor set `Bset` and canonical disjoint chain bijection -/

open Classical in
def profOfChain (L g : ℝ) {k : ℕ} (J : Fin k → ℕ) : Fin 13 → ℕ :=
  fun i => (Finset.univ.filter (fun t : Fin k => J t ∈ cellBlocks L g i)).card

open Classical in
def Bset (x g : ℝ) (n : ℕ) (v : Fin 13 → ℕ) (r : Fin 12) (J : Fin (kThr r) → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor x)).filter (fun b =>
    Squarefree b ∧
    b.primeFactors.card = n - kThr r ∧
    b.primeFactors ⊆ allCellPrimes x g ∧
    IsSep x g b ∧
    (∀ p ∈ b.primeFactors, J ⟨kThr r - 1, by unfold kThr; omega⟩ + 3 ≤ blkOf x g p) ∧
    (∀ i : Fin 13, profOf x g b i + profOfChain (Real.log x) g J i = v i))

private lemma mem_Bset_iff {x g : ℝ} {n : ℕ} {v : Fin 13 → ℕ} {r : Fin 12}
    {J : Fin (kThr r) → ℕ} {b : ℕ} :
    b ∈ Bset x g n v r J ↔
      (1 ≤ b ∧ b ≤ Nat.floor x) ∧
      Squarefree b ∧
      b.primeFactors.card = n - kThr r ∧
      b.primeFactors ⊆ allCellPrimes x g ∧
      IsSep x g b ∧
      (∀ p ∈ b.primeFactors, J ⟨kThr r - 1, by unfold kThr; omega⟩ + 3 ≤ blkOf x g p) ∧
      (∀ i : Fin 13, profOf x g b i + profOfChain (Real.log x) g J i = v i) := by
  classical
  unfold Bset
  simp only [Finset.mem_filter, Finset.mem_Icc]

lemma profOf_Aset71_eq_profOfChain {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12)
    {J : Fin (kThr r) → ℕ} (hJ : J ∈ ValidChain (Real.log x) r)
    {a : ℕ} (ha : a ∈ Aset71 (kThr r) (lamJ x J)) (i : Fin 13) :
    profOf x g a i = profOfChain (Real.log x) g J i := by
  obtain ⟨hsub, hsep, himg, _⟩ := Aset71_lamJ_props hc r hJ ha
  unfold profOf profOfChain
  have h1 : (a.primeFactors.filter (fun p => p ∈ CellPrimes x g i)).card =
      ((a.primeFactors.filter (fun p => p ∈ CellPrimes x g i)).image (blkOf x g)).card := by
    symm
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    by_contra hne
    have hdist := hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
    rw [heq, Nat.dist_self] at hdist; omega
  have h2 : (a.primeFactors.filter (fun p => p ∈ CellPrimes x g i)).image (blkOf x g) =
      (Finset.univ.filter (fun t : Fin (kThr r) => J t ∈ cellBlocks (Real.log x) g i)).image J := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hpa, hpc⟩, rfl⟩
      have hm_img : blkOf x g p ∈ Finset.univ.image J := by
        rw [← himg]; exact Finset.mem_image_of_mem _ hpa
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm_img
      refine ⟨t, ?_, ht⟩
      rw [ht]
      exact (blkOf_mem_cellBlocks_iff hc (hsub hpa) i).mp hpc
    · rintro ⟨t, htc, rfl⟩
      have hm_img : J t ∈ a.primeFactors.image (blkOf x g) := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      obtain ⟨p, hpa, hpb⟩ := Finset.mem_image.mp hm_img
      refine ⟨p, ⟨hpa, ?_⟩, hpb⟩
      rw [blkOf_mem_cellBlocks_iff hc (hsub hpa) i, hpb]
      exact htc
  rw [h1, h2, Finset.card_image_of_injective _ (ValidChain_strictMono hJ).injective]

lemma cellBlocks_prefix_biUnion {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) :
    (Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val)).biUnion (cellBlocks (Real.log x) g) =
      Finset.Icc 0 (cutM (Real.log x) r) := by
  set L := Real.log x
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
    Nat.zero_le, true_and]
  constructor
  · rintro ⟨i, hir, hm⟩
    have hi12 : i.val < 12 := by omega
    unfold cellBlocks at hm
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hm
      have h0r : (⟨0, by decide⟩ : Fin 12) ≤ r := Fin.zero_le r
      exact (Finset.mem_Icc.mp hm).2.trans (hc.hcutStrict.monotone h0r)
    · simp only [hi0, hi12, ↓reduceIte, ↓reduceDIte] at hm
      have hir' : (⟨i.val, hi12⟩ : Fin 12) ≤ r := Fin.mk_le_mk.mpr hir
      exact (Finset.mem_Ioc.mp hm).2.trans (hc.hcutStrict.monotone hir')
  · intro hm
    have hm_all : m ∈ Finset.Icc 0 (lastM L g) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm.trans (cutM_le_lastM_of_good hc r)⟩
    rw [← cellBlocks_biUnion_univ hc] at hm_all
    obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp hm_all
    refine ⟨i, ?_, hmi⟩
    by_contra hgt
    have hgt_nat : r.val < i.val := not_le.mp hgt
    unfold cellBlocks at hmi
    by_cases hi0 : i.val = 0
    · omega
    · by_cases hi12 : i.val < 12
      · simp only [hi0, hi12, ↓reduceIte, ↓reduceDIte] at hmi
        have hgt' : r ≤ ⟨i.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have h1 : cutM (Real.log x) ⟨i.val - 1, by omega⟩ < m := (Finset.mem_Ioc.mp hmi).1
        have h2 := hc.hcutStrict.monotone hgt'
        dsimp only [L] at hm; omega
      · simp only [hi0, hi12, ↓reduceIte, ↓reduceDIte] at hmi
        have hgt' : r ≤ ⟨11, by decide⟩ := Fin.le_last r
        have h1 : cutM (Real.log x) ⟨11, by decide⟩ < m := (Finset.mem_Ioc.mp hmi).1
        have h2 := hc.hcutStrict.monotone hgt'
        dsimp only [L] at hm; omega

private lemma mem_prefix_blkOf_iff {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12)
    {p : ℕ} (hp : p ∈ allCellPrimes x g) :
    blkOf x g p ≤ cutM (Real.log x) r ↔
      ∃ i : Fin 13, i.val ≤ r.val ∧ p ∈ CellPrimes x g i := by
  constructor
  · intro hle
    have hm : blkOf x g p ∈ Finset.Icc 0 (cutM (Real.log x) r) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩
    rw [← cellBlocks_prefix_biUnion hc r] at hm
    obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp hm
    exact ⟨i, (Finset.mem_filter.mp hi).2, (blkOf_mem_cellBlocks_iff hc hp i).mpr hmi⟩
  · rintro ⟨i, hir, hpi⟩
    have hmi := (blkOf_mem_cellBlocks_iff hc hp i).mp hpi
    have hm : blkOf x g p ∈ Finset.Icc 0 (cutM (Real.log x) r) := by
      rw [← cellBlocks_prefix_biUnion hc r]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, hmi⟩
    exact (Finset.mem_Icc.mp hm).2

lemma mul_mem_E_good_sep_of_chain {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ} {v : Fin 13 → ℕ}
    (hv : v ∈ Vec n) (hgv : isGoodVec v) (hzn : (zHi x g) ^ n ≤ x)
    {J : Fin (kThr (canonIdx v hgv)) → ℕ} (hJ : J ∈ ValidChain (Real.log x) (canonIdx v hgv))
    {a b : ℕ} (ha : a ∈ Aset71 (kThr (canonIdx v hgv)) (lamJ x J))
    (hb : b ∈ Bset x g n v (canonIdx v hgv) J) :
    a * b ∈ (E_good_sep x g n).filter (fun e => profOf x g e = v) ∧
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
    Disjoint a.primeFactors b.primeFactors := by
  classical
  have hk_le_n : kThr (canonIdx v hgv) ≤ n := by
    have hspec := canonIdx_spec v hgv
    have hsum : ∑ i : Fin 13, v i = n := (Finset.mem_filter.mp hv).2
    have hle : prefSum v (canonIdx v hgv) ≤ ∑ i : Fin 13, v i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  obtain ⟨hsqa, hcarda, _⟩ := (Aset71_lamJ_mem_iff hc (canonIdx v hgv) hJ a).mp ha
  obtain ⟨hsuba, hsepa, _, hblka⟩ := Aset71_lamJ_props hc (canonIdx v hgv) hJ ha
  obtain ⟨_, hsqb, hcardb, hsubb, hsepb, hblkb, hprofb⟩ := mem_Bset_iff.mp hb
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have h1 := hblka p hpa
    have h2 := hblkb p hpb
    omega
  have hcop : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∈ a.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left a b), hsqa.ne_zero⟩
    have hpb : p ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right a b), hsqb.ne_zero⟩
    exact Finset.disjoint_left.mp hdisj hpa hpb
  have hsq : Squarefree (a * b) := (Nat.squarefree_mul hcop).mpr ⟨hsqa, hsqb⟩
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul hsqa.ne_zero hsqb.ne_zero
  have hcard : (a * b).primeFactors.card = n := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, hcarda, hcardb]; omega
  have hsub : (a * b).primeFactors ⊆ allCellPrimes x g := by
    rw [hpf]; exact Finset.union_subset hsuba hsubb
  have hab_le_x : ((a * b : ℕ) : ℝ) ≤ x := by
    have hnat := Nat.prod_primeFactors_of_squarefree hsq
    calc ((a * b : ℕ) : ℝ) = ∏ p ∈ (a * b).primeFactors, (p : ℝ) := by
          conv_lhs => rw [← hnat]
          push_cast; rfl
      _ ≤ ∏ _p ∈ (a * b).primeFactors, zHi x g :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2)
      _ = (zHi x g) ^ (a * b).primeFactors.card := by rw [Finset.prod_const]
      _ = (zHi x g) ^ n := by rw [hcard]
      _ ≤ x := hzn
  have hsep : IsSep x g (a * b) := by
    intro p hp q hq hpq
    rw [hpf, Finset.mem_union] at hp hq
    rcases hp with hpa | hpb <;> rcases hq with hqa | hqb
    · exact hsepa p hpa q hqa hpq
    · have h1 := hblka p hpa; have h2 := hblkb q hqb; rw [Nat.dist]; omega
    · have h1 := hblkb p hpb; have h2 := hblka q hqa; rw [Nat.dist]; omega
    · exact hsepb p hpb q hqb hpq
  have hprof : profOf x g (a * b) = v := by
    funext i
    unfold profOf
    rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have ha_i := profOf_Aset71_eq_profOfChain hc (canonIdx v hgv) hJ ha i
    have hb_i := hprofb i
    unfold profOf at ha_i hb_i
    omega
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
    Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hsq.ne_zero, Nat.le_floor hab_le_x⟩,
    hsq, hcard, hsub⟩, hprof ▸ hgv, hsep⟩, hprof⟩, hpf, hdisj⟩

/-- Exact canonical disjoint bijection on each good profile `v ∈ Vec n`. -/
theorem sum_E_good_sep_prof_eq_chains {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ} {v : Fin 13 → ℕ}
    (hv : v ∈ Vec n) (hgv : isGoodVec v) (hzn : (zHi x g) ^ n ≤ x) (f : ℕ → ℝ) :
    ∑ e ∈ (E_good_sep x g n).filter (fun e => profOf x g e = v), f e =
      ∑ J ∈ ValidChain (Real.log x) (canonIdx v hgv),
        ∑ a ∈ Aset71 (kThr (canonIdx v hgv)) (lamJ x J),
          ∑ b ∈ Bset x g n v (canonIdx v hgv) J, f (a * b) := by
  classical
  set L := Real.log x
  set r := canonIdx v hgv
  set k := kThr r
  set E_v := (E_good_sep x g n).filter (fun e => profOf x g e = v)
  -- Express RHS as a sum over the sigma finset `Σ J ∈ ValidChain, Σ a ∈ Aset71, Bset`.
  set Sig := (ValidChain L r).sigma fun J => Aset71 k (lamJ x J) ×ˢ Bset x g n v r J
  have hrhs_sig : ∑ J ∈ ValidChain L r, ∑ a ∈ Aset71 k (lamJ x J),
      ∑ b ∈ Bset x g n v r J, f (a * b) = ∑ u ∈ Sig, f (u.2.1 * u.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_product]
  rw [hrhs_sig]
  symm
  refine Finset.sum_bij (fun u _ => u.2.1 * u.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    obtain ⟨hJ, hab⟩ := Finset.mem_sigma.mp hu
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact (mul_mem_E_good_sep_of_chain hc hv hgv hzn hJ ha hb).1
  · -- Injectivity: from `a₁ * b₁ = a₂ * b₂ = e`, recover `J`, then `a`, then `b`.
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨hJ₁, hab₁⟩ := Finset.mem_sigma.mp hu₁
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hab₁
    obtain ⟨hJ₂, hab₂⟩ := Finset.mem_sigma.mp hu₂
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hab₂
    obtain ⟨_, hpf₁, _⟩ := mul_mem_E_good_sep_of_chain hc hv hgv hzn hJ₁ ha₁ hb₁
    obtain ⟨_, hpf₂, _⟩ := mul_mem_E_good_sep_of_chain hc hv hgv hzn hJ₂ ha₂ hb₂
    obtain ⟨hsqa₁, _, _⟩ := (Aset71_lamJ_mem_iff hc r hJ₁ u₁.2.1).mp ha₁
    obtain ⟨hsqa₂, _, _⟩ := (Aset71_lamJ_mem_iff hc r hJ₂ u₂.2.1).mp ha₂
    obtain ⟨_, _, himg₁, hblka₁⟩ := Aset71_lamJ_props hc r hJ₁ ha₁
    obtain ⟨_, _, himg₂, hblka₂⟩ := Aset71_lamJ_props hc r hJ₂ ha₂
    obtain ⟨_, hsqb₁, _, _, _, hblkb₁, _⟩ := mem_Bset_iff.mp hb₁
    obtain ⟨_, hsqb₂, _, _, _, hblkb₂, _⟩ := mem_Bset_iff.mp hb₂
    set e := u₁.2.1 * u₁.2.2
    have hpf_eq : u₁.2.1.primeFactors ∪ u₁.2.2.primeFactors =
        u₂.2.1.primeFactors ∪ u₂.2.2.primeFactors := by
      rw [← hpf₁, ← hpf₂, heq]
    -- Show `u₁.1` and `u₂.1` are both the `k` smallest elements of `e.primeFactors.image (blkOf x g)`.
    have hJ_eq : u₁.1 = u₂.1 := by
      have hset_eq : Finset.univ.image u₁.1 = Finset.univ.image u₂.1 := by
        -- Every element of `img u₁.1` is ≤ all elements of `b₁.image blkOf`, and similarly for `u₂.1`.
        have hlt_all : ∀ s : Fin k, ∀ m ∈ (u₁.2.2.primeFactors).image (blkOf x g), u₁.1 s < m := by
          intro s m hm
          obtain ⟨p, hpb, rfl⟩ := Finset.mem_image.mp hm
          have h1 : u₁.1 s ≤ u₁.1 ⟨kThr r - 1, by unfold kThr; omega⟩ :=
            (ValidChain_strictMono hJ₁).monotone (Fin.mk_le_mk.mpr (by dsimp [k] at s; omega))
          have h2 := hblkb₁ p hpb
          omega
        have hlt_all₂ : ∀ s : Fin k, ∀ m ∈ (u₂.2.2.primeFactors).image (blkOf x g), u₂.1 s < m := by
          intro s m hm
          obtain ⟨p, hpb, rfl⟩ := Finset.mem_image.mp hm
          have h1 : u₂.1 s ≤ u₂.1 ⟨kThr r - 1, by unfold kThr; omega⟩ :=
            (ValidChain_strictMono hJ₂).monotone (Fin.mk_le_mk.mpr (by dsimp [k] at s; omega))
          have h2 := hblkb₂ p hpb
          omega
        have hM_eq : Finset.univ.image u₁.1 ∪ u₁.2.2.primeFactors.image (blkOf x g) =
            Finset.univ.image u₂.1 ∪ u₂.2.2.primeFactors.image (blkOf x g) := by
          rw [← himg₁, ← himg₂, ← Finset.image_union, ← Finset.image_union, hpf_eq]
        -- Suppose `u₁.1 (k-1) < u₂.1 (k-1)` or vice versa: contradiction via cardinality of `{m ∈ M | m ≤ max}`.
        have hmax_eq : u₁.1 ⟨k - 1, by unfold k kThr; omega⟩ = u₂.1 ⟨k - 1, by unfold k kThr; omega⟩ := by
          set c₁ := u₁.1 ⟨k - 1, by unfold k kThr; omega⟩
          set c₂ := u₂.1 ⟨k - 1, by unfold k kThr; omega⟩
          have hfilt₁ : (Finset.univ.image u₁.1 ∪ u₁.2.2.primeFactors.image (blkOf x g)).filter
              (fun m => m ≤ c₁) = Finset.univ.image u₁.1 := by
            ext m; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hle⟩
              · exact h1
              · exfalso
                have := hlt_all ⟨k - 1, by unfold k kThr; omega⟩ m h2
                omega
            · intro h1
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
              exact ⟨Or.inl h1, (ValidChain_strictMono hJ₁).monotone (Fin.mk_le_mk.mpr (by omega))⟩
          have hfilt₂ : (Finset.univ.image u₂.1 ∪ u₂.2.2.primeFactors.image (blkOf x g)).filter
              (fun m => m ≤ c₂) = Finset.univ.image u₂.1 := by
            ext m; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hle⟩
              · exact h1
              · exfalso
                have := hlt_all₂ ⟨k - 1, by unfold k kThr; omega⟩ m h2
                omega
            · intro h1
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
              exact ⟨Or.inl h1, (ValidChain_strictMono hJ₂).monotone (Fin.mk_le_mk.mpr (by omega))⟩
          have hcard₁ : (Finset.univ.image u₁.1).card = k := by
            rw [Finset.card_image_of_injective _ (ValidChain_strictMono hJ₁).injective,
              Finset.card_univ, Fintype.card_fin]
          have hcard₂ : (Finset.univ.image u₂.1).card = k := by
            rw [Finset.card_image_of_injective _ (ValidChain_strictMono hJ₂).injective,
              Finset.card_univ, Fintype.card_fin]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : Finset.univ.image u₁.1 ⊆ (Finset.univ.image u₂.1).erase c₂ := by
              intro m hm
              have hle : m ≤ c₁ := by
                obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
                exact (ValidChain_strictMono hJ₁).monotone (Fin.mk_le_mk.mpr (by omega))
              have hmM : m ∈ Finset.univ.image u₂.1 ∪ u₂.2.2.primeFactors.image (blkOf x g) :=
                hM_eq ▸ Finset.mem_union_left _ hm
              have hm₂ : m ∈ Finset.univ.image u₂.1 := by
                rw [← hfilt₂]; exact Finset.mem_filter.mpr ⟨hmM, by omega⟩
              exact Finset.mem_erase.mpr ⟨by omega, hm₂⟩
            have hc₂_mem : c₂ ∈ Finset.univ.image u₂.1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have := Finset.card_le_card hsub
            rw [hcard₁, Finset.card_erase_of_mem hc₂_mem, hcard₂] at this
            have : 1 ≤ k := by unfold k kThr; omega
            omega
          · have hsub : Finset.univ.image u₂.1 ⊆ (Finset.univ.image u₁.1).erase c₁ := by
              intro m hm
              have hle : m ≤ c₂ := by
                obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
                exact (ValidChain_strictMono hJ₂).monotone (Fin.mk_le_mk.mpr (by omega))
              have hmM : m ∈ Finset.univ.image u₁.1 ∪ u₁.2.2.primeFactors.image (blkOf x g) :=
                hM_eq.symm ▸ Finset.mem_union_left _ hm
              have hm₁ : m ∈ Finset.univ.image u₁.1 := by
                rw [← hfilt₁]; exact Finset.mem_filter.mpr ⟨hmM, by omega⟩
              exact Finset.mem_erase.mpr ⟨by omega, hm₁⟩
            have hc₁_mem : c₁ ∈ Finset.univ.image u₁.1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have := Finset.card_le_card hsub
            rw [hcard₂, Finset.card_erase_of_mem hc₁_mem, hcard₁] at this
            have : 1 ≤ k := by unfold k kThr; omega
            omega
        -- With `c₁ = c₂`, both images equal `M.filter (· ≤ c₁)`.
        set c := u₁.1 ⟨k - 1, by unfold k kThr; omega⟩
        ext m; constructor
        · intro hm
          have hle : m ≤ c := by
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
            exact (ValidChain_strictMono hJ₁).monotone (Fin.mk_le_mk.mpr (by omega))
          have hmM : m ∈ Finset.univ.image u₂.1 ∪ u₂.2.2.primeFactors.image (blkOf x g) :=
            hM_eq ▸ Finset.mem_union_left _ hm
          rcases Finset.mem_union.mp hmM with h1 | h2
          · exact h1
          · exfalso; have := hlt_all₂ ⟨k - 1, by unfold k kThr; omega⟩ m h2; omega
        · intro hm
          have hle : m ≤ c := by
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
            rw [hmax_eq]
            exact (ValidChain_strictMono hJ₂).monotone (Fin.mk_le_mk.mpr (by omega))
          have hmM : m ∈ Finset.univ.image u₁.1 ∪ u₁.2.2.primeFactors.image (blkOf x g) :=
            hM_eq.symm ▸ Finset.mem_union_left _ hm
          rcases Finset.mem_union.mp hmM with h1 | h2
          · exact h1
          · exfalso; have := hlt_all ⟨k - 1, by unfold k kThr; omega⟩ m h2; omega
      -- Two strictly monotone functions `Fin k → ℕ` with the same image are equal!
      have hcard_lt : ∀ (f : Fin k → ℕ), StrictMono f → ∀ t : Fin k,
          ((Finset.univ.image f).filter (fun y => y < f t)).card = t.val := by
        intro f hf t
        have h1 : (Finset.univ.image f).filter (fun y => y < f t) =
            (Finset.univ.filter (fun s : Fin k => s.val < t.val)).image f := by
          ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨s, rfl⟩, hlt⟩; exact ⟨s, hf.lt_iff_lt.mp hlt, rfl⟩
          · rintro ⟨s, hlt, rfl⟩; exact ⟨⟨s, rfl⟩, hf hlt⟩
        rw [h1, Finset.card_image_of_injective _ hf.injective]
        have hbij : (Finset.univ.filter (fun s : Fin k => s.val < t.val)).card = (Finset.range t.val).card := by
          refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
          · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hmt : m < t.val := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hmt t.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩, rfl⟩
        rw [hbij, Finset.card_range]
      funext t
      have hm1 := ValidChain_strictMono hJ₁
      have hm2 := ValidChain_strictMono hJ₂
      have hc1 := hcard_lt u₁.1 hm1 t
      have hc2 := hcard_lt u₂.1 hm2 t
      rw [← hset_eq] at hc2
      rcases lt_trichotomy (u₁.1 t) (u₂.1 t) with hlt | heq' | hgt
      · exfalso
        have hss : (Finset.univ.image u₁.1).filter (fun y => y < u₁.1 t) ⊂
            (Finset.univ.image u₁.1).filter (fun y => y < u₂.1 t) := by
          rw [Finset.ssubset_iff_of_subset (fun y hy => by
            obtain ⟨hyI, hylt⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hyI, lt_trans hylt hlt⟩)]
          exact ⟨u₁.1 t, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        have := Finset.card_lt_card hss
        omega
      · exact heq'
      · exfalso
        have hss : (Finset.univ.image u₁.1).filter (fun y => y < u₂.1 t) ⊂
            (Finset.univ.image u₁.1).filter (fun y => y < u₁.1 t) := by
          rw [Finset.ssubset_iff_of_subset (fun y hy => by
            obtain ⟨hyI, hylt⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hyI, lt_trans hylt hgt⟩)]
          exact ⟨u₂.1 t, Finset.mem_filter.mpr ⟨hset_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hgt⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        have := Finset.card_lt_card hss
        omega
    -- Now recover `a₁ = a₂` and `b₁ = b₂`.
    have ha_pf : u₁.2.1.primeFactors = u₂.2.1.primeFactors := by
      ext p; constructor
      · intro hp
        have hle := hblka₁ p hp
        have hmem : p ∈ u₂.2.1.primeFactors ∪ u₂.2.2.primeFactors := hpf_eq ▸ Finset.mem_union_left _ hp
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact h1
        · exfalso; have := hblkb₂ p h2; rw [← hJ_eq] at this; omega
      · intro hp
        have hle := hblka₂ p hp
        have hmem : p ∈ u₁.2.1.primeFactors ∪ u₁.2.2.primeFactors := hpf_eq.symm ▸ Finset.mem_union_left _ hp
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact h1
        · exfalso; have := hblkb₁ p h2; rw [hJ_eq] at this; omega
    have ha_eq : u₁.2.1 = u₂.2.1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsqa₁, ← Nat.prod_primeFactors_of_squarefree hsqa₂, ha_pf]
    have hb_eq : u₁.2.2 = u₂.2.2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hsqa₂.ne_zero)
        (by dsimp only [e] at heq; rw [ha_eq] at heq; exact heq)
    cases u₁; cases u₂; simp only at hJ_eq ha_eq hb_eq
    subst hJ_eq
    congr 1; exact Prod.ext ha_eq hb_eq
  · -- Surjectivity: given `e ∈ E_v`, extract the `k` smallest block indices `J` and split `e = a * b`.
    intro e he
    obtain ⟨heGS, hprof⟩ := Finset.mem_filter.mp he
    obtain ⟨heAll, _, hsep⟩ := Finset.mem_filter.mp heGS
    obtain ⟨heIcc, hsq, hcard, hsub⟩ := Finset.mem_filter.mp heAll
    have hinj_blk : Set.InjOn (blkOf x g) (e.primeFactors : Set ℕ) := by
      intro p hp q hq hpeq
      by_contra hne
      have hd := hsep p hp q hq hne
      rw [hpeq, Nat.dist_self] at hd; omega
    set M := e.primeFactors.image (blkOf x g)
    have hM_card : M.card = n := by rw [Finset.card_image_of_injOn hinj_blk, hcard]
    set S_pref := e.primeFactors.filter (fun p => blkOf x g p ≤ cutM L r)
    have hSpref_eq : S_pref = (Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val)).biUnion
        (fun i => e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)) := by
      ext p; simp only [S_pref, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpe, hle⟩
        obtain ⟨i, hir, hpi⟩ := (mem_prefix_blkOf_iff hc r (hsub hpe)).mp hle
        exact ⟨i, hir, hpe, hpi⟩
      · rintro ⟨i, hir, hpe, hpi⟩
        exact ⟨hpe, (mem_prefix_blkOf_iff hc r (hsub hpe)).mpr ⟨i, hir, hpi⟩⟩
    have hSpref_card : S_pref.card = prefSum v r := by
      rw [hSpref_eq, Finset.card_biUnion]
      · unfold prefSum
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun hprof i; unfold profOf at this; exact this
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact Finset.disjoint_left.mp (CellPrimes_disjoint hc hij)
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hk_le_pref : k ≤ S_pref.card := by rw [hSpref_card]; exact canonIdx_spec v hgv
    have hMpref_sub : S_pref.image (blkOf x g) ⊆ M := Finset.image_subset_image (Finset.filter_subset _ _)
    have hMpref_card : (S_pref.image (blkOf x g)).card = S_pref.card :=
      Finset.card_image_of_injOn (hinj_blk.mono (Finset.filter_subset _ _))
    have hk_le_M : k ≤ M.card := by
      calc k ≤ (S_pref.image (blkOf x g)).card := by omega
        _ ≤ M.card := Finset.card_le_card hMpref_sub
    -- Define `J : Fin k → ℕ` as the `k` smallest elements of `M` via `M.orderEmbOfFin rfl`.
    let emb := M.orderEmbOfFin rfl
    let J : Fin k → ℕ := fun t => emb ⟨t.val, by omega⟩
    have hJ_mem : ∀ t : Fin k, J t ∈ M := fun t => Finset.orderEmbOfFin_mem M rfl ⟨t.val, by omega⟩
    have hJ_mono : StrictMono J := fun a b hab => emb.strictMono (Fin.mk_lt_mk.mpr hab)
    -- Every `J t ≤ cutM L r` because `S_pref.image (blkOf x g)` has `≥ k` elements all `≤ cutM L r`.
    have hJ_le_cutM : ∀ t : Fin k, J t ≤ cutM L r := by
      intro t
      by_contra hgt
      push_neg at hgt
      -- Then every element of `S_pref.image (blkOf x g)` is `< J t`, so its preimage under `emb`
      -- lies in `{s : Fin M.card | s.val < t.val}`, which has card `t.val < k ≤ S_pref.card`, contradiction!
      have hsub_lt : S_pref.image (blkOf x g) ⊆ (Finset.univ.filter (fun s : Fin M.card => s.val < t.val)).image emb := by
        intro m hm
        have hmM : m ∈ M := hMpref_sub hm
        obtain ⟨s, rfl⟩ : ∃ s : Fin M.card, emb s = m := by
          have hrng : Set.range emb = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
          have : m ∈ Set.range emb := hrng.symm ▸ hmM
          exact this
        obtain ⟨p, hps, hpm⟩ := Finset.mem_image.mp hm
        have hple : emb s ≤ cutM L r := hpm ▸ (Finset.mem_filter.mp hps).2
        have hslt : s < ⟨t.val, by omega⟩ := emb.lt_iff_lt.mp (lt_of_le_of_lt hple hgt)
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt⟩, rfl⟩
      have hcard_lt : ((Finset.univ.filter (fun s : Fin M.card => s.val < t.val)).image emb).card ≤ t.val := by
        calc _ ≤ (Finset.univ.filter (fun s : Fin M.card => s.val < t.val)).card := Finset.card_image_le
          _ ≤ (Finset.range t.val).card := by
              refine Finset.card_le_card_of_injOn (fun s : Fin M.card => s.val)
                (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
                (fun a _ b _ h => Fin.ext h)
          _ = t.val := Finset.card_range _
      have := Finset.card_le_card hsub_lt
      omega
    have hJ_valid : J ∈ ValidChain L r := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t =>
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hJ_le_cutM t⟩, ?_⟩
      intro t ht
      obtain ⟨p, hpe, hpm⟩ := Finset.mem_image.mp (hJ_mem t)
      obtain ⟨q, hqe, hqm⟩ := Finset.mem_image.mp (hJ_mem ⟨t.val + 1, ht⟩)
      have hlt : J t < J ⟨t.val + 1, ht⟩ := hJ_mono (Fin.mk_lt_mk.mpr (by omega))
      have hpq : p ≠ q := fun heq => by subst heq; rw [hpm] at hqm; omega
      have hd := hsep p hpe q hqe hpq
      rw [hpm, hqm, Nat.dist] at hd
      omega
    -- Split `e.primeFactors` at `c = J (k - 1)`.
    set c := J ⟨k - 1, by unfold k kThr; omega⟩
    set Pa := e.primeFactors.filter (fun p => blkOf x g p ≤ c)
    set Pb := e.primeFactors.filter (fun p => c < blkOf x g p)
    set a := ∏ p ∈ Pa, p
    set b := ∏ p ∈ Pb, p
    have hPa_pr : ∀ p ∈ Pa, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hPb_pr : ∀ p ∈ Pb, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hdisj_ab : Disjoint Pa Pb := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion_ab : Pa ∪ Pb = e.primeFactors := by
      ext p; simp only [Pa, Pb, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt (blkOf x g p) c with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hab_eq : a * b = e := by
      dsimp [a, b]
      rw [← Finset.prod_union hdisj_ab, hunion_ab]
      exact Nat.prod_primeFactors_of_squarefree hsq
    have hsqa : Squarefree a := hsq.squarefree_of_dvd ⟨b, hab_eq.symm⟩
    have hsqb : Squarefree b := hsq.squarefree_of_dvd ⟨a, by rw [mul_comm]; exact hab_eq.symm⟩
    have hpf_a : a.primeFactors = Pa := by
      have h1 : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p).primeFactors = S := by
        intro S; induction S using Finset.induction with
        | empty => intro _; simp
        | @insert q S hq ih =>
          intro hS
          have hq_pr := hS q (Finset.mem_insert_self q S)
          have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
          rw [Finset.prod_insert hq, Nat.primeFactors_mul hq_pr.ne_zero
            (Finset.prod_pos fun p hp => (hS' p hp).pos).ne', hq_pr.primeFactors, ih hS']
          ext p; simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact h1 Pa hPa_pr
    have hpf_b : b.primeFactors = Pb := by
      have h1 : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p).primeFactors = S := by
        intro S; induction S using Finset.induction with
        | empty => intro _; simp
        | @insert q S hq ih =>
          intro hS
          have hq_pr := hS q (Finset.mem_insert_self q S)
          have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
          rw [Finset.prod_insert hq, Nat.primeFactors_mul hq_pr.ne_zero
            (Finset.prod_pos fun p hp => (hS' p hp).pos).ne', hq_pr.primeFactors, ih hS']
          ext p; simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact h1 Pb hPb_pr
    have hPa_img : Pa.image (blkOf x g) = Finset.univ.image J := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpe := (Finset.mem_filter.mp hp).1
        have hle := (Finset.mem_filter.mp hp).2
        have hmM : blkOf x g p ∈ M := Finset.mem_image_of_mem _ hpe
        have hrng : Set.range emb = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
        have hmem_rng : blkOf x g p ∈ Set.range emb := by rw [hrng]; exact hmM
        obtain ⟨s, hs⟩ := hmem_rng
        have hk_pos : 0 < k := by unfold k kThr; omega
        have hk1_lt : k - 1 < M.card := by omega
        have hle_emb : emb s ≤ emb ⟨k - 1, hk1_lt⟩ := by
          rw [hs]; exact hle
        have hsle : s ≤ ⟨k - 1, hk1_lt⟩ := emb.le_iff_le.mp hle_emb
        have hs_lt_k : s.val < k := by
          have : s.val ≤ k - 1 := hsle
          omega
        exact ⟨⟨s.val, hs_lt_k⟩, hs⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨p, hpe, hpm⟩ := Finset.mem_image.mp (hJ_mem t)
        have hle : blkOf x g p ≤ c := hpm ▸ hJ_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        exact ⟨p, Finset.mem_filter.mpr ⟨hpe, hle⟩, hpm⟩
    have hPa_card : Pa.card = k := by
      have h1 := Finset.card_image_of_injOn (s := Pa)
        (hinj_blk.mono (Finset.filter_subset (fun p => blkOf x g p ≤ c) e.primeFactors))
      rw [hPa_img, Finset.card_image_of_injective _ hJ_mono.injective, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have ha_mem : a ∈ Aset71 k (lamJ x J) := by
      rw [Aset71_lamJ_mem_iff hc r hJ_valid a]
      refine ⟨hsqa, by rw [hpf_a, hPa_card], fun t => ?_⟩
      rw [hpf_a]
      have hJt_in : J t ∈ Pa.image (blkOf x g) := by
        rw [hPa_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      obtain ⟨p₀, hp₀a, hp₀b⟩ := Finset.mem_image.mp hJt_in
      have hp₀_blk : p₀ ∈ Blk x (J t) := hp₀b ▸ (blkOf_spec (hsub (Finset.mem_filter.mp hp₀a).1)).2
      refine Finset.card_eq_one.mpr ⟨p₀, ?_⟩
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpa, hpblk⟩
        have hpe := (Finset.mem_filter.mp hpa).1
        have hpb := blkOf_eq_of_mem hc (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          (ValidChain_le_cutM hJ_valid t).trans (cutM_le_lastM_of_good hc r)⟩) hpblk
        exact hinj_blk hpe (Finset.mem_filter.mp hp₀a).1 (hpb.trans hp₀b.symm)
      · rintro rfl; exact ⟨hp₀a, hp₀_blk⟩
    have hb_mem : b ∈ Bset x g n v r J := by
      have hb_le_e : b ≤ e := Nat.le_of_dvd (Finset.mem_Icc.mp heIcc).1 ⟨a, by rw [mul_comm]; exact hab_eq.symm⟩
      have hPb_card : Pb.card = n - k := by
        have h1 : Pa.card + Pb.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj_ab, hunion_ab, hcard]
        omega
      refine mem_Bset_iff.mpr ⟨⟨Nat.one_le_iff_ne_zero.mpr hsqb.ne_zero,
        hb_le_e.trans (Finset.mem_Icc.mp heIcc).2⟩, hsqb, by rw [hpf_b, hPb_card],
        by rw [hpf_b]; exact (Finset.filter_subset _ _).trans hsub, ?_, ?_, ?_⟩
      · intro p hp q hq hpq
        rw [hpf_b] at hp hq
        exact hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · intro p hp
        rw [hpf_b] at hp
        have hpe := (Finset.mem_filter.mp hp).1
        have hgt : J ⟨kThr r - 1, by have := kThr_ge_seven r; omega⟩ < blkOf x g p := (Finset.mem_filter.mp hp).2
        obtain ⟨q, hqe, hqc⟩ := Finset.mem_image.mp (hJ_mem ⟨kThr r - 1, by have := kThr_ge_seven r; omega⟩)
        have hpq : p ≠ q := fun heq => by subst heq; omega
        have hd := hsep p hpe q hqe hpq
        rw [hqc, Nat.dist] at hd; omega
      · intro i
        have hprof_i := congrFun hprof i
        have ha_i := profOf_Aset71_eq_profOfChain hc r hJ_valid ha_mem i
        unfold profOf at hprof_i ha_i ⊢
        rw [← hprof_i, ← ha_i, hpf_a, hpf_b, ← hunion_ab, Finset.filter_union,
          Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_ab)]
        omega
    exact ⟨⟨J, (a, b)⟩, Finset.mem_sigma.mpr ⟨hJ_valid, Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩⟩, hab_eq⟩

/-- Full canonical disjoint chain bijection over all good profiles `v ∈ (Vec n).filter isGoodVec`. -/
theorem sum_E_good_sep_eq_chains {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ}
    (hzn : (zHi x g) ^ n ≤ x) (f : ℕ → ℝ) :
    ∑ e ∈ E_good_sep x g n, f e =
      ∑ v ∈ (Vec n).filter isGoodVec,
        if hgv : isGoodVec v then
          ∑ J ∈ ValidChain (Real.log x) (canonIdx v hgv),
            ∑ a ∈ Aset71 (kThr (canonIdx v hgv)) (lamJ x J),
              ∑ b ∈ Bset x g n v (canonIdx v hgv) J, f (a * b)
        else 0 := by
  classical
  have hmaps : ∀ e ∈ E_good_sep x g n, profOf x g e ∈ (Vec n).filter isGoodVec := by
    intro e he
    obtain ⟨heAll, hgv, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨profOf_mem_Vec hc heAll, hgv⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hvVec, hgv⟩ := Finset.mem_filter.mp hv
  rw [dif_pos hgv]
  exact sum_E_good_sep_prof_eq_chains hc hvVec hgv hzn f

/-! ### 3. Cofactor indicator `cCofactor` and uniform `L²` density bound `ς` -/

open Classical in
def cCofactor (x g : ℝ) (n : ℕ) (v : Fin 13 → ℕ) (r : Fin 12) (J : Fin (kThr r) → ℕ) (w : ℕ) : ℝ :=
  if ∃ b ∈ Bset x g n v r J, ∃ q : ℕ, Nat.Prime q ∧ zHi x g < (q : ℝ) ∧ w = b * q then 1 else 0

lemma cCofactor_bounds (x g : ℝ) (n : ℕ) (v : Fin 13 → ℕ) (r : Fin 12) (J : Fin (kThr r) → ℕ) (w : ℕ) :
    0 ≤ cCofactor x g n v r J w ∧ cCofactor x g n v r J w ≤ 1 := by
  unfold cCofactor; split_ifs <;> norm_num

/-- Uniqueness of `(b, q)` from `w = b * q` when `b ∈ Bset` (primes `≤ zHi`) and `q` prime `> zHi`. -/
lemma cCofactor_unique {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ} {v : Fin 13 → ℕ} {r : Fin 12}
    {J : Fin (kThr r) → ℕ} {b₁ b₂ q₁ q₂ : ℕ}
    (hb₁ : b₁ ∈ Bset x g n v r J) (hb₂ : b₂ ∈ Bset x g n v r J)
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hgt₁ : zHi x g < (q₁ : ℝ)) (hgt₂ : zHi x g < (q₂ : ℝ))
    (heq : b₁ * q₁ = b₂ * q₂) : b₁ = b₂ ∧ q₁ = q₂ := by
  obtain ⟨_, hsq₂, _, hsub₂, _, _, _⟩ := mem_Bset_iff.mp hb₂
  have hq₁_dvd : q₁ ∣ b₂ * q₂ := ⟨b₁, by rw [← heq, mul_comm]⟩
  have hq₁_not_b₂ : ¬ (q₁ ∣ b₂) := by
    intro hd
    have hmem : q₁ ∈ b₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₁, hd, hsq₂.ne_zero⟩
    have hle := ((allCellPrimes_mem_iff hc).mp (hsub₂ hmem)).2.2
    linarith
  have hq₁_dvd_q₂ : q₁ ∣ q₂ := (hq₁.dvd_mul.mp hq₁_dvd).resolve_left hq₁_not_b₂
  have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq₁_dvd_q₂
  subst hq_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hq₁.pos heq, rfl⟩

lemma sum_inv_Bset_le {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ} (v : Fin 13 → ℕ)
    (r : Fin 12) (J : Fin (kThr r) → ℕ) :
    ∑ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ) ≤
      (∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ)) ^ (n - kThr r) := by
  classical
  set m := n - kThr r
  have hinj : Set.InjOn (fun b : ℕ => b.primeFactors) (Bset x g n v r J : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    have h1 := (mem_Bset_iff.mp hb₁).2.1
    have h2 := (mem_Bset_iff.mp hb₂).2.1
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
  have hmaps : ∀ b ∈ Bset x g n v r J, b.primeFactors ∈ (allCellPrimes x g).powersetCard m := by
    intro b hb
    obtain ⟨_, _, hcard, hsub, _, _, _⟩ := mem_Bset_iff.mp hb
    exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
  have hval : ∀ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ) = ∏ p ∈ b.primeFactors, (1 : ℝ) / (p : ℝ) := by
    intro b hb
    have hsq := (mem_Bset_iff.mp hb).2.1
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun _ _ => (one_div _).symm
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc ∑ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ)
      = ∑ b ∈ Bset x g n v r J, ∏ p ∈ b.primeFactors, (1 : ℝ) / (p : ℝ) := Finset.sum_congr rfl hval
    _ ≤ ∑ T ∈ (allCellPrimes x g).powersetCard m, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
        have himg := Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (1 : ℝ) / (p : ℝ))
          (g := fun b : ℕ => b.primeFactors) (s := Bset x g n v r J) (fun a ha b hb h => hinj ha hb h)
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ ≤ (∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ)) ^ m / (Nat.factorial m : ℝ) :=
        sum_powersetCard_inv_le _ _
    _ ≤ (∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ)) ^ m :=
        div_le_self (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) hfac1

/-- Uniform `L²` density bound `ς` for the cofactor indicator `cCofactor x g n v r J` on `[1, Q]`
for all `Q ≥ x^(1/2)`. -/
theorem Bset_cofactor_sigma {n : ℕ} {g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      GoodCutoff x g ∧
      ∀ (v : Fin 13 → ℕ) (r : Fin 12) (J : Fin (kThr r) → ℕ) (Q : ℝ),
        x ^ (1 / 2 : ℝ) ≤ Q →
        ∑ w ∈ Finset.Icc 1 (Nat.floor Q), (cCofactor x g n v r J w) ^ 2 ≤
          (C_s * (Real.log (Real.log x)) ^ n * (Real.log x) ^ (-(1 / 2 : ℝ))) ^ 2 * Q := by
  classical
  obtain ⟨X₁, hX₁3, hgc⟩ := eventually_goodCutoff hg0 hg
  obtain ⟨C_all, hCall, hall⟩ := sum_inv_allCellPrimes_le
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 3 / 5) (by norm_num))
  set Q₁ := max Q₀ 2
  have hQ₁_ge : 2 ≤ Q₁ := le_max_right _ _
  -- Eventually in `L = log x`: `n * L^(1 - 2*g) ≤ L / 4`, `Q₁ ≤ exp(L / 4)`, `C_all ≤ log L`.
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      (n : ℝ) * L ^ (1 - 2 * g) ≤ L / 4 ∧
      4 * Real.log Q₁ ≤ L ∧
      C_all ≤ Real.log L := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 : ∀ᶠ L : ℝ in atTop, (n : ℝ) * L ^ (1 - 2 * g) ≤ L / 4 := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (4 * (n : ℝ))
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have hmul : 4 * (n : ℝ) * L ^ (1 - 2 * g) ≤ L := by
        calc 4 * (n : ℝ) * L ^ (1 - 2 * g) ≤ L ^ (2 * g) * L ^ (1 - 2 * g) :=
              mul_le_mul_of_nonneg_right hL (by positivity)
          _ = L ^ (2 * g + (1 - 2 * g)) := (Real.rpow_add hL0 _ _).symm
          _ = L := by norm_num
      linarith
    have e3 := eventually_ge_atTop (4 * Real.log Q₁)
    have e4 := Real.tendsto_log_atTop.eventually_ge_atTop C_all
    filter_upwards [e1, e2, e3, e4] with L a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev_L
  set C_s : ℝ := 3 * (2 : ℝ) ^ n
  refine ⟨C_s, by positivity, max X₁ (Real.exp (max L₀ 10)), le_trans hX₁3 (le_max_left _ _), fun x hx => ?_⟩
  have hc : GoodCutoff x g := hgc x ((le_max_left _ _).trans hx)
  refine ⟨hc, fun v r J Q hQ => ?_⟩
  set L := Real.log x
  set L₂ := Real.log L
  have hx0 : 0 < x := by linarith [hc.hx]
  have hLpos := hc.hL_pos
  have hL_ge : max L₀ 10 ≤ L := (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)
  obtain ⟨_, hzn4, hQ₁L, hCall_L₂⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL2pos : 0 < L₂ := by linarith [hc.hL2]
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hQ
  -- Every `b ∈ Bset` satisfies `b ≤ x^(1/4)`, so `Q / b ≥ x^(1/4) ≥ Q₁ ≥ Q₀`.
  have hb_le_x4 : ∀ b ∈ Bset x g n v r J, (b : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    intro b hb
    obtain ⟨_, hsq, hcard, hsub, _, _, _⟩ := mem_Bset_iff.mp hb
    have hcard_le : b.primeFactors.card ≤ n := by omega
    have hzHi1 : 1 ≤ zHi x g := by
      unfold zHi blkLam; exact Real.one_le_exp (by positivity)
    calc (b : ℝ) = ∏ p ∈ b.primeFactors, (p : ℝ) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          push_cast; rfl
      _ ≤ ∏ _p ∈ b.primeFactors, zHi x g :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2)
      _ = (zHi x g) ^ b.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (zHi x g) ^ n := pow_le_pow_right₀ hzHi1 hcard_le
      _ ≤ (Real.exp (L ^ (1 - 2 * g))) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hc.hzHi_le_exp n
      _ = Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr hzn4
      _ = x ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  have hlog4_le2 : Real.log 4 + 3 / 5 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  -- Cover `{w ∈ Icc 1 ⌊Q⌋₊ | cCofactor w = 1}` by `b ∈ Bset` and `q ∈ Nat.primesLE ⌊Q / b⌋₊`.
  set GoodW := (Finset.Icc 1 (Nat.floor Q)).filter (fun w =>
    ∃ b ∈ Bset x g n v r J, ∃ q : ℕ, Nat.Prime q ∧ zHi x g < (q : ℝ) ∧ w = b * q)
  have hsum_eq : ∑ w ∈ Finset.Icc 1 (Nat.floor Q), (cCofactor x g n v r J w) ^ 2 = (GoodW.card : ℝ) := by
    have hterm : ∀ w ∈ Finset.Icc 1 (Nat.floor Q),
        (cCofactor x g n v r J w) ^ 2 =
          if (∃ b ∈ Bset x g n v r J, ∃ q : ℕ, Nat.Prime q ∧ zHi x g < (q : ℝ) ∧ w = b * q)
          then (1 : ℝ) else 0 := by
      intro w _; unfold cCofactor; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hGoodW_sub : GoodW ⊆ (Bset x g n v r J).biUnion fun b =>
      (Nat.primesLE (Nat.floor (Q / (b : ℝ)))).image (fun q => b * q) := by
    intro w hw
    obtain ⟨hwIcc, b, hb, q, hqpr, _, rfl⟩ := Finset.mem_filter.mp hw
    have hb1 : 1 ≤ b := (mem_Bset_iff.mp hb).1.1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbq_le : ((b * q : ℕ) : ℝ) ≤ Q :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hwIcc).2) (Nat.floor_le hQpos.le)
    have hq_le : (q : ℝ) ≤ Q / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by push_cast at hbq_le; linarith)
    refine Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le, hqpr⟩
  have hcard_bd : (GoodW.card : ℝ) ≤ ∑ b ∈ Bset x g n v r J, (Nat.primeCounting (Nat.floor (Q / (b : ℝ))) : ℝ) := by
    have hnat : GoodW.card ≤ ∑ b ∈ Bset x g n v r J, Nat.primeCounting (Nat.floor (Q / (b : ℝ))) := by
      calc GoodW.card
          ≤ ((Bset x g n v r J).biUnion fun b =>
              (Nat.primesLE (Nat.floor (Q / (b : ℝ)))).image (fun q => b * q)).card :=
            Finset.card_le_card hGoodW_sub
        _ ≤ ∑ b ∈ Bset x g n v r J, ((Nat.primesLE (Nat.floor (Q / (b : ℝ)))).image (fun q => b * q)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ b ∈ Bset x g n v r J, (Nat.primesLE (Nat.floor (Q / (b : ℝ)))).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ b ∈ Bset x g n v r J, Nat.primeCounting (Nat.floor (Q / (b : ℝ))) := by
            simp_rw [Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hnat
  have hper_b : ∀ b ∈ Bset x g n v r J,
      (Nat.primeCounting (Nat.floor (Q / (b : ℝ))) : ℝ) ≤ 8 * Q / ((b : ℝ) * L) := by
    intro b hb
    have hb1 : 1 ≤ b := (mem_Bset_iff.mp hb).1.1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hQb_ge_x4 : x ^ (1 / 4 : ℝ) ≤ Q / (b : ℝ) := by
      have h1 : x ^ (1 / 4 : ℝ) * (b : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (hb_le_x4 b hb) (Real.rpow_pos_of_pos hx0 _).le
      have h2 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      exact (le_div_iff₀ hbpos).mpr (by linarith)
    have hx4_ge_Q1 : Q₁ ≤ x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]
      have h1 : Real.log Q₁ ≤ L * (1 / 4 : ℝ) := by linarith
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by linarith : 0 < Q₁)] at this
    have hQb_ge_Q0 : Q₀ ≤ Q / (b : ℝ) := (le_max_left _ _).trans (hx4_ge_Q1.trans hQb_ge_x4)
    have hlog_Qb : L / 4 ≤ Real.log (Q / (b : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hQb_ge_x4
      rw [Real.log_rpow hx0] at h1; linarith
    have hlog_Qb_pos : 0 < Real.log (Q / (b : ℝ)) := by linarith
    calc (Nat.primeCounting (Nat.floor (Q / (b : ℝ))) : ℝ)
        ≤ (Real.log 4 + 3 / 5) * (Q / (b : ℝ)) / Real.log (Q / (b : ℝ)) := hQ₀ (Q / (b : ℝ)) hQb_ge_Q0
      _ ≤ 2 * (Q / (b : ℝ)) / Real.log (Q / (b : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ hlog_Qb_pos.le
          exact mul_le_mul_of_nonneg_right hlog4_le2 (by positivity)
      _ ≤ 2 * (Q / (b : ℝ)) / (L / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_Qb
      _ = 8 * Q / ((b : ℝ) * L) := by field_simp; ring
  have hS_all_le : ∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ) ≤ 2 * L₂ := by
    linarith [hall x g hg0 hg hc]
  have h2L2_ge1 : (1 : ℝ) ≤ 2 * L₂ := by linarith [hc.hL2]
  have hBsum : ∑ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ) ≤ (2 * L₂) ^ n := by
    calc ∑ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ)
        ≤ (∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ)) ^ (n - kThr r) := sum_inv_Bset_le hc v r J
      _ ≤ (2 * L₂) ^ (n - kThr r) :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_all_le _
      _ ≤ (2 * L₂) ^ n := pow_le_pow_right₀ h2L2_ge1 (Nat.sub_le n (kThr r))
  have hrhs : (C_s * L₂ ^ n * L ^ (-(1 / 2 : ℝ))) ^ 2 * Q = 9 * (2 * L₂) ^ (2 * n) * Q / L := by
    have he : (L ^ (-(1 / 2 : ℝ))) ^ 2 = L⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num; exact Real.rpow_neg_one _
    have hpow2 : ((2 : ℝ) ^ n * L₂ ^ n) ^ 2 = (2 * L₂) ^ (2 * n) := by
      rw [← mul_pow, ← pow_mul, mul_comm n 2]
    dsimp [C_s]
    calc (3 * (2 : ℝ) ^ n * L₂ ^ n * L ^ (-(1 / 2 : ℝ))) ^ 2 * Q
        = 9 * ((2 : ℝ) ^ n * L₂ ^ n) ^ 2 * (L ^ (-(1 / 2 : ℝ))) ^ 2 * Q := by ring
      _ = 9 * (2 * L₂) ^ (2 * n) * L⁻¹ * Q := by rw [hpow2, he]
      _ = 9 * (2 * L₂) ^ (2 * n) * Q / L := by field_simp
  have hpow_le2 : (2 * L₂) ^ n ≤ (2 * L₂) ^ (2 * n) :=
    pow_le_pow_right₀ h2L2_ge1 (by omega)
  rw [hsum_eq, hrhs]
  calc (GoodW.card : ℝ)
      ≤ ∑ b ∈ Bset x g n v r J, (Nat.primeCounting (Nat.floor (Q / (b : ℝ))) : ℝ) := hcard_bd
    _ ≤ ∑ b ∈ Bset x g n v r J, 8 * Q / ((b : ℝ) * L) := Finset.sum_le_sum hper_b
    _ = (8 * Q / L) * ∑ b ∈ Bset x g n v r J, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ (8 * Q / L) * (2 * L₂) ^ n := mul_le_mul_of_nonneg_left hBsum (by positivity)
    _ ≤ (9 * Q / L) * (2 * L₂) ^ (2 * n) := by
        have h1 : (8 * Q / L) ≤ (9 * Q / L) := by
          refine div_le_div_of_nonneg_right ?_ hLpos.le; linarith
        exact mul_le_mul h1 hpow_le2 (by positivity) (by positivity)
    _ = 9 * (2 * L₂) ^ (2 * n) * Q / L := by ring

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellBijection

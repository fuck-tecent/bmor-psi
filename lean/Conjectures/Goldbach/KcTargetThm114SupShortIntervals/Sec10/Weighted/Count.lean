import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-! Counting lemmas for the square over the cofactors of both signs (owner KTw).

Without condition (c) the products `mn, rs` lie in `(0, 4N]` (paper, proof of Proposition
10.3(i), step (2)).
* `major_congr_count_le4`: fork of `KcThm26.MinRed.major_congr_count_le`
  (KcTargetThm26BilinearV2/Minor/Red/Common.lean, origin/main) under `M₂ N₂ ≤ 4H` in place of
  `M₂ N₂ < H`: a residue class modulo `H` meets `[1, 4H]` in at most four points, so the two
  injectivity steps become fiber bounds with the factor `4` (constant `16` in place of `4`).
* `cofactor_sq_sum_le_pm`: the cofactor bound of Lemma 3.2 for `q ∈ [-4H, 4H]`, from
  `KcThm26.MinRed.cofactor_sq_sum_le` applied at the shifted target `H + 4aH`
  (`H - mn = aq` iff `(H + 4aH) - mn = a (q + 4H)`). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.W

open KcThm26.MinRed

/-- A residue class modulo `H` (coprime multiplier) has at most four points in `[1, X]`,
`X ≤ 4H`. -/
lemma card_congr_class_le_four {H X a b k : ℕ} (hH : 1 ≤ H) (hXH : X ≤ 4 * H)
    (haH : Nat.Coprime a H) :
    ((Finset.Icc 1 X).filter (fun l : ℕ => (H : ℤ) ∣ (b : ℤ) * k - (a : ℤ) * l)).card ≤ 4 := by
  classical
  set S := (Finset.Icc 1 X).filter (fun l : ℕ => (H : ℤ) ∣ (b : ℤ) * k - (a : ℤ) * l)
  have hmaps : ∀ l ∈ S, (l - 1) / H ∈ Finset.range 4 := by
    intro l hl
    have hlI := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
    refine Finset.mem_range.mpr ?_
    have : l - 1 < 4 * H := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
  have hinj : Set.InjOn (fun l => (l - 1) / H) (S : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ heq
    have h1 := Finset.mem_filter.mp hl₁
    have h2 := Finset.mem_filter.mp hl₂
    have hI1 := Finset.mem_Icc.mp h1.1
    have hI2 := Finset.mem_Icc.mp h2.1
    have hdiff : (H : ℤ) ∣ (a : ℤ) * ((l₂ : ℤ) - (l₁ : ℤ)) := by
      have hsub := dvd_sub h1.2 h2.2
      convert hsub using 1; ring
    have hdvd : (H : ℤ) ∣ (l₂ : ℤ) - (l₁ : ℤ) :=
      (haH.symm.isCoprime : IsCoprime (H : ℤ) (a : ℤ)).dvd_of_dvd_mul_left hdiff
    dsimp only at heq
    have hm1 := Nat.div_add_mod (l₁ - 1) H
    have hm2 := Nat.div_add_mod (l₂ - 1) H
    have hr1 := Nat.mod_lt (l₁ - 1) (by omega : 0 < H)
    have hr2 := Nat.mod_lt (l₂ - 1) (by omega : 0 < H)
    rw [heq] at hm1
    have hlt : (l₂ : ℤ) - (l₁ : ℤ) < H ∧ -(H : ℤ) < (l₂ : ℤ) - (l₁ : ℤ) := by
      constructor <;> push_cast <;> omega
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt0 | rfl | hgt
      · exfalso
        have : q ≤ -1 := by omega
        nlinarith [hlt.2]
      · rfl
      · exfalso
        have : 1 ≤ q := by omega
        nlinarith [hlt.1]
    subst hq0
    omega
  calc S.card ≤ (Finset.range 4).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 4 := Finset.card_range 4

/-- Sum over a set through a map whose fibers have at most `K` points. -/
lemma sum_comp_le_of_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : α → β) (hg : ∀ x ∈ s, g x ∈ t) (K : ℕ)
    (hfib : ∀ y ∈ t, (s.filter (fun x => g x = y)).card ≤ K) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ s, f (g x) ≤ (K : ℝ) * ∑ y ∈ t, f y := by
  rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have h1 : ∑ x ∈ s.filter (fun x => g x = y), f (g x) =
      ∑ x ∈ s.filter (fun x => g x = y), f y :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib y hy) (hf y)

open Classical in
/-- Fork of `major_congr_count_le` with `M₂ N₂ ≤ 4H` (both signs of the cofactor). -/
lemma major_congr_count_le4 {H M N₀ M₁ M₂ N₁ N₂ a b p : ℕ}
    (hH : 4 ≤ H) (hM2 : M₂ ≤ 2 * M) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ ≤ 4 * H)
    (haH : Nat.Coprime a H) (hbH : Nat.Coprime b H) (hp : 1 ≤ p) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
      (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
      p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
      16 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4 := by
  intro I_M I_N
  set X : ℕ := M₂ * N₂
  have hXH : X ≤ 4 * H := hMN
  have hX_le : (X : ℝ) ≤ 4 * ((M : ℝ) * (N₀ : ℝ)) := by
    have : M₂ * N₂ ≤ 4 * (M * N₀) := by
      calc M₂ * N₂ ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hM2 hN2
        _ = 4 * (M * N₀) := by ring
    exact_mod_cast this
  have hXH_r : ((X : ℕ) : ℝ) ≤ 4 * (H : ℝ) := by exact_mod_cast hXH
  -- Count pairs (m, n) ∈ I_M × I_N with m * n = u is ≤ u.divisors.card
  have hfib_card : ∀ u : ℕ, 1 ≤ u →
      ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = u)).card ≤ u.divisors.card := by
    intro u hu
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro mn hmn
      rcases Finset.mem_filter.mp hmn with ⟨_, heq⟩
      exact Nat.mem_divisors.mpr ⟨⟨mn.2, heq.symm⟩, by omega⟩
    · intro x hx y hy hfst
      have hx_eq := (Finset.mem_filter.mp hx).2
      have hy_eq := (Finset.mem_filter.mp hy).2
      have hx1_pos : 0 < x.1 := by
        by_contra h0; have : x.1 = 0 := by omega
        rw [this, zero_mul] at hx_eq; omega
      have h2 : x.2 = y.2 :=
        Nat.eq_of_mul_eq_mul_left hx1_pos (hx_eq.trans (by rw [hfst]; exact hy_eq.symm))
      exact Prod.ext hfst h2
  let Pairs := ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
    (fun kl => (H : ℤ) ∣ (b : ℤ) * kl.1 - (a : ℤ) * kl.2 ∧ p ∣ kl.2)
  have hcard_le_pairs :
      ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
        (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
        p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
        ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := by
    have hnat :
        (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).card ≤
          ∑ kl ∈ Pairs, kl.1.divisors.card * kl.2.divisors.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2))
        (t := Pairs)
        (f := fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2))
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hmem, hdvd, hp_dvd⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨hm, hn⟩
          rcases Finset.mem_product.mp h2 with ⟨hr, hs⟩
          have hm1 : 1 ≤ x.1.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hn1 : 1 ≤ x.1.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hr1 : 1 ≤ x.2.1 := by have := (Finset.mem_Ioc.mp hr).1; omega
          have hs1 : 1 ≤ x.2.2 := by have := (Finset.mem_Ioc.mp hs).1; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hm1 hn1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2⟩,
            Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hr).2 (Finset.mem_Ioc.mp hs).2⟩⟩, ?_, hp_dvd⟩
          convert hdvd using 1; push_cast; ring)
      rw [hfib]
      refine Finset.sum_le_sum fun kl hkl => ?_
      have hk1 : 1 ≤ kl.1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1).1
      have hl1 : 1 ≤ kl.2 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2).1
      have hsub : (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).filter (fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2) = kl) ⊆
        ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
          ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx1, heq⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hx1).1 with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, congrArg Prod.fst heq⟩,
          Finset.mem_filter.mpr ⟨h2, congrArg Prod.snd heq⟩⟩
      calc _ ≤ (((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2))).card :=
            Finset.card_le_card hsub
        _ = ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)).card *
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)).card := Finset.card_product _ _
        _ ≤ kl.1.divisors.card * kl.2.divisors.card :=
              Nat.mul_le_mul (hfib_card kl.1 hk1) (hfib_card kl.2 hl1)
    exact_mod_cast hnat
  have hcs :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤
        (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
          (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Pairs (fun kl => (kl.1.divisors.card : ℝ))
      (fun kl => (kl.2.divisors.card : ℝ))
  -- fibers of the two projections have at most four points
  have hfib1 : ∀ k ∈ Finset.Icc 1 X, (Pairs.filter (fun kl => kl.1 = k)).card ≤ 4 := by
    intro k _
    have hsub : (Pairs.filter (fun kl => kl.1 = k)).image Prod.snd ⊆
        (Finset.Icc 1 X).filter (fun l : ℕ => (H : ℤ) ∣ (b : ℤ) * k - (a : ℤ) * l) := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨kl, hkl, rfl⟩
      rcases Finset.mem_filter.mp hkl with ⟨hklP, hk⟩
      rcases Finset.mem_filter.mp hklP with ⟨hmem, hd, _⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).2, ?_⟩
      rw [← hk]; exact hd
    have hinj : Set.InjOn Prod.snd ((Pairs.filter (fun kl => kl.1 = k)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hs
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact Prod.ext (h1.trans h2.symm) hs
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans
      (card_congr_class_le_four (by omega) hXH haH)
  have hfib2 : ∀ l ∈ Finset.Icc 1 X, (Pairs.filter (fun kl => kl.2 = l)).card ≤ 4 := by
    intro l _
    have hsub : (Pairs.filter (fun kl => kl.2 = l)).image Prod.fst ⊆
        (Finset.Icc 1 X).filter (fun k : ℕ => (H : ℤ) ∣ (a : ℤ) * l - (b : ℤ) * k) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨kl, hkl, rfl⟩
      rcases Finset.mem_filter.mp hkl with ⟨hklP, hl⟩
      rcases Finset.mem_filter.mp hklP with ⟨hmem, hd, _⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, ?_⟩
      rw [← hl]
      have : (a : ℤ) * (kl.2 : ℤ) - (b : ℤ) * (kl.1 : ℤ) =
          -((b : ℤ) * (kl.1 : ℤ) - (a : ℤ) * (kl.2 : ℤ)) := by ring
      rw [this]; exact (dvd_neg).mpr hd
    have hinj : Set.InjOn Prod.fst ((Pairs.filter (fun kl => kl.2 = l)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hs
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact Prod.ext hs (h1.trans h2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans
      (card_congr_class_le_four (by omega) hXH hbH)
  have hlogX : Real.log (max (X : ℝ) 1) ≤ Real.log (max (4 * (H : ℝ)) 1) :=
    Real.log_le_log (by positivity) (max_le_max_right 1 hXH_r)
  have hnnX : 0 ≤ Real.log (max (X : ℝ) 1) + 1 := by
    linarith [Real.log_nonneg (le_max_right (X : ℝ) 1)]
  have hsum1 : ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2 ≤
      4 * ((X : ℝ) * (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4) := by
    have hmaps : ∀ kl ∈ Pairs, kl.1 ∈ Finset.Icc 1 X := fun kl hkl =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1
    have h1 := sum_comp_le_of_fiber Pairs (Finset.Icc 1 X) Prod.fst hmaps 4 hfib1
      (fun k => (k.divisors.card : ℝ) ^ 2) (fun _ => sq_nonneg _)
    refine h1.trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ((sum_tau_sq_le X).trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnnX (by linarith) 4) (Nat.cast_nonneg X)
  have hsum2 : ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2 ≤
      4 * (((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) *
        (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4) := by
    have hmaps : ∀ kl ∈ Pairs, kl.2 / p ∈ Finset.Icc 1 (X / p) := fun kl hkl => by
      have hlI := (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2
      have hpd := (Finset.mem_filter.mp hkl).2.2
      have hl1 : 1 ≤ kl.2 := (Finset.mem_Icc.mp hlI).1
      have hlX : kl.2 ≤ X := (Finset.mem_Icc.mp hlI).2
      have hu1 : 1 ≤ kl.2 / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp
      exact Finset.mem_Icc.mpr ⟨hu1, Nat.div_le_div_right hlX⟩
    have hfibp : ∀ u ∈ Finset.Icc 1 (X / p),
        (Pairs.filter (fun kl => kl.2 / p = u)).card ≤ 4 := by
      intro u _
      have hsub : Pairs.filter (fun kl => kl.2 / p = u) ⊆ Pairs.filter (fun kl => kl.2 = p * u) := by
        intro kl hkl
        rcases Finset.mem_filter.mp hkl with ⟨hklP, hu⟩
        refine Finset.mem_filter.mpr ⟨hklP, ?_⟩
        have hpd := (Finset.mem_filter.mp hklP).2.2
        rw [← hu]; exact (Nat.mul_div_cancel' hpd).symm
      refine (Finset.card_le_card hsub).trans ?_
      by_cases hpu : p * u ∈ Finset.Icc 1 X
      · exact hfib2 (p * u) hpu
      · have : Pairs.filter (fun kl => kl.2 = p * u) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun kl hkl heq => hpu ?_
          rw [← heq]; exact (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2
        rw [this]; simp
    have hXp_le : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
      exact_mod_cast Nat.div_mul_le_self X p
    have hlogXp : Real.log (max ((X / p : ℕ) : ℝ) 1) ≤ Real.log (max (4 * (H : ℝ)) 1) :=
      Real.log_le_log (by positivity)
        (max_le_max_right 1 (le_trans (by exact_mod_cast Nat.div_le_self X p) hXH_r))
    have hnnXp : 0 ≤ Real.log (max ((X / p : ℕ) : ℝ) 1) + 1 := by
      linarith [Real.log_nonneg (le_max_right ((X / p : ℕ) : ℝ) 1)]
    calc
      ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2
          ≤ ∑ kl ∈ Pairs, ((p.divisors.card : ℝ) ^ 2) * (((kl.2 / p).divisors.card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun kl hkl => ?_
            have hpd := (Finset.mem_filter.mp hkl).2.2
            have hmul : kl.2.divisors.card ≤ p.divisors.card * (kl.2 / p).divisors.card := by
              conv_lhs => rw [← Nat.mul_div_cancel' hpd]
              exact card_divisors_mul_le p (kl.2 / p)
            have hmulr : (kl.2.divisors.card : ℝ) ≤
                (p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ) := by
              exact_mod_cast hmul
            calc (kl.2.divisors.card : ℝ) ^ 2
                ≤ ((p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hmulr 2
              _ = (p.divisors.card : ℝ) ^ 2 * ((kl.2 / p).divisors.card : ℝ) ^ 2 := mul_pow _ _ 2
      _ = (p.divisors.card : ℝ) ^ 2 * ∑ kl ∈ Pairs, ((kl.2 / p).divisors.card : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ (p.divisors.card : ℝ) ^ 2 *
            ((4 : ℕ) * ∑ u ∈ Finset.Icc 1 (X / p), (u.divisors.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (sum_comp_le_of_fiber Pairs (Finset.Icc 1 (X / p)) (fun kl => kl.2 / p) hmaps 4
                hfibp (fun u => (u.divisors.card : ℝ) ^ 2) (fun _ => sq_nonneg _)) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 *
            ((4 : ℕ) * (((X / p : ℕ) : ℝ) * (Real.log (max ((X / p : ℕ) : ℝ) 1) + 1) ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_tau_sq_le (X / p)) (by positivity)) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 *
            ((4 : ℕ) * (((X : ℝ) / (p : ℝ)) * (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul hXp_le (pow_le_pow_left₀ hnnXp (by linarith) 4)
                (pow_nonneg hnnXp 4) (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg p)))
              (by positivity)) (sq_nonneg _)
      _ = 4 * (((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) *
            (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4) := by push_cast; ring
  have hlogH_nn : 0 ≤ Real.log (max (4 * (H : ℝ)) 1) + 1 := by
    linarith [Real.log_nonneg (le_max_right (4 * (H : ℝ)) 1)]
  set B_rhs : ℝ := 4 * ((X : ℝ) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
    (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)
  have hB_nn : 0 ≤ B_rhs := by positivity
  have hsq_bd :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤ B_rhs ^ 2 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    calc
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2
          ≤ (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
              (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) := hcs
      _ ≤ (4 * ((X : ℝ) * (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)) *
            (4 * (((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) *
              (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)) :=
            mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = B_rhs ^ 2 := by
            simp only [B_rhs, mul_pow, div_pow, hsqrt_sq]; ring
  have hsqrt_out :
      ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) ≤ B_rhs := by
    have hsum_nn : 0 ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hsq_bd, hB_nn, hsum_nn]
  have hfac_nn : 0 ≤ (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
      (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4 := by positivity
  calc
    _ ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := hcard_le_pairs
    _ ≤ B_rhs := hsqrt_out
    _ = 4 * ((X : ℝ) * ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)) := by
          simp only [B_rhs]; ring
    _ ≤ 4 * ((4 * ((M : ℝ) * (N₀ : ℝ))) *
          ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_le hfac_nn) (by norm_num)
    _ = 16 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (max (4 * (H : ℝ)) 1) + 1) ^ 4 := by ring


open Classical in
/-- The cofactor bound of Lemma 3.2 over the cofactors of both signs `q ∈ [-4H, 4H]`, from
`cofactor_sq_sum_le` at the shifted target `H' = H + 4aH`. -/
lemma cofactor_sq_sum_le_pm {H M N₀ M₁ M₂ N₁ N₂ a : ℕ}
    (hH : 4 ≤ H) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ ≤ 4 * H)
    (ha : 1 ≤ a) (haH : a ≤ H) (hcopH : Nat.Coprime a H) (ha_sq : a * a ≤ M) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)),
      (((I_M ×ˢ I_N).filter (fun p => (H : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) = (a : ℤ) * q)).card : ℝ) ^ 2 ≤
        64 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
  intro I_M I_N
  have h4a : 4 * H ≤ 4 * H * a := Nat.le_mul_of_pos_right _ ha
  set H' : ℕ := H + 4 * H * a with hH'
  have hH'4 : 4 ≤ H' := by omega
  have hMN' : M₂ * N₂ < H' := by
    have : 4 * H < H' := by
      have : H ≤ 4 * H * a - 3 * H := by
        have : 4 * H ≤ 4 * H * a := Nat.le_mul_of_pos_right _ ha
        omega
      omega
    omega
  have hcop' : Nat.Coprime a H' := by
    rw [hH']; exact (Nat.coprime_add_mul_right_right a H (4 * H)).mpr hcopH
  have hbase := cofactor_sq_sum_le hH'4 hM hN₀ hM1 hM12 hM2 hN01 hN12 hN2 hMN' ha hcop' ha_sq
  simp only at hbase
  -- the cofactor sets agree after the shift `q' = q + 4H`
  let Nq : ℤ → ℕ := fun q =>
    ((I_M ×ˢ I_N).filter (fun p => (H : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) = (a : ℤ) * q)).card
  let Nq' : ℕ → ℕ := fun q' => ((I_M ×ˢ I_N).filter (fun p => H' - p.1 * p.2 = a * q')).card
  have hprod_le : ∀ p ∈ I_M ×ˢ I_N, p.1 * p.2 ≤ 4 * H := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact (Nat.mul_le_mul (Finset.mem_Ioc.mp h1).2 (Finset.mem_Ioc.mp h2).2).trans hMN
  have hshift : ∀ q : ℤ, 1 ≤ q + 4 * (H : ℤ) → Nq q = Nq' (q + 4 * (H : ℤ)).toNat := by
    intro q hq
    dsimp only [Nq, Nq']
    congr 1
    refine Finset.filter_congr fun p hp => ?_
    have hle := hprod_le p hp
    have hle' : p.1 * p.2 ≤ H' := by omega
    have hcast : ((q + 4 * (H : ℤ)).toNat : ℤ) = q + 4 * (H : ℤ) := Int.toNat_of_nonneg (by omega)
    constructor
    · intro h
      have : ((H' - p.1 * p.2 : ℕ) : ℤ) = ((a * (q + 4 * (H : ℤ)).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle', Nat.cast_mul, Nat.cast_mul, hcast, hH']
        push_cast
        linear_combination h
      exact_mod_cast this
    · intro h
      have h' : ((H' - p.1 * p.2 : ℕ) : ℤ) = ((a * (q + 4 * (H : ℤ)).toNat : ℕ) : ℤ) := by
        rw [h]
      rw [Nat.cast_sub hle', Nat.cast_mul, Nat.cast_mul, hcast, hH'] at h'
      push_cast at h'
      linear_combination h'
  have hzero : ∀ q : ℤ, q + 4 * (H : ℤ) < 1 → Nq q = 0 := by
    intro q hq
    dsimp only [Nq]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p hp heq => ?_)
    have hle := hprod_le p hp
    have hle_z : ((p.1 : ℤ) * (p.2 : ℤ)) ≤ 4 * (H : ℤ) := by exact_mod_cast hle
    have ha_z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hq' : q ≤ -(4 * (H : ℤ)) := by omega
    nlinarith
  have hrange : ∀ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), 1 ≤ q + 4 * (H : ℤ) →
      Nq q ≠ 0 → (q + 4 * (H : ℤ)).toNat ∈ Finset.Icc 1 H' := by
    intro q _ hq1 hne
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rcases Finset.mem_filter.mp hp with ⟨hpI, heq⟩
    rcases Finset.mem_product.mp hpI with ⟨h1, h2⟩
    have hp1 : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp h1).1; omega
    have hp2 : 1 ≤ p.2 := by have := (Finset.mem_Ioc.mp h2).1; omega
    have hpos : (1 : ℤ) ≤ (p.1 : ℤ) * (p.2 : ℤ) := by
      have := Nat.mul_pos hp1 hp2; exact_mod_cast this
    have ha_z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hqH : q ≤ (H : ℤ) := by nlinarith
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have : q + 4 * (H : ℤ) ≤ (H' : ℤ) := by
      have h4 : (4 * (H : ℤ)) ≤ 4 * (H : ℤ) * (a : ℤ) := by nlinarith
      push_cast [hH']; linarith
    omega
  have hL : ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((Nq q : ℕ) : ℝ) ^ 2 =
      ∑ q ∈ (Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ))).filter
          (fun q => 1 ≤ q + 4 * (H : ℤ) ∧ Nq q ≠ 0), ((Nq' (q + 4 * (H : ℤ)).toNat : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : 1 ≤ q + 4 * (H : ℤ)
    · by_cases h2 : Nq q = 0
      · rw [if_neg (fun h => h.2 h2), h2]; simp
      · rw [if_pos ⟨h1, h2⟩, hshift q h1]
    · rw [if_neg (fun h => h1 h.1), hzero q (by omega)]; simp
  have hinj : Set.InjOn (fun q : ℤ => (q + 4 * (H : ℤ)).toNat)
      (((Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ))).filter
          (fun q => 1 ≤ q + 4 * (H : ℤ) ∧ Nq q ≠ 0)) : Set ℤ) := by
    intro x hx y hy hxy
    have hx1 := (Finset.mem_filter.mp hx).2.1
    have hy1 := (Finset.mem_filter.mp hy).2.1
    dsimp only at hxy
    omega
  have hsub : ((Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ))).filter
      (fun q => 1 ≤ q + 4 * (H : ℤ) ∧ Nq q ≠ 0)).image (fun q : ℤ => (q + 4 * (H : ℤ)).toNat) ⊆
      Finset.Icc 1 H' := by
    intro q' hq'
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, h1, h2⟩
    exact hrange q hqI h1 h2
  have hstep : ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((Nq q : ℕ) : ℝ) ^ 2 ≤
      ∑ q' ∈ Finset.Icc 1 H', ((Nq' q' : ℕ) : ℝ) ^ 2 := by
    rw [hL, ← Finset.sum_image (f := fun q' => ((Nq' q' : ℕ) : ℝ) ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hlog : Real.log (2 * (H' : ℝ)) + 1 ≤ 2 * (Real.log (2 * (H : ℝ)) + 1) := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH'le : (H' : ℝ) ≤ (H : ℝ) * (5 * (H : ℝ)) := by
      have : (a : ℝ) ≤ (H : ℝ) := by exact_mod_cast haH
      have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      rw [hH']; push_cast
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * (H : ℝ))]
    have h1 : Real.log (2 * (H' : ℝ)) ≤ Real.log (2 * (H : ℝ)) + Real.log (5 * (H : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [hH'le])
    have h2 : Real.log (5 * (H : ℝ)) ≤ Real.log (2 * (H : ℝ)) + 1 := by
      have : 5 * (H : ℝ) = (5 / 2) * (2 * (H : ℝ)) := by ring
      rw [this, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (5 / 2 : ℝ) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (H' : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ (H' : ℝ) := by exact_mod_cast (by omega : 1 ≤ H')
    have : (0 : ℝ) ≤ Real.log (2 * (H' : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hsq : (Real.log (2 * (H' : ℝ)) + 1) ^ 2 ≤ 4 * (Real.log (2 * (H : ℝ)) + 1) ^ 2 := by
    nlinarith [pow_le_pow_left₀ hlog_nn hlog 2]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hfinal : ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((Nq q : ℕ) : ℝ) ^ 2 ≤
      64 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
   calc ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((Nq q : ℕ) : ℝ) ^ 2
      ≤ ∑ q' ∈ Finset.Icc 1 H', ((Nq' q' : ℕ) : ℝ) ^ 2 := hstep
     _ ≤ 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H' : ℝ)) + 1) ^ 2 / (a : ℝ) := hbase
     _ ≤ 16 * (M : ℝ) * (N₀ : ℝ) * (4 * (Real.log (2 * (H : ℝ)) + 1) ^ 2) / (a : ℝ) := by
         gcongr
     _ = 64 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by ring

  simpa only [Nq] using hfinal
end KcSec10.W

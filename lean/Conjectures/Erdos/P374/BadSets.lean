import Conjectures.Erdos.P374.Thresholds

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (CANDIDATE POOL AND EXCEPTIONAL SET BOUNDS).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real Filter
open scoped BigOperators Classical

noncomputable def apool (α : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter
    (fun a : ℕ => goodA a ∧ (X : ℝ) ^ (α / 2) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ α / 2)

noncomputable def ppool (X a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter
    (fun p : ℕ => p.Prime ∧ (X : ℝ) / (10 * (a : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) / (a : ℝ))

noncomputable def cand0 (α : ℝ) (X : ℕ) : Finset ℕ :=
  ((apool α X).sigma (ppool X)).image (fun ap => ap.1 * ap.2)

noncomputable def badSmooth (α : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n : ℕ => (X : ℝ) / 10 < (n : ℝ) ∧
    ∀ p ∈ (sqfreePart (n - 1)).primeFactors, (p : ℝ) ≤ (X : ℝ) ^ (5 * α))

noncomputable def bad7a (α : ℝ) (X : ℕ) : Finset ℕ :=
  (cand0 α X).filter (fun n : ℕ =>
    ∀ q : ℕ, q.Prime → ¬((n : ℝ) - (Real.log (X : ℝ)) ^ 3 < (q : ℝ) ∧ (q : ℝ) ≤ (n : ℝ)))

noncomputable def badPL (α : ℝ) (X a t : ℕ) : Finset ℕ :=
  let H₂ : ℕ := ⌊(X : ℝ) ^ (3 * α)⌋₊
  let h₂ : ℝ := (H₂ : ℝ) / 3
  (ppool X a).filter (fun p : ℕ =>
    ∀ y ∈ Set.Ico (((t * p : ℕ) : ℝ) - (H₂ : ℝ) / 2)
      (((t * p : ℕ) : ℝ) - (H₂ : ℝ) / 2 + (t : ℝ)),
      Chebyshev.theta (y + h₂) - Chebyshev.theta y < h₂ / 4)

noncomputable def badPR (α : ℝ) (X a t : ℕ) : Finset ℕ :=
  let H₂ : ℕ := ⌊(X : ℝ) ^ (3 * α)⌋₊
  let h₂ : ℝ := (H₂ : ℝ) / 3
  (ppool X a).filter (fun p : ℕ =>
    ∀ y ∈ Set.Ico (((t * p : ℕ) : ℝ)) (((t * p : ℕ) : ℝ) + (t : ℝ)),
      Chebyshev.theta (y + h₂) - Chebyshev.theta y < h₂ / 4)

noncomputable def bad7b (α : ℝ) (X : ℕ) : Finset ℕ :=
  (apool α X).biUnion (fun a => (Finset.Ico 1 a).biUnion (fun t =>
    (badPL α X a t ∪ badPR α X a t).image (fun p => a * p)))

noncomputable def mset (X a t ℓ₂ j c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m : ℕ =>
    ℓ₂ < m ∧ IsSquare (a * t * c.factorial * ((Finset.range ℓ₂).erase j).prod (fun i => m - i)))

noncomputable def bad9 (α : ℝ) (X : ℕ) : Finset ℕ :=
  let Sa := Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊
  let St := Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊
  let Sℓ := Finset.Icc 2 ⌊(X : ℝ) ^ (3 * α)⌋₊
  let Sj := Finset.range ⌊(X : ℝ) ^ (3 * α)⌋₊
  let Sc := Finset.range (⌊(X : ℝ) ^ (4 * α)⌋₊ + 1)
  Sa.biUnion fun a => St.biUnion fun t => Sℓ.biUnion fun ℓ₂ =>
    Sj.biUnion fun j => Sc.biUnion fun c =>
      if j < ℓ₂ then (mset X a t ℓ₂ j c).image (fun m => a * ((m - j) / t)) else ∅

lemma pair_props {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X)
    {a p : ℕ} (ha : a ∈ apool α X) (hp : p ∈ ppool X a) :
    2 ≤ a ∧ goodA a ∧ p.Prime ∧
    (X : ℝ) ^ (1 - α) / 5 < (p : ℝ) ∧
    a + 1 < p ∧ p + 1 < a * p ∧
    (X : ℝ) / 10 < ((a * p : ℕ) : ℝ) ∧ a * p ≤ X ∧
    (a * p).factorization p = 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  rw [apool, Finset.mem_filter] at ha
  rw [ppool, Finset.mem_filter] at hp
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha.1).1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := (le_max_left 2 (Z₀ : ℝ)).trans (hb.hZ0_le.trans ha.2.2.1)
    exact_mod_cast this
  have hp_gt : (X : ℝ) ^ (1 - α) / 5 < (p : ℝ) := by
    have hdiv : (X : ℝ) ^ (1 - α) / 5 ≤ (X : ℝ) / (10 * (a : ℝ)) := by
      have hsp : (X : ℝ) ^ (1 - α) * (X : ℝ) ^ α = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; ring_nf; norm_num
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [ha.2.2.2, hsp, Real.rpow_nonneg hXpos.le (1 - α)]
    linarith only [hdiv, hp.2.2.1]
  have hap_lt : a + 1 < p := by
    have : ((a + 1 : ℕ) : ℝ) < (p : ℝ) := by
      push_cast; linarith only [ha.2.2.2, hb.h10_ap, hp_gt]
    exact_mod_cast this
  have hpn_lt : p + 1 < a * p := by nlinarith only [ha2, hp.2.1.two_le]
  have hn_gt : (X : ℝ) / 10 < ((a * p : ℕ) : ℝ) := by
    push_cast
    have h := (div_lt_iff₀ (show (0 : ℝ) < 10 * (a : ℝ) by positivity)).mp hp.2.2.1
    linarith only [h]
  have hn_le : a * p ≤ X := by
    have h := (le_div_iff₀ ha_pos).mp hp.2.2.2
    exact_mod_cast (show (a : ℝ) * (p : ℝ) ≤ (X : ℝ) by linarith only [h])
  have hndvd : ¬ p ∣ a := fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hvp : (a * p).factorization p = 1 := by
    rw [Nat.factorization_mul (by omega) hp.2.1.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, hp.2.1.factorization_self, zero_add]
  exact ⟨ha2, ha.2.1, hp.2.1, hp_gt, hap_lt, hpn_lt, hn_gt, hn_le, hvp⟩

lemma pair_inj {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    Set.InjOn (fun ap : (_ : ℕ) × ℕ => ap.1 * ap.2)
      (((apool α X).sigma (ppool X)) : Set ((_ : ℕ) × ℕ)) := by
  intro ⟨a₁, p₁⟩ h₁ ⟨a₂, p₂⟩ h₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_sigma] at h₁ h₂
  have hp₁ := pair_props hb h₁.1 h₁.2
  have hp₂ := pair_props hb h₂.1 h₂.2
  have ha₂_le : (a₂ : ℝ) ≤ (X : ℝ) ^ α / 2 := by
    have := h₂.1; rw [apool, Finset.mem_filter] at this; exact this.2.2.2
  have hdvd : p₁ ∣ a₂ * p₂ := ⟨a₁, by linarith only [heq]⟩
  rcases hp₁.2.2.1.dvd_mul.mp hdvd with hda | hdp
  · exfalso
    have ha₂_pos : 0 < a₂ := by have := hp₂.1; dsimp only at this; omega
    have h1 : (p₁ : ℝ) ≤ (a₂ : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd ha₂_pos hda)
    linarith only [hp₁.2.2.2.1, ha₂_le, hb.h10_ap, h1]
  · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁.2.2.1 hp₂.2.2.1).mp hdp
    subst p₁
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hp₁.2.2.1.pos heq
    subst a₁
    rfl

lemma cand0_card_lower {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hκ_pos : 0 < κ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200) (hX_pi100 : 100 ≤ X_pi)
    (hpi : ∀ y : ℝ, (X_pi : ℝ) ≤ y →
      y / (2 * Real.log y) ≤
        (((Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ y / 10 < (p : ℝ))).card : ℝ))
    (hR_dens : ∀ Z : ℕ, Z₀ ≤ Z →
      κ * (Z : ℝ) ≤ (((Finset.Icc 1 Z).filter goodA).card : ℝ))
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    (κ * α / 8) * (X : ℝ) ≤ ((cand0 α X).card : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have := hb.hX20; exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
  have hcard_eq : ((cand0 α X).card : ℝ) = ∑ a ∈ apool α X, ((ppool X a).card : ℝ) := by
    rw [cand0, Finset.card_image_of_injOn (pair_inj hb), Finset.card_sigma, Nat.cast_sum]
  have hP_lb : ∀ a ∈ apool α X,
      (X : ℝ) / (2 * (a : ℝ) * Real.log (X : ℝ)) ≤ ((ppool X a).card : ℝ) := by
    intro a ha
    rw [apool, Finset.mem_filter] at ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha.1).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hy_ge : (X_pi : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have hsp : (X : ℝ) ^ (1 - α) * (X : ℝ) ^ α = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; ring_nf; norm_num
      nlinarith only [ha.2.2.2, hb.hpi_b, hsp, Real.rpow_nonneg hXpos.le α]
    have hcnt := hpi ((X : ℝ) / (a : ℝ)) hy_ge
    have hcard_p : (((Finset.Icc 1 ⌊(X : ℝ) / (a : ℝ)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (X : ℝ) / (a : ℝ) / 10 < (p : ℝ))).card : ℝ) ≤
        ((ppool X a).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [ppool, Finset.mem_filter, Finset.mem_Icc]
      have hhi : (p : ℝ) ≤ (X : ℝ) / (a : ℝ) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hp.1).2
      have hpX : (p : ℝ) ≤ (X : ℝ) := hhi.trans (div_le_self hXpos.le (by exact_mod_cast ha1))
      exact ⟨⟨(Finset.mem_Icc.mp hp.1).1, by exact_mod_cast hpX⟩, hp.2.1,
        by linarith only [hp.2.2, show (X : ℝ) / (a : ℝ) / 10 = (X : ℝ) / (10 * (a : ℝ)) by ring],
        hhi⟩
    have hlog_le : Real.log ((X : ℝ) / (a : ℝ)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (div_le_self hXpos.le (by exact_mod_cast ha1))
    have hlog_ya_pos : 0 < Real.log ((X : ℝ) / (a : ℝ)) :=
      Real.log_pos (by have : (100 : ℝ) ≤ (X_pi : ℝ) := by exact_mod_cast hX_pi100
                       linarith only [this, hy_ge])
    calc (X : ℝ) / (2 * (a : ℝ) * Real.log (X : ℝ))
        = ((X : ℝ) / (a : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      _ ≤ ((X : ℝ) / (a : ℝ)) / (2 * Real.log ((X : ℝ) / (a : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hlog_le])
      _ ≤ _ := hcnt.trans hcard_p
  have hsum_inv_a : (κ * α / 4) * Real.log (X : ℝ) ≤ ∑ a ∈ apool α X, (1 : ℝ) / (a : ℝ) := by
    let M₁ : ℕ := Nat.ceil ((X : ℝ) ^ (α / 2)) - 1
    let M₂ : ℕ := ⌊(X : ℝ) ^ α / 2⌋₊
    have hceil_ge2 : 2 ≤ Nat.ceil ((X : ℝ) ^ (α / 2)) := by
      have h : (2 : ℝ) ≤ (Nat.ceil ((X : ℝ) ^ (α / 2)) : ℝ) :=
        (le_max_left 2 (Z₀ : ℝ)).trans (hb.hZ0_le.trans (Nat.le_ceil _))
      exact_mod_cast h
    have hM₁_succ : M₁ + 1 = Nat.ceil ((X : ℝ) ^ (α / 2)) := by dsimp only [M₁]; omega
    have hM₁_le : (M₁ : ℝ) + 2 ≤ 2 * (X : ℝ) ^ (α / 2) := by
      have hlt : (Nat.ceil ((X : ℝ) ^ (α / 2)) : ℝ) < (X : ℝ) ^ (α / 2) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hXpos.le _)
      have h1 : (2 : ℝ) ≤ (X : ℝ) ^ (α / 2) := (le_max_left _ _).trans hb.hZ0_le
      have hcast : ((M₁ + 1 : ℕ) : ℝ) = (M₁ : ℝ) + 1 := by push_cast; ring
      rw [hM₁_succ] at hcast
      linarith only [hlt, h1, hcast]
    have hM₂_gt : (X : ℝ) ^ α / 2 < (M₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM₁_lt_M₂ : M₁ + 1 ≤ M₂ := by
      apply Nat.le_floor
      rw [hM₁_succ]
      have hlt : (Nat.ceil ((X : ℝ) ^ (α / 2)) : ℝ) < (X : ℝ) ^ (α / 2) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hXpos.le _)
      linarith only [hlt, hb.h4_half]
    have hM₂_le_X : M₂ ≤ X := by
      apply Nat.floor_le_of_le
      have hXa : (X : ℝ) ^ α ≤ (X : ℝ) := by
        calc (X : ℝ) ^ α ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
          _ = (X : ℝ) := Real.rpow_one _
      linarith only [hXa, hXpos]
    let indR (k : ℕ) : ℝ := if goodA k then 1 else 0
    have hApool_eq : ∑ a ∈ apool α X, (1 : ℝ) / (a : ℝ) =
        ∑ k ∈ Finset.Icc (M₁ + 1) M₂, indR k / (k : ℝ) := by
      have hset : apool α X = (Finset.Icc (M₁ + 1) M₂).filter goodA := by
        ext a
        simp only [apool, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hg, hlo, hhi⟩
          exact ⟨⟨by rw [hM₁_succ]; exact Nat.ceil_le.mpr hlo,
            (Nat.le_floor_iff (by positivity)).mpr hhi⟩, hg⟩
        · rintro ⟨⟨hlo, hhi⟩, hg⟩
          rw [hM₁_succ] at hlo
          exact ⟨⟨by omega, hhi.trans hM₂_le_X⟩, hg,
            Nat.ceil_le.mp hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩
      rw [hset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _; dsimp only [indR]; split_ifs <;> simp
    have hS_card : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, indR j =
        (((Finset.Icc 1 k).filter goodA).card : ℝ) := fun k => by
      dsimp only [indR]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hApool_eq, abel_sum_inv indR hM₁_lt_M₂]
    have ht1_nn : 0 ≤ (∑ j ∈ Finset.Icc 1 M₂, indR j) / (M₂ : ℝ) := by
      rw [hS_card]; positivity
    have ht2_le1 : (∑ j ∈ Finset.Icc 1 M₁, indR j) / ((M₁ : ℝ) + 1) ≤ 1 := by
      rw [hS_card, div_le_one (by positivity)]
      have h1 : ((Finset.Icc 1 M₁).filter goodA).card ≤ M₁ := by
        calc _ ≤ (Finset.Icc 1 M₁).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = M₁ := by rw [Nat.card_Icc]; omega
      have h1r : (((Finset.Icc 1 M₁).filter goodA).card : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    have ht3 : κ * (Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2)) ≤
        ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1),
          (∑ j ∈ Finset.Icc 1 k, indR j) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      calc κ * (Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2))
          ≤ κ * ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), (1 : ℝ) / ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (log_le_sum_inv_succ hM₁_lt_M₂) hκ_pos.le
        _ = ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), κ * (1 / ((k : ℝ) + 1)) := Finset.mul_sum ..
        _ ≤ _ := by
            apply Finset.sum_le_sum; intro k hk
            have hk_lo : M₁ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_Z0 : Z₀ ≤ k := by
              rw [hM₁_succ] at hk_lo
              have : (Z₀ : ℝ) ≤ (k : ℝ) :=
                (le_max_right 2 (Z₀ : ℝ)).trans (hb.hZ0_le.trans (Nat.ceil_le.mp hk_lo))
              exact_mod_cast this
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [hS_card, le_div_iff₀ (mul_pos hk_pos hk1_pos)]
            have heq : κ * (1 / ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) = κ * (k : ℝ) := by
              field_simp [hk1_pos.ne']
            rw [heq]
            exact hR_dens k hk_Z0
    have hlog_diff : (α / 2) * Real.log (X : ℝ) - Real.log 4 ≤
        Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2) := by
      have h1 := Real.log_le_log (by positivity : 0 < (X : ℝ) ^ α / 2) hM₂_gt.le
      have h2 := Real.log_le_log (by positivity : 0 < (M₁ : ℝ) + 2) hM₁_le
      rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' (by norm_num),
        Real.log_rpow hXpos] at h1
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hXpos _).ne',
        Real.log_rpow hXpos] at h2
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith only [h1, h2, hl4]
    have hka_log : κ * Real.log 4 + 1 ≤ (κ * α / 4) * Real.log (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hb.hlog_kap (show 0 ≤ κ * α / 4 by positivity)
      have heq : (κ * α / 4) * (4 * (Real.log 4 + 1 / κ) / α) = κ * Real.log 4 + 1 := by
        field_simp [hκ_pos.ne', hα_pos.ne']
      linarith only [h, heq]
    nlinarith only [ht1_nn, ht2_le1, ht3, hlog_diff, hka_log, hκ_pos]
  rw [hcard_eq]
  calc (κ * α / 8) * (X : ℝ)
      = ((X : ℝ) / (2 * Real.log (X : ℝ))) * ((κ * α / 4) * Real.log (X : ℝ)) := by
          field_simp [hlogX_pos.ne']; ring
    _ ≤ ((X : ℝ) / (2 * Real.log (X : ℝ))) * ∑ a ∈ apool α X, (1 : ℝ) / (a : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_inv_a (by positivity)
    _ = ∑ a ∈ apool α X, (X : ℝ) / (2 * (a : ℝ) * Real.log (X : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ ≤ ∑ a ∈ apool α X, ((ppool X a).card : ℝ) := Finset.sum_le_sum hP_lb

lemma badSmooth_card_upper {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (hα_rankin : (20 * Real.exp 10) * Real.exp (-1 / (10 * α)) ≤ κ * α / 100)
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    ((badSmooth α X).card : ℝ) ≤ (κ * α / 50) * (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have h1 : (20 * Real.exp 10) * Real.exp (-1 / (10 * α)) * (X : ℝ) ≤ (κ * α / 100) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right hα_rankin hXpos.le
  have htail : (20 * Real.exp 10) * Real.exp (-1 / (10 * α)) * (X : ℝ) +
      2 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (κ * α / 50) * (X : ℝ) := by
    linarith only [h1, hb.hrank_tail]
  rw [badSmooth]
  refine le_trans ?_ htail
  convert @rankin_smooth_bound α hα_pos hα_le X hb.hX20 hb.h3_5a _ using 1
  congr 1; exact congrArg Finset.card (Finset.filter_congr_decidable ..)

lemma bad7a_card_upper (hRH : RiemannHypothesis) {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    ((bad7a α X).card : ℝ) ≤ (κ * α / 100) * (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  let h₁ : ℝ := (Real.log (X : ℝ)) ^ 3 / 2
  have hh1_lo : (Real.log (2 * (X : ℝ))) ^ 2 ≤ h₁ := by
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hXpos.ne']; linarith only [Real.log_two_lt_d9, hb.hlog8]
    have hnn : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by have : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hb.hX20
                          linarith only [this])
    have hsq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hlog2X 2
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    dsimp only [h₁]
    nlinarith only [hsq, hb.hlog8, sq_nonneg (Real.log (X : ℝ))]
  have h1_le_h1 : 1 ≤ h₁ := by
    dsimp only [h₁]; nlinarith only [hb.hlog8, sq_nonneg (Real.log (X : ℝ))]
  have hbd := disjoint_Ico_card_bound hRH (bad7a α X) (fun n => (n : ℝ) - 1 - h₁)
    (w := 1) (A := (X : ℝ) / 20) (B := 2 * (X : ℝ)) (h := h₁)
    (by norm_num) hb.hX20_big (by linarith only [hXpos]) hh1_lo
    (by dsimp only [h₁]; linarith only [hb.hlog3_hi, show 0 ≤ (Real.log (X : ℝ)) ^ 3 by positivity])
    (by
      intro n hn
      rw [bad7a, Finset.mem_filter] at hn
      rcases Finset.mem_image.mp hn.1 with ⟨⟨a, p⟩, hap, rfl⟩
      rw [Finset.mem_sigma] at hap
      have hpr := pair_props hb hap.1 hap.2
      have hle_X : ((a * p : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hpr.2.2.2.2.2.2.2.1
      have hgt_X10 : (X : ℝ) / 10 < ((a * p : ℕ) : ℝ) := hpr.2.2.2.2.2.2.1
      dsimp only [h₁] at *
      constructor <;> linarith only [hgt_X10, hle_X, hb.hlog3_hi, hb.hX20_big, h1_le_h1])
    (by
      intro n₁ _ n₂ _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · left; have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast h
        linarith only [this]
      · right; have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast h
        linarith only [this])
    (by
      intro n hn y hy
      rw [bad7a, Finset.mem_filter] at hn
      have hpf := hn.2
      rcases Finset.mem_image.mp hn.1 with ⟨⟨a, p⟩, hap, rfl⟩
      rw [Finset.mem_sigma] at hap
      have hpr := pair_props hb hap.1 hap.2
      have hy0 : 0 ≤ y := by
        dsimp only [h₁] at *
        linarith only [hy.1, hpr.2.2.2.2.2.2.1, hb.hlog3_hi, hb.hX20_big]
      have hth0 : Chebyshev.theta (y + h₁) - Chebyshev.theta y = 0 := by
        rw [theta_eq_sum_ite, theta_eq_sum_ite]
        have hfl : ⌊y⌋₊ ≤ ⌊y + h₁⌋₊ := Nat.floor_mono (by linarith only [h1_le_h1])
        have hsp : Finset.Ioc 0 ⌊y + h₁⌋₊ = Finset.Ioc 0 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊y + h₁⌋₊ := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Ioc 0 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊y + h₁⌋₊) := by
          rw [Finset.disjoint_left]; intro k k1 k2; simp only [Finset.mem_Ioc] at k1 k2; omega
        rw [hsp, Finset.sum_union hdj, add_sub_cancel_left]
        apply Finset.sum_eq_zero; intro q hq
        have hqm := Finset.mem_Ioc.mp hq
        have hqlo : y < (q : ℝ) := (Nat.floor_lt hy0).mp hqm.1
        have hqhi : (q : ℝ) ≤ y + h₁ := (Nat.le_floor_iff (by linarith only [hy0, h1_le_h1])).mp hqm.2
        have hnotp : ¬ q.Prime := fun hp => hpf q hp
          ⟨by dsimp only [h₁] at *; linarith only [hy.1, hqlo, h1_le_h1],
           by linarith only [hy.2, hqhi]⟩
        simp [hnotp]
      rw [hth0]; linarith only [h1_le_h1])
  rw [mul_one] at hbd
  exact hbd.trans hb.h7a_err

lemma bad7b_card_upper (hRH : RiemannHypothesis) {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    ((bad7b α X).card : ℝ) ≤ (κ * α / 100) * (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have := hb.hX20; exact_mod_cast (by omega : 1 ≤ X)
  let H₂ : ℕ := ⌊(X : ℝ) ^ (3 * α)⌋₊
  have hH₂_lo : (X : ℝ) ^ (3 * α) / 2 ≤ (H₂ : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ (3 * α)); linarith only [this, hb.h2_3a]
  have hH₂_hi : (H₂ : ℝ) ≤ (X : ℝ) ^ (3 * α) := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  let h₂ : ℝ := (H₂ : ℝ) / 3
  have hh₂_lo_r : (X : ℝ) ^ (3 * α) / 6 ≤ h₂ := by dsimp only [h₂]; linarith only [hH₂_lo]
  have hh₂_pos : 0 < h₂ := by linarith only [hh₂_lo_r, Real.rpow_pos_of_pos hXpos (3 * α)]
  let Mval : ℝ := 256 * Real.sqrt (2 * (X : ℝ)) +
    640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / h₂
  have hMval_le : Mval ≤ 256 * Real.sqrt (2 * (X : ℝ)) +
      640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6) := by
    dsimp only [Mval]; gcongr
  have hMval_nn : 0 ≤ Mval := by dsimp only [Mval]; positivity
  have hXa_le_X : (X : ℝ) ^ α ≤ (X : ℝ) := by
    calc _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
      _ = (X : ℝ) := Real.rpow_one _
  have hA_le_B : (X : ℝ) ^ (1 - α) / 20 ≤ 2 * (X : ℝ) := by
    have : (X : ℝ) ^ (1 - α) ≤ (X : ℝ) := by
      calc _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_pos])
        _ = (X : ℝ) := Real.rpow_one _
    linarith only [this, hXpos]
  have hh₂_log : (Real.log (2 * (X : ℝ))) ^ 2 ≤ h₂ := by linarith only [hb.hl2_3a, hh₂_lo_r, sq_nonneg (Real.log (2 * (X : ℝ)))]
  have hh₂_hi : h₂ ≤ (X : ℝ) ^ (1 - α) / 20 / 10000000000000 := by
    dsimp only [h₂]; linarith only [hH₂_hi, hb.h3a_hi]
  have hL_bd : ∀ a ∈ apool α X, ∀ t ∈ Finset.Ico 1 a,
      ((badPL α X a t).card : ℝ) ≤ Mval / (t : ℝ) := by
    intro a ha t ht
    have htm := Finset.mem_Ico.mp ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ ht_pos]
    exact disjoint_Ico_card_bound hRH (badPL α X a t)
      (fun p => ((t * p : ℕ) : ℝ) - (H₂ : ℝ) / 2)
      (w := (t : ℝ)) (A := (X : ℝ) ^ (1 - α) / 20) (B := 2 * (X : ℝ)) (h := h₂)
      ht_pos hb.hA7b_big hA_le_B hh₂_log hh₂_hi
      (by
        intro p hp
        rw [badPL, Finset.mem_filter] at hp
        have hpr := pair_props hb ha hp.1
        have htp_ge : (p : ℝ) ≤ ((t * p : ℕ) : ℝ) := by
          push_cast; nlinarith only [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast htm.1,
            Nat.cast_nonneg (α := ℝ) p]
        have htp_le : ((t * p : ℕ) : ℝ) ≤ (X : ℝ) :=
          Nat.cast_le.mpr ((Nat.mul_le_mul_right p htm.2.le).trans hpr.2.2.2.2.2.2.2.1)
        have ha_le : (a : ℝ) ≤ (X : ℝ) ^ α / 2 := by
          have := ha; rw [apool, Finset.mem_filter] at this; exact this.2.2.2
        have ht_le_X : (t : ℝ) ≤ (X : ℝ) := by
          have : (t : ℝ) ≤ (a : ℝ) := by exact_mod_cast htm.2.le
          linarith only [this, ha_le, hXa_le_X, hXpos]
        constructor <;> linarith only [hpr.2.2.2.1, htp_ge, htp_le, ht_le_X, hH₂_hi, hb.h3a_hi,
          hb.hA7b_big, Nat.cast_nonneg (α := ℝ) H₂])
      (by
        intro p₁ _ p₂ _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · left; push_cast
          have : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast h
          nlinarith only [this, ht_pos]
        · right; push_cast
          have : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast h
          nlinarith only [this, ht_pos])
      (fun p hp => by rw [badPL, Finset.mem_filter] at hp; exact hp.2)
  have hR_bd : ∀ a ∈ apool α X, ∀ t ∈ Finset.Ico 1 a,
      ((badPR α X a t).card : ℝ) ≤ Mval / (t : ℝ) := by
    intro a ha t ht
    have htm := Finset.mem_Ico.mp ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ ht_pos]
    exact disjoint_Ico_card_bound hRH (badPR α X a t)
      (fun p => ((t * p : ℕ) : ℝ))
      (w := (t : ℝ)) (A := (X : ℝ) ^ (1 - α) / 20) (B := 2 * (X : ℝ)) (h := h₂)
      ht_pos hb.hA7b_big hA_le_B hh₂_log hh₂_hi
      (by
        intro p hp
        rw [badPR, Finset.mem_filter] at hp
        have hpr := pair_props hb ha hp.1
        have htp_ge : (p : ℝ) ≤ ((t * p : ℕ) : ℝ) := by
          push_cast; nlinarith only [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast htm.1,
            Nat.cast_nonneg (α := ℝ) p]
        have htp_le : ((t * p : ℕ) : ℝ) ≤ (X : ℝ) :=
          Nat.cast_le.mpr ((Nat.mul_le_mul_right p htm.2.le).trans hpr.2.2.2.2.2.2.2.1)
        have ha_le : (a : ℝ) ≤ (X : ℝ) ^ α / 2 := by
          have := ha; rw [apool, Finset.mem_filter] at this; exact this.2.2.2
        have ht_le_X : (t : ℝ) ≤ (X : ℝ) := by
          have : (t : ℝ) ≤ (a : ℝ) := by exact_mod_cast htm.2.le
          linarith only [this, ha_le, hXa_le_X, hXpos]
        constructor <;> linarith only [hpr.2.2.2.1, htp_ge, htp_le, ht_le_X, hb.hA7b_big])
      (by
        intro p₁ _ p₂ _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · left; push_cast
          have : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast h
          nlinarith only [this, ht_pos]
        · right; push_cast
          have : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast h
          nlinarith only [this, ht_pos])
      (fun p hp => by rw [badPR, Finset.mem_filter] at hp; exact hp.2)
  have hcard_u : ((bad7b α X).card : ℝ) ≤
      ∑ a ∈ apool α X, ∑ t ∈ Finset.Ico 1 a, (2 * Mval * (1 / (t : ℝ))) := by
    have hnat : (bad7b α X).card ≤ ∑ a ∈ apool α X, ∑ t ∈ Finset.Ico 1 a,
        ((badPL α X a t).card + (badPR α X a t).card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
          Finset.card_image_le.trans (Finset.card_union_le _ _)))
    calc ((bad7b α X).card : ℝ)
        ≤ ∑ a ∈ apool α X, ∑ t ∈ Finset.Ico 1 a,
            (((badPL α X a t).card : ℝ) + ((badPR α X a t).card : ℝ)) := by exact_mod_cast hnat
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro a ha
          apply Finset.sum_le_sum; intro t ht
          have h1 := hL_bd a ha t ht
          have h2 := hR_bd a ha t ht
          linarith only [h1, h2, show 2 * Mval * (1 / (t : ℝ)) = Mval / (t : ℝ) + Mval / (t : ℝ) by ring]
  have hharm : ∀ a ∈ apool α X,
      ∑ t ∈ Finset.Ico 1 a, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    intro a ha
    rw [apool, Finset.mem_filter] at ha
    have haX : a ≤ X := (Finset.mem_Icc.mp ha.1).2
    have ha2 : 2 ≤ a := by
      have : (2 : ℝ) ≤ (a : ℝ) := (le_max_left 2 (Z₀ : ℝ)).trans (hb.hZ0_le.trans ha.2.2.1)
      exact_mod_cast this
    have hsp : Finset.Ico 1 a = insert 1 (Finset.Icc 2 (a - 1)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    have hshift : ∑ t ∈ Finset.Icc 2 (a - 1), (1 : ℝ) / (t : ℝ) =
        ∑ k ∈ Finset.Icc 1 (a - 2), (1 : ℝ) / ((k : ℝ) + 1) := by
      refine Finset.sum_nbij (fun t => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂; dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hshift]
    have hsub : ∑ k ∈ Finset.Icc 1 (a - 2), (1 : ℝ) / ((k : ℝ) + 1) ≤
        ∑ k ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((k : ℝ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ => by positivity)
    have hlog := sum_inv_succ_le_log (show 1 ≤ X by have := hb.hX20; omega)
    linarith only [hsub, hlog]
  have hApool_card : ((apool α X).card : ℝ) ≤ (X : ℝ) ^ α := by
    have hsub : apool α X ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊ := by
      intro a ha
      rw [apool, Finset.mem_filter] at ha
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha.1).1,
        Nat.le_floor (by linarith only [ha.2.2.2, Real.rpow_nonneg hXpos.le α])⟩
    have hc : (apool α X).card ≤ ⌊(X : ℝ) ^ α⌋₊ := by
      have := Finset.card_le_card hsub; rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.rpow_nonneg hXpos.le α))
  have h1l_nn : 0 ≤ 1 + Real.log (X : ℝ) := by linarith only [hb.hlog8]
  calc ((bad7b α X).card : ℝ)
      ≤ ∑ a ∈ apool α X, ∑ t ∈ Finset.Ico 1 a, (2 * Mval * (1 / (t : ℝ))) := hcard_u
    _ = ∑ a ∈ apool α X, 2 * Mval * ∑ t ∈ Finset.Ico 1 a, (1 : ℝ) / (t : ℝ) := by
          apply Finset.sum_congr rfl; intro a _; exact (Finset.mul_sum ..).symm
    _ ≤ ∑ _a ∈ apool α X, 2 * Mval * (1 + Real.log (X : ℝ)) := by
          apply Finset.sum_le_sum; intro a ha
          exact mul_le_mul_of_nonneg_left (hharm a ha) (by positivity)
    _ = ((apool α X).card : ℝ) * (2 * Mval * (1 + Real.log (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ α * (2 * Mval * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hApool_card (by positivity)
    _ = 2 * Mval * (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) := by ring
    _ ≤ 2 * (256 * Real.sqrt (2 * (X : ℝ)) +
          640 * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 / ((X : ℝ) ^ (3 * α) / 6)) *
          (X : ℝ) ^ α * (1 + Real.log (X : ℝ)) := by gcongr
    _ ≤ (κ * α / 100) * (X : ℝ) := hb.h7b_err

/-- Gallagher + Stepanov upper bound on the `ℓ₁ = 1, 2 ≤ ℓ₂ < H₂` exceptional set. -/
theorem bad9_card_upper {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (hme : ∀ N : ℕ, X_me ≤ N →
      (75 / 100 : ℝ) * Real.log (N : ℝ) ≤
        ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ =>
          q.Prime ∧ (N : ℝ) ^ (8 / 100 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ^ (86 / 100 : ℝ)),
          Real.log (q : ℝ) / (q : ℝ))
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    ((bad9 α X).card : ℝ) ≤ (κ * α / 100) * (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have := hb.hX20; exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
  let Pr : Finset ℕ := (Finset.Icc 1 X).filter (fun q : ℕ =>
    q.Prime ∧ (X : ℝ) ^ (8 / 100 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (X : ℝ) ^ (86 / 100 : ℝ))
  let Sa := Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊
  let St := Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊
  let Sℓ := Finset.Icc 2 ⌊(X : ℝ) ^ (3 * α)⌋₊
  let Sj := Finset.range ⌊(X : ℝ) ^ (3 * α)⌋₊
  let Sc := Finset.range (⌊(X : ℝ) ^ (4 * α)⌋₊ + 1)
  have hPr_sum_ub : ∑ q ∈ Pr, Real.log (q : ℝ) ≤ 2 * (X : ℝ) ^ (86 / 100 : ℝ) := by
    have hsub : Pr ⊆ (Finset.Ioc 0 ⌊(X : ℝ) ^ (86 / 100 : ℝ)⌋₊).filter Nat.Prime := by
      intro q hq
      have hm := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm.2.1.pos,
        Nat.le_floor hm.2.2.2⟩, hm.2.1⟩
    calc ∑ q ∈ Pr, Real.log (q : ℝ)
        ≤ ∑ q ∈ (Finset.Ioc 0 ⌊(X : ℝ) ^ (86 / 100 : ℝ)⌋₊).filter Nat.Prime, Real.log (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le)
      _ = Chebyshev.theta ((X : ℝ) ^ (86 / 100 : ℝ)) := by rw [Chebyshev.theta]
      _ ≤ Real.log 4 * (X : ℝ) ^ (86 / 100 : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hXpos.le _)
      _ ≤ 2 * (X : ℝ) ^ (86 / 100 : ℝ) := by
          have hl4 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
          gcongr
  have hPr_mert : (75 / 100 : ℝ) * Real.log (X : ℝ) ≤
      ∑ q ∈ Pr, Real.log (q : ℝ) / (q : ℝ) := by
    have h := hme X hb.hXme
    convert h using 2
  have hdelta_lb : (1 / 10 : ℝ) * Real.log (X : ℝ) ≤
      (∑ q ∈ Pr, Real.log (q : ℝ) / ((66 / 100 : ℝ) * (q : ℝ))) - Real.log (X : ℝ) := by
    have hpull : ∑ q ∈ Pr, Real.log (q : ℝ) / ((66 / 100 : ℝ) * (q : ℝ)) =
        (100 / 66 : ℝ) * ∑ q ∈ Pr, Real.log (q : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    rw [hpull]
    linarith only [hPr_mert, hlogX_pos]
  have hMset_bd : ∀ a ∈ Sa, ∀ t ∈ St, ∀ ℓ₂ ∈ Sℓ, ∀ j ∈ Sj, ∀ c ∈ Sc, j < ℓ₂ →
      ((mset X a t ℓ₂ j c).card : ℝ) ≤ 20 * (X : ℝ) ^ (86 / 100 : ℝ) / Real.log (X : ℝ) := by
    intro a ha t ht ℓ₂ hℓ₂ j _ c hc hjℓ
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hℓ2 : 2 ≤ ℓ₂ := (Finset.mem_Icc.mp hℓ₂).1
    have ha_r : (a : ℝ) ≤ (X : ℝ) ^ α :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
    have ht_r : (t : ℝ) ≤ (X : ℝ) ^ α :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2).trans (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
    have hℓ_r : (ℓ₂ : ℝ) ≤ (X : ℝ) ^ (3 * α) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hℓ₂).2).trans (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
    have hc_r : (c : ℝ) ≤ (X : ℝ) ^ (4 * α) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).trans
        (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
    have hgal := gallagher_larger_sieve (mset X a t ℓ₂ j c) Pr hX1
      (by
        intro x hx y hy
        rw [mset, Finset.mem_filter] at hx hy
        have hxI := Finset.mem_Icc.mp hx.1
        have hyI := Finset.mem_Icc.mp hy.1
        have : Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ X := by omega
        exact_mod_cast this)
      (fun q hq => (Finset.mem_filter.mp hq).2.1)
      (fun q => (66 / 100 : ℝ) * (q : ℝ))
      (fun q hq => by have : 0 < q := (Finset.mem_filter.mp hq).2.1.pos; positivity)
      (by
        intro q hq
        have hqm := Finset.mem_filter.mp hq
        have hqp := hqm.2.1
        have hqlo := hqm.2.2.1
        have hq2 : q ≠ 2 := by
          intro h; rw [h] at hqlo; norm_num at hqlo; linarith only [hqlo, hb.h3_8]
        have haq : a < q := by
          have h1 : (X : ℝ) ^ α ≤ (X : ℝ) ^ (8 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
          exact_mod_cast (ha_r.trans_lt (h1.trans_lt hqlo))
        have htq : t < q := by
          have h1 : (X : ℝ) ^ α ≤ (X : ℝ) ^ (8 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
          exact_mod_cast (ht_r.trans_lt (h1.trans_lt hqlo))
        have hcq : c < q := by
          have h1 : (X : ℝ) ^ (4 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
          exact_mod_cast (hc_r.trans_lt (h1.trans_lt hqlo))
        have hℓq : ℓ₂ ≤ q := by
          have h1 : (X : ℝ) ^ (3 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
          exact_mod_cast (hℓ_r.trans (h1.trans hqlo.le))
        have hqd : 500 * (ℓ₂ - 1) ^ 2 ≤ q := by
          have hle : ((ℓ₂ - 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 * α) :=
            (Nat.cast_le.mpr (Nat.sub_le ℓ₂ 1)).trans hℓ_r
          have h1 : (500 * ((ℓ₂ - 1 : ℕ) : ℝ) ^ 2) ≤ 500 * (X : ℝ) ^ (6 * α) := by
            calc 500 * ((ℓ₂ - 1 : ℕ) : ℝ) ^ 2
                ≤ 500 * ((X : ℝ) ^ (3 * α)) ^ 2 := by gcongr
              _ = 500 * (X : ℝ) ^ (6 * α) := by
                  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; ring_nf
          exact_mod_cast ((h1.trans hb.h500_6a).trans_lt hqlo).le
        have : NeZero q := ⟨hqp.ne_zero⟩
        have hstep := stepanov_nat_shifted_prod_isSquare_bound q a t c ℓ₂ j
          hqp hq2 ha1 ht1 hℓ2 hjℓ haq htq hcq hℓq hqd
        have himg_sub : (mset X a t ℓ₂ j c).image (fun m : ℕ => (m : ZMod q)) ⊆
            Finset.univ.filter (fun x : ZMod q =>
              IsSquare (((a * t * c.factorial : ℕ) : ZMod q) *
                ((Finset.range ℓ₂).erase j).prod (fun i => x - (i : ZMod q)))) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
          rw [mset, Finset.mem_filter] at hm
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hm.2.2 with ⟨r, hr⟩
          refine ⟨(r : ZMod q), ?_⟩
          have hcast := congrArg (fun u : ℕ => (u : ZMod q)) hr
          rw [Nat.cast_mul (a * t * c.factorial), Nat.cast_mul r r, Nat.cast_prod] at hcast
          have hpeq : ((Finset.range ℓ₂).erase j).prod (fun i => ((m - i : ℕ) : ZMod q)) =
              ((Finset.range ℓ₂).erase j).prod (fun i => (m : ZMod q) - (i : ZMod q)) :=
            Finset.prod_congr rfl fun i hi =>
              Nat.cast_sub (by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega)
          rw [hpeq] at hcast
          exact hcast
        exact (Nat.cast_le.mpr (Finset.card_le_card himg_sub)).trans hstep)
    have hmul : ((mset X a t ℓ₂ j c).card : ℝ) * ((1 / 10 : ℝ) * Real.log (X : ℝ)) ≤
        2 * (X : ℝ) ^ (86 / 100 : ℝ) :=
      (mul_le_mul_of_nonneg_left hdelta_lb (Nat.cast_nonneg _)).trans (hgal.trans hPr_sum_ub)
    rw [le_div_iff₀ hlogX_pos]
    linarith only [hmul]
  let B_each : ℝ := 20 * (X : ℝ) ^ (86 / 100 : ℝ) / Real.log (X : ℝ)
  have hB_nn : 0 ≤ B_each := by dsimp only [B_each]; positivity
  have hnat_bd : (bad9 α X).card ≤ ∑ a ∈ Sa, ∑ t ∈ St, ∑ ℓ₂ ∈ Sℓ, ∑ j ∈ Sj, ∑ c ∈ Sc,
      if j < ℓ₂ then (mset X a t ℓ₂ j c).card else 0 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => by
      split_ifs
      · exact Finset.card_image_le
      · simp)))))
  have hcast_bd : ((bad9 α X).card : ℝ) ≤
      (Sa.card : ℝ) * (St.card : ℝ) * (Sℓ.card : ℝ) * (Sj.card : ℝ) * (Sc.card : ℝ) * B_each := by
    have h1 : ((bad9 α X).card : ℝ) ≤ ∑ a ∈ Sa, ∑ t ∈ St, ∑ ℓ₂ ∈ Sℓ, ∑ j ∈ Sj, ∑ c ∈ Sc,
        (if j < ℓ₂ then ((mset X a t ℓ₂ j c).card : ℝ) else 0) := by
      have hr : ((bad9 α X).card : ℝ) ≤
          ((∑ a ∈ Sa, ∑ t ∈ St, ∑ ℓ₂ ∈ Sℓ, ∑ j ∈ Sj, ∑ c ∈ Sc,
            if j < ℓ₂ then (mset X a t ℓ₂ j c).card else 0 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bd
      refine hr.trans_eq ?_
      simp only [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      split_ifs <;> simp
    have h2 : ∑ a ∈ Sa, ∑ t ∈ St, ∑ ℓ₂ ∈ Sℓ, ∑ j ∈ Sj, ∑ c ∈ Sc,
        (if j < ℓ₂ then ((mset X a t ℓ₂ j c).card : ℝ) else 0) ≤
        ∑ _a ∈ Sa, ∑ _t ∈ St, ∑ _ℓ₂ ∈ Sℓ, ∑ _j ∈ Sj, ∑ _c ∈ Sc, B_each := by
      apply Finset.sum_le_sum; intro a ha
      apply Finset.sum_le_sum; intro t ht
      apply Finset.sum_le_sum; intro ℓ₂ hℓ₂
      apply Finset.sum_le_sum; intro j hj
      apply Finset.sum_le_sum; intro c hc
      split_ifs with h
      · exact hMset_bd a ha t ht ℓ₂ hℓ₂ j hj c hc h
      · exact hB_nn
    refine h1.trans (h2.trans_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSa_c : (Sa.card : ℝ) ≤ (X : ℝ) ^ α := by
    rw [show Sa.card = ⌊(X : ℝ) ^ α⌋₊ by rw [Nat.card_Icc]; omega]
    exact Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  have hSℓ_c : (Sℓ.card : ℝ) ≤ (X : ℝ) ^ (3 * α) :=
    (Nat.cast_le.mpr (show Sℓ.card ≤ ⌊(X : ℝ) ^ (3 * α)⌋₊ by rw [Nat.card_Icc]; omega)).trans
      (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
  have hSj_c : (Sj.card : ℝ) ≤ (X : ℝ) ^ (3 * α) := by
    rw [Finset.card_range]; exact Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  have hSc_c : (Sc.card : ℝ) ≤ 2 * (X : ℝ) ^ (4 * α) := by
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h1 : (⌊(X : ℝ) ^ (4 * α)⌋₊ : ℝ) ≤ (X : ℝ) ^ (4 * α) :=
      Nat.floor_le (Real.rpow_nonneg hXpos.le _)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (4 * α) := Real.one_le_rpow hX1 (by positivity)
    linarith only [h1, h2]
  have hprod_t : (Sa.card : ℝ) * (St.card : ℝ) * (Sℓ.card : ℝ) * (Sj.card : ℝ) * (Sc.card : ℝ) ≤
      2 * (X : ℝ) ^ (6 / 100 : ℝ) := by
    calc _ ≤ (X : ℝ) ^ α * (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (3 * α) *
              (2 * (X : ℝ) ^ (4 * α)) := by gcongr
      _ = 2 * ((X : ℝ) ^ α * (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) *
              (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (4 * α)) := by ring
      _ = 2 * (X : ℝ) ^ (12 * α) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos,
              ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
      _ ≤ 2 * (X : ℝ) ^ (6 / 100 : ℝ) := by
            gcongr; linarith only [hα_le]
  calc ((bad9 α X).card : ℝ)
      ≤ (2 * (X : ℝ) ^ (6 / 100 : ℝ)) * B_each :=
          hcast_bd.trans (mul_le_mul_of_nonneg_right hprod_t hB_nn)
    _ = 40 * ((X : ℝ) ^ (6 / 100 : ℝ) * (X : ℝ) ^ (86 / 100 : ℝ)) / Real.log (X : ℝ) := by
          dsimp only [B_each]; ring
    _ = 40 * (X : ℝ) ^ (92 / 100 : ℝ) / Real.log (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
    _ ≤ (κ * α / 100) * (X : ℝ) := hb.hgal_err

end Conjectures.Erdos.P374Aux

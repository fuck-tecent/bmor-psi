import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Cfg

/-!
Configuration sums, analytic part: with `p = pw c α`, `α = (g+1)/(2g+1)`, the configuration sum
`G(y, V)` is bounded by a constant depending only on `g`, `α` and `|V|`.
-/

namespace PliegoCfg

open Finset Real PliegoProb PliegoDeletion PliegoFn PliegoTriples PliegoAnalytic

variable {c α : ℝ}

lemma pw_pos_eq {x : ℕ} (hx : 1 ≤ x) : pw c α x = c * (x : ℝ) ^ (-α) := by
  unfold pw; rw [if_neg (by omega)]

/-- The full pair sum is `O(c m^(1-2α))`. -/
theorem dsum_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) {m : ℕ}
    (hm : 1 ≤ m) : dsum (pw c α) m ≤ c * (4 / (1 - α) + 2) * (m : ℝ) ^ (1 - 2 * α) := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  -- pointwise
  have hpt : ∀ q ∈ prs m, ∏ x ∈ pset q, p x ≤
      p q.1 * p (m - q.1) + (if q.1 = q.2 then p q.1 else 0) := by
    intro q hq
    have hq' := mem_prs.mp hq
    have h2 : q.2 = m - q.1 := by omega
    unfold pset
    by_cases he : q.1 = q.2
    · rw [if_pos he]
      have hs : ({q.1, q.2} : Finset ℕ) = {q.1} := by rw [he]; simp
      rw [hs, Finset.prod_singleton]; linarith [mul_nonneg (hp q.1).1 (hp (m - q.1)).1]
    · rw [if_neg he, Finset.prod_pair he, h2]; linarith
  have hA : ∑ q ∈ prs m, p q.1 * p (m - q.1) ≤ c ^ 2 * (((m : ℝ) / 2) ^ (1 - 2 * α) * (2 / (1 - α))) := by
    have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1) (prs m : Set (ℕ × ℕ)) := by
      intro q hq q' hq' h
      have a := mem_prs.mp hq; have b := mem_prs.mp hq'
      simp only at h
      exact Prod.ext h (by omega)
    rw [← Finset.sum_image (f := fun x => p x * p (m - x)) hinj]
    calc _ ≤ ∑ x ∈ Ioo 0 m, p x * p (m - x) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨q, hq, rfl⟩ := hx
            have := mem_prs.mp hq
            rw [Finset.mem_Ioo]; omega
          · intro x _ _; exact mul_nonneg (hp x).1 (hp _).1
      _ = c ^ 2 * ∑ x ∈ Ioo 0 m, ((x : ℕ) : ℝ) ^ (-α) * (((m - x : ℕ) : ℕ) : ℝ) ^ (-α) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mem_Ioo] at hx
          rw [hpd, pw_pos_eq (by omega), pw_pos_eq (by omega)]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
          have := conv_le α α hα hα1 hα hα1 m hm
          have e : 1 - α - α = 1 - 2 * α := by ring
          rw [e] at this
          calc _ ≤ _ := this
            _ = _ := by ring
  have hB : ∑ q ∈ prs m, (if q.1 = q.2 then p q.1 else 0) ≤ c * ((m : ℝ) / 2) ^ (-α) := by
    rw [← Finset.sum_filter]
    have hc1' : ((prs m).filter (fun q => q.1 = q.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      have := mem_prs.mp ha.1; have := mem_prs.mp hb.1
      exact Prod.ext (by omega) (by omega)
    have hval : ∀ q ∈ (prs m).filter (fun q => q.1 = q.2), p q.1 ≤ c * ((m : ℝ) / 2) ^ (-α) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have := mem_prs.mp hq.1
      rw [hpd, pw_pos_eq (by omega)]
      have : (q.1 : ℝ) = (m : ℝ) / 2 := by
        have : (2 * q.1 : ℕ) = m := by omega
        rw [← this]; push_cast; ring
      rw [this]
    have h0 : 0 ≤ c * ((m : ℝ) / 2) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (by linarith) _)
    calc _ ≤ ∑ q ∈ (prs m).filter (fun q => q.1 = q.2), c * ((m : ℝ) / 2) ^ (-α) :=
          Finset.sum_le_sum hval
      _ = ((prs m).filter (fun q => q.1 = q.2)).card * (c * ((m : ℝ) / 2) ^ (-α)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (c * ((m : ℝ) / 2) ^ (-α)) := by
          apply mul_le_mul_of_nonneg_right _ h0; exact_mod_cast hc1'
      _ = _ := one_mul _
  -- convert to `m^(1-2α)`
  have hE1 : ((m : ℝ) / 2) ^ (1 - 2 * α) ≤ 2 * (m : ℝ) ^ (1 - 2 * α) := by
    rw [div_rpow hm0.le (by norm_num), div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)]
    have : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (1 - 2 * α) := by
      have h := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show -1 ≤ 1 - 2 * α by linarith)
      rwa [rpow_neg_one, ← one_div] at h
    nlinarith [rpow_pos_of_pos hm0 (1 - 2 * α)]
  have hE2 : ((m : ℝ) / 2) ^ (-α) ≤ 2 * (m : ℝ) ^ (1 - 2 * α) := by
    rw [div_rpow hm0.le (by norm_num), div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)]
    have h1 : (m : ℝ) ^ (-α) ≤ (m : ℝ) ^ (1 - 2 * α) :=
      rpow_le_rpow_of_exponent_le hmr (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-α) := by
      have h := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show -1 ≤ -α by linarith)
      rwa [rpow_neg_one, ← one_div] at h
    nlinarith [rpow_pos_of_pos hm0 (1 - 2 * α), rpow_pos_of_pos hm0 (-α)]
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have hpos : 0 ≤ (m : ℝ) ^ (1 - 2 * α) := rpow_nonneg hm0.le _
  have h1α : 0 < 1 - α := by linarith
  calc dsum p m ≤ ∑ q ∈ prs m, (p q.1 * p (m - q.1) + (if q.1 = q.2 then p q.1 else 0)) :=
        Finset.sum_le_sum hpt
    _ = _ := Finset.sum_add_distrib
    _ ≤ c ^ 2 * (((m : ℝ) / 2) ^ (1 - 2 * α) * (2 / (1 - α))) + c * ((m : ℝ) / 2) ^ (-α) := add_le_add hA hB
    _ ≤ c * ((2 * (m : ℝ) ^ (1 - 2 * α)) * (2 / (1 - α))) + c * (2 * (m : ℝ) ^ (1 - 2 * α)) := by
        have h2a : 0 ≤ 2 / (1 - α) := by positivity
        apply add_le_add
        · calc _ ≤ c * (((m : ℝ) / 2) ^ (1 - 2 * α) * (2 / (1 - α))) :=
                mul_le_mul_of_nonneg_right hc2 (mul_nonneg (rpow_nonneg (by linarith) _) h2a)
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE1 h2a) hc0
        · exact mul_le_mul_of_nonneg_left hE2 hc0
    _ = _ := by field_simp; ring

/-- `Z(α) = Σ' k, k^(-2α)`. -/
noncomputable def zeta2 (α : ℝ) : ℝ := ∑' k : ℕ, (((k : ℝ) ^ (2 * α))⁻¹)

lemma zeta2_summable (hα : 1 / 2 < α) : Summable (fun k : ℕ => (((k : ℝ) ^ (2 * α))⁻¹)) :=
  Real.summable_nat_rpow_inv.mpr (by linarith)

/-- Shifted square sums. -/
lemma sq_shift_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (a b v : ℕ) :
    ∑ m ∈ Ioc a b, (pw c α (m - v)) ^ 2 ≤ c ^ 2 * zeta2 α := by
  classical
  have hα : 0 ≤ α := by linarith
  have hp := pw_bounds hc0 hc1 hα
  have hsq : ∀ k : ℕ, (pw c α k) ^ 2 ≤ c ^ 2 * (((k : ℝ) ^ (2 * α))⁻¹) := by
    intro k
    unfold pw
    split_ifs with hk
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg c) (inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [mul_pow, ← rpow_natCast ((k : ℝ) ^ (-α)), ← rpow_mul hk0, ← rpow_neg hk0]
      apply le_of_eq; congr 2; push_cast; ring
  have hnn : ∀ k : ℕ, 0 ≤ c ^ 2 * (((k : ℝ) ^ (2 * α))⁻¹) := fun k =>
    mul_nonneg (sq_nonneg c) (inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  calc _ = ∑ m ∈ (Ioc a b).filter (fun m => v < m), (pw c α (m - v)) ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs with h
        · rfl
        · have : m - v = 0 := by omega
          rw [this]; unfold pw; simp
    _ = ∑ k ∈ ((Ioc a b).filter (fun m => v < m)).image (fun m => m - v), (pw c α k) ^ 2 := by
        rw [Finset.sum_image]
        intro x hx y hy h
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        simp only at h; omega
    _ ≤ ∑ k ∈ ((Ioc a b).filter (fun m => v < m)).image (fun m => m - v),
          c ^ 2 * (((k : ℝ) ^ (2 * α))⁻¹) := Finset.sum_le_sum (fun k _ => hsq k)
    _ ≤ ∑' k : ℕ, c ^ 2 * (((k : ℝ) ^ (2 * α))⁻¹) :=
        ((zeta2_summable hα0).mul_left (c ^ 2)).sum_le_tsum _ (fun k _ => hnn k)
    _ = _ := by unfold zeta2; rw [tsum_mul_left]

lemma add_pow_le_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℕ) :
    (a + b) ^ g ≤ 2 ^ g * (a ^ g + b ^ g) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ g ≤ (2 * b) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
      _ = 2 ^ g * b ^ g := mul_pow _ _ _
      _ ≤ _ := by have := pow_nonneg ha g; nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) g]
  · calc (a + b) ^ g ≤ (2 * a) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
      _ = 2 ^ g * a ^ g := mul_pow _ _ _
      _ ≤ _ := by have := pow_nonneg hb g; nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) g]

/-- Shift of a sum over `(y, 2y]`. -/
lemma sum_Ioc_shift (f : ℕ → ℝ) (y : ℕ) :
    ∑ m ∈ Ioc y (2 * y), f (m - y) = ∑ k ∈ Icc 1 y, f k := by
  apply Finset.sum_nbij' (fun m => m - y) (fun k => k + y)
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_Ioc] at hm; omega
  · intro k _; omega
  · intro m _; rfl

/-- The constant in the pair-sum bound. -/
noncomputable def KD (α : ℝ) : ℝ := 4 / (1 - α) + 2

/-- The configuration constant. -/
noncomputable def KG (α : ℝ) (g s : ℕ) : ℝ :=
  (s : ℝ) ^ 2 * (s + KD α) ^ g + 2 ^ g * ((s : ℝ) ^ g * zeta2 α + KD α ^ g / (1 - α))

lemma KD_pos (hα1 : α < 1) : 0 < KD α := by
  unfold KD; have : 0 < 1 - α := by linarith
  positivity

/-- **Configuration sums are bounded.** -/
theorem cfg_G_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (hα1 : α < 1) (g : ℕ) (hg : 1 ≤ g)
    (hαg : (g : ℝ) * (2 * α - 1) = 1 - α) {y : ℕ} (hy : 1 ≤ y) (V : Finset ℕ) (h0V : (0 : ℕ) ∉ V)
    (hyV : y ∈ V) (s : ℕ) (hVs : V.card ≤ s) :
    ∑ P ∈ cfgs g y, ∏ x ∈ elems P \ V, pw c α x ≤ KG α g s := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  have h1α : 0 < 1 - α := by linarith
  have hKD := KD_pos hα1
  have hs : (V.card : ℝ) ≤ s := by exact_mod_cast hVs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hev_le : ∀ m, ev p V m ≤ s := by
    intro m
    unfold ev
    calc _ ≤ ∑ _v ∈ V, (1 : ℝ) := Finset.sum_le_sum (fun v _ => rw'_le_one hp V m v)
      _ = V.card := by simp
      _ ≤ s := hs
  have hev0 : ∀ m, 0 ≤ ev p V m := fun m => Finset.sum_nonneg (fun v _ => rw'_nonneg hp V m v)
  have hd0 : ∀ m, 0 ≤ dsum p m := fun m =>
    Finset.sum_nonneg (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have hdle : ∀ m, 1 ≤ m → dsum p m ≤ c * KD α * (m : ℝ) ^ (1 - 2 * α) :=
    fun m hm => dsum_le hc0 hc1 hα0.le hα1 hm
  have hmpow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (1 - 2 * α) ≤ 1 := fun m hm =>
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)
  let X := (Ioc y (2 * y)).filter (fun m => ∃ v ∈ V, m - v ∈ V)
  have hX : X.card ≤ s ^ 2 := by
    have hsub : X ⊆ (V ×ˢ V).image (fun z => z.1 + z.2) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨v, hv, hmv⟩ := hm.2
      rw [Finset.mem_image]
      have : m - v ≠ 0 := fun h => h0V (h ▸ hmv)
      exact ⟨(v, m - v), Finset.mem_product.mpr ⟨hv, hmv⟩, by simp only; omega⟩
    calc X.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (V ×ˢ V).card := Finset.card_image_le
      _ = V.card ^ 2 := by rw [Finset.card_product]; ring
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hVs 2
  have hterm_nn : ∀ m, 0 ≤ rw' p V m y * (ev p V m + dsum p m) ^ g := fun m =>
    mul_nonneg (rw'_nonneg hp V m y) (pow_nonneg (add_nonneg (hev0 m) (hd0 m)) g)
  -- exceptional part
  have hpartX : ∑ m ∈ X, rw' p V m y * (ev p V m + dsum p m) ^ g ≤ (s : ℝ) ^ 2 * (s + KD α) ^ g := by
    have hb : ∀ m ∈ X, rw' p V m y * (ev p V m + dsum p m) ^ g ≤ (s + KD α) ^ g := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_filter.mp hm).1; rw [Finset.mem_Ioc] at this; omega
      have hd : dsum p m ≤ KD α := by
        calc _ ≤ c * KD α * (m : ℝ) ^ (1 - 2 * α) := hdle m hm1
          _ ≤ 1 * KD α * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc1 hKD.le) (hmpow m hm1)
                (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
          _ = KD α := by ring
      calc _ ≤ 1 * (s + KD α) ^ g := by
            apply mul_le_mul (rw'_le_one hp V m y) _ (pow_nonneg (add_nonneg (hev0 m) (hd0 m)) g)
              zero_le_one
            exact pow_le_pow_left₀ (add_nonneg (hev0 m) (hd0 m)) (add_le_add (hev_le m) hd) g
        _ = _ := one_mul _
    calc _ ≤ ∑ _m ∈ X, ((s : ℝ) + KD α) ^ g := Finset.sum_le_sum hb
      _ = X.card * ((s : ℝ) + KD α) ^ g := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) g)
          exact_mod_cast hX
  -- generic part
  have hgen : ∀ m ∈ Ioc y (2 * y), m ∉ X → rw' p V m y * (ev p V m + dsum p m) ^ g ≤
      2 ^ g * ((s : ℝ) ^ (g - 1) * ∑ v ∈ V, p (m - y) * p (m - v) + p (m - y) * dsum p m ^ g) := by
    intro m hm hmX
    have hnot : ∀ v ∈ V, m - v ∉ V := by
      intro v hv h; exact hmX (Finset.mem_filter.mpr ⟨hm, v, hv, h⟩)
    have hr : ∀ v ∈ V, rw' p V m v = p (m - v) := by
      intro v hv; unfold rw'; rw [if_neg (hnot v hv)]
    have hevm : ev p V m = ∑ v ∈ V, p (m - v) := Finset.sum_congr rfl hr
    rw [hr y hyV, hevm]
    set a := ∑ v ∈ V, p (m - v)
    have ha0 : 0 ≤ a := Finset.sum_nonneg (fun v _ => (hp _).1)
    have has : a ≤ s := by rw [← hevm]; exact hev_le m
    have hag : a ^ g ≤ (s : ℝ) ^ (g - 1) * a := by
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 has g') ha0
    have hpy := (hp (m - y)).1
    calc p (m - y) * (a + dsum p m) ^ g ≤ p (m - y) * (2 ^ g * (a ^ g + dsum p m ^ g)) :=
          mul_le_mul_of_nonneg_left (add_pow_le_two a _ ha0 (hd0 m) g) hpy
      _ ≤ p (m - y) * (2 ^ g * ((s : ℝ) ^ (g - 1) * a + dsum p m ^ g)) := by
          apply mul_le_mul_of_nonneg_left _ hpy
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = _ := by rw [← Finset.mul_sum]; ring
  -- sums of the generic bounds
  have hS1 : ∑ m ∈ Ioc y (2 * y), ∑ v ∈ V, p (m - y) * p (m - v) ≤ s * (c ^ 2 * zeta2 α) := by
    rw [Finset.sum_comm]
    have hv : ∀ v ∈ V, ∑ m ∈ Ioc y (2 * y), p (m - y) * p (m - v) ≤ c ^ 2 * zeta2 α := by
      intro v _
      have h1 := sq_shift_le hc0 hc1 hα0 y (2 * y) y
      have h2 := sq_shift_le hc0 hc1 hα0 y (2 * y) v
      rw [← hpd] at h1 h2
      calc _ ≤ ∑ m ∈ Ioc y (2 * y), ((p (m - y)) ^ 2 / 2 + (p (m - v)) ^ 2 / 2) := by
            apply Finset.sum_le_sum; intro m _
            nlinarith [sq_nonneg (p (m - y) - p (m - v))]
        _ = (∑ m ∈ Ioc y (2 * y), (p (m - y)) ^ 2) / 2 + (∑ m ∈ Ioc y (2 * y), (p (m - v)) ^ 2) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
        _ ≤ _ := by linarith
    calc _ ≤ ∑ _v ∈ V, c ^ 2 * zeta2 α := Finset.sum_le_sum hv
      _ = V.card * (c ^ 2 * zeta2 α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right hs
          have : 0 ≤ zeta2 α := tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
          positivity
  have hS2 : ∑ m ∈ Ioc y (2 * y), p (m - y) * dsum p m ^ g ≤ KD α ^ g / (1 - α) := by
    have hyr : (0 : ℝ) < y := by exact_mod_cast hy
    have hb : ∀ m ∈ Ioc y (2 * y), p (m - y) * dsum p m ^ g ≤
        p (m - y) * (KD α ^ g * (y : ℝ) ^ (-(1 - α))) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      apply mul_le_mul_of_nonneg_left _ (hp _).1
      have hm1 : 1 ≤ m := by omega
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      calc dsum p m ^ g ≤ (c * KD α * (m : ℝ) ^ (1 - 2 * α)) ^ g :=
            pow_le_pow_left₀ (hd0 m) (hdle m hm1) g
        _ ≤ (KD α * (m : ℝ) ^ (1 - 2 * α)) ^ g := by
            apply pow_le_pow_left₀ (by positivity)
            have := rpow_nonneg hmr.le (1 - 2 * α)
            nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hKD.le) this]
        _ = KD α ^ g * (m : ℝ) ^ (-(1 - α)) := by
            rw [mul_pow, ← rpow_natCast ((m : ℝ) ^ (1 - 2 * α)), ← rpow_mul hmr.le]
            congr 2
            linarith
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact rpow_le_rpow_of_nonpos hyr (by exact_mod_cast (show y ≤ m by omega)) (by linarith)
    calc _ ≤ ∑ m ∈ Ioc y (2 * y), p (m - y) * (KD α ^ g * (y : ℝ) ^ (-(1 - α))) :=
          Finset.sum_le_sum hb
      _ = (∑ k ∈ Icc 1 y, p k) * (KD α ^ g * (y : ℝ) ^ (-(1 - α))) := by
          rw [← Finset.sum_mul, sum_Ioc_shift (fun k => p k) y]
      _ ≤ (c * ((y : ℝ) ^ (1 - α) / (1 - α))) * (KD α ^ g * (y : ℝ) ^ (-(1 - α))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc _ = c * ∑ k ∈ Icc 1 y, ((k : ℕ) : ℝ) ^ (-α) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k hk; rw [Finset.mem_Icc] at hk
                rw [hpd, pw_pos_eq hk.1]
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rpow_neg_le α hα hα1 y) hc0
      _ = c * (KD α ^ g / (1 - α)) * ((y : ℝ) ^ (1 - α) * (y : ℝ) ^ (-(1 - α))) := by ring
      _ = c * (KD α ^ g / (1 - α)) := by
          rw [← rpow_add hyr, add_neg_cancel, rpow_zero, mul_one]
      _ ≤ 1 * (KD α ^ g / (1 - α)) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = _ := one_mul _
  -- assemble
  have hz : 0 ≤ zeta2 α := tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  calc _ ≤ ∑ m ∈ Ioc y (2 * y), rw' p V m y * (ev p V m + dsum p m) ^ g := cfg_sum_le hp g y V
    _ = ∑ m ∈ X, rw' p V m y * (ev p V m + dsum p m) ^ g +
        ∑ m ∈ (Ioc y (2 * y)).filter (fun m => ¬ ∃ v ∈ V, m - v ∈ V),
          rw' p V m y * (ev p V m + dsum p m) ^ g := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (s : ℝ) ^ 2 * (s + KD α) ^ g + ∑ m ∈ Ioc y (2 * y),
          2 ^ g * ((s : ℝ) ^ (g - 1) * ∑ v ∈ V, p (m - y) * p (m - v) + p (m - y) * dsum p m ^ g) := by
        apply add_le_add hpartX
        calc _ ≤ ∑ m ∈ (Ioc y (2 * y)).filter (fun m => ¬ ∃ v ∈ V, m - v ∈ V),
              2 ^ g * ((s : ℝ) ^ (g - 1) * ∑ v ∈ V, p (m - y) * p (m - v) + p (m - y) * dsum p m ^ g) := by
              apply Finset.sum_le_sum
              intro m hm
              rw [Finset.mem_filter] at hm
              exact hgen m hm.1 (fun h => hm.2 (Finset.mem_filter.mp h).2)
          _ ≤ _ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro m _ _
              have : 0 ≤ ∑ v ∈ V, p (m - y) * p (m - v) :=
                Finset.sum_nonneg (fun v _ => mul_nonneg (hp _).1 (hp _).1)
              have := mul_nonneg (hp (m - y)).1 (pow_nonneg (hd0 m) g)
              positivity
    _ = (s : ℝ) ^ 2 * (s + KD α) ^ g + 2 ^ g * ((s : ℝ) ^ (g - 1) *
          ∑ m ∈ Ioc y (2 * y), ∑ v ∈ V, p (m - y) * p (m - v) +
          ∑ m ∈ Ioc y (2 * y), p (m - y) * dsum p m ^ g) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (s : ℝ) ^ 2 * (s + KD α) ^ g + 2 ^ g * ((s : ℝ) ^ (g - 1) * (s * (c ^ 2 * zeta2 α)) +
          KD α ^ g / (1 - α)) := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity)) hS2
    _ ≤ KG α g s := by
        unfold KG
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add_left
        have hsg : (s : ℝ) ^ (g - 1) * s = (s : ℝ) ^ g := by
          rw [← pow_succ]; congr 1; omega
        have hc2 : c ^ 2 ≤ 1 := by nlinarith
        calc (s : ℝ) ^ (g - 1) * (s * (c ^ 2 * zeta2 α)) = (s : ℝ) ^ g * (c ^ 2 * zeta2 α) := by
              rw [← hsg]; ring
          _ ≤ (s : ℝ) ^ g * (1 * zeta2 α) := by
              apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hz) (by positivity)
          _ = _ := by ring

end PliegoCfg

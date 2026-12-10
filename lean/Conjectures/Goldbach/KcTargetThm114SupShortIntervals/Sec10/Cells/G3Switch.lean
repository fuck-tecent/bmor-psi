import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3

/-! Lemma 10.16, second assertion: the indicator of (G3) for a label changes only at a finite
set of points modulo one.  Block (e), owner KTe.

For a trigonometric polynomial `P(ρ) = ∑ c_a e(n_a ρ)` with `0 ≤ n_a ≤ n`, the function
`|P(ρ)|² - ε²` is `e(-nρ) Q(e(ρ))` for a polynomial `Q` of degree at most `2n`; so either it
vanishes identically, or it has at most `2n` zeros in `[0,1)`.  By the intermediate value
theorem and periodicity, the condition `ε < |P(ρ)|` can change only across these zeros. -/

namespace KcSec10.Cells

open Finset Polynomial
open Classical

lemma eC_nat_mul (n : ℕ) (ρ : ℝ) : eC ((n : ℝ) * ρ) = eC ρ ^ n := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma eC_int (m : ℤ) : eC (m : ℝ) = 1 := by
  unfold eC; rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring

lemma eC_ne_zero (ρ : ℝ) : eC ρ ≠ 0 := Complex.exp_ne_zero _

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma conj_eC_pow (ρ : ℝ) (m : ℕ) : (starRingEnd ℂ) (eC ρ ^ m) = (eC ρ ^ m)⁻¹ := by
  rw [← eC_nat_mul, conj_eC]
  apply eq_inv_of_mul_eq_one_left
  rw [← eC_add]; simp [eC_zero]

lemma eC_injOn : Set.InjOn eC (Set.Ico 0 1) := by
  intro x hx y hy h
  unfold eC at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2 : ((x - y - n : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    push_cast; linear_combination hn
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpi, Complex.I_ne_zero]
  have h3 : x - y - n = 0 := by
    have := (mul_eq_zero.mp h2).resolve_right hpiI
    exact_mod_cast this
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : (-1 : ℝ) < n := by linarith
  have h6 : n < 1 := by exact_mod_cast h4
  have h7 : -1 < n := by exact_mod_cast h5
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [Int.cast_zero, sub_zero] at h3
  linarith

/-- The trigonometric polynomial `∑_{a ∈ S} c_a e(n_a ρ)`. -/
noncomputable def trig (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ρ : ℝ) : ℂ :=
  ∑ a ∈ S, c a * eC ((n a : ℝ) * ρ)

lemma continuous_trig (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) : Continuous (trig S n c) := by
  unfold trig
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_eC_mul _)

lemma trig_add_int (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ρ : ℝ) (m : ℤ) :
    trig S n c (ρ + m) = trig S n c ρ := by
  unfold trig
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (n a : ℝ) * (ρ + m) = (n a : ℝ) * ρ + (((n a : ℤ) * m : ℤ) : ℝ) := by push_cast; ring
  rw [this, eC_add, eC_int, mul_one]

/-- The polynomial `Q` with `Q(e(ρ)) = e(ρ)^n (|P(ρ)|² - ε²)`. -/
noncomputable def Qpoly (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℝ) (nmax : ℕ) : ℂ[X] :=
  ∑ a ∈ S, ∑ b ∈ S, Polynomial.C (c a * (starRingEnd ℂ) (c b)) * X ^ (n a + nmax - n b) -
    Polynomial.C ((ε : ℂ) ^ 2) * X ^ nmax

lemma Qpoly_eval (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℝ) (nmax : ℕ)
    (hn : ∀ a ∈ S, n a ≤ nmax) (ρ : ℝ) :
    (Qpoly S n c ε nmax).eval (eC ρ) =
      eC ρ ^ nmax * (((‖trig S n c ρ‖ ^ 2 : ℝ) : ℂ) - (ε : ℂ) ^ 2) := by
  set z := eC ρ
  have hz : z ≠ 0 := eC_ne_zero ρ
  have hP : ((‖trig S n c ρ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * (starRingEnd ℂ) (c b) * (z ^ n a * (z ^ n b)⁻¹) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', trig, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eC_nat_mul, eC_nat_mul, conj_eC_pow]
    ring
  rw [hP]
  simp only [Qpoly, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := hn b hb
    rw [pow_sub₀ z hz (by omega), pow_add]
    ring
  · ring

lemma Qpoly_natDegree (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℝ) (nmax : ℕ)
    (hn : ∀ a ∈ S, n a ≤ nmax) : (Qpoly S n c ε nmax).natDegree ≤ 2 * nmax := by
  unfold Qpoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le S _ fun a ha => ?_
    refine natDegree_sum_le_of_forall_le S _ fun b _ => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := hn a ha
    omega
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The switching set of a trigonometric polynomial with frequencies in `[0, nmax]`. -/
theorem trig_switch (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (nmax : ℕ)
    (hn : ∀ a ∈ S, n a ≤ nmax) :
    ∃ Z : Finset ℝ, Z.card ≤ 2 * nmax ∧ (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (ε < ‖trig S n c ρ‖ ↔ ε < ‖trig S n c ρ'‖) := by
  set f : ℝ → ℝ := fun x => ‖trig S n c x‖ ^ 2 - ε ^ 2
  have hfc : Continuous f :=
    ((continuous_norm.comp (continuous_trig S n c)).pow 2).sub continuous_const
  have hiff : ∀ x, ε < ‖trig S n c x‖ ↔ 0 < f x := by
    intro x
    simp only [f, sub_pos]
    exact (sq_lt_sq₀ hε (norm_nonneg _)).symm
  have hper : ∀ x : ℝ, f x = f (Int.fract x) := by
    intro x
    simp only [f]
    rw [← trig_add_int S n c (Int.fract x) ⌊x⌋, Int.fract_add_floor]
  have hfeval : ∀ x, (Qpoly S n c ε nmax).eval (eC x) = eC x ^ nmax * ((f x : ℝ) : ℂ) := by
    intro x
    rw [Qpoly_eval S n c ε nmax hn x]
    simp only [f]; push_cast; ring
  by_cases hQ : Qpoly S n c ε nmax = 0
  · -- `|P|² = ε²` identically
    have hf0 : ∀ x, f x = 0 := by
      intro x
      have h := hfeval x
      rw [hQ, eval_zero] at h
      have h2 := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (eC_ne_zero x))
      exact_mod_cast h2
    refine ⟨∅, by simp, by simp, fun ρ ρ' _ _ => ?_⟩
    rw [hiff, hiff, hf0, hf0]
  · set S0 : Set ℝ := {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ f x = 0}
    have hmaps : Set.MapsTo eC S0 ((Qpoly S n c ε nmax).roots.toFinset : Set ℂ) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_roots hQ, IsRoot.def, hfeval x, hx.2]
      simp
    have hinj : Set.InjOn eC S0 := eC_injOn.mono fun x hx => hx.1
    have hfin : S0.Finite :=
      Set.Finite.of_finite_image (((Qpoly S n c ε nmax).roots.toFinset.finite_toSet).subset
        hmaps.image_subset) hinj
    refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
    · calc hfin.toFinset.card ≤ (Qpoly S n c ε nmax).roots.toFinset.card :=
            Finset.card_le_card_of_injOn eC (fun x hx => hmaps ((Set.Finite.mem_toFinset hfin).mp hx))
              (fun x hx y hy hxy => hinj ((Set.Finite.mem_toFinset hfin).mp hx)
                ((Set.Finite.mem_toFinset hfin).mp hy) hxy)
        _ ≤ Multiset.card (Qpoly S n c ε nmax).roots := Multiset.toFinset_card_le _
        _ ≤ (Qpoly S n c ε nmax).natDegree := card_roots' _
        _ ≤ 2 * nmax := Qpoly_natDegree S n c ε nmax hn
    · intro z hz
      have := ((Set.Finite.mem_toFinset hfin).mp hz).1
      exact ⟨this.1, this.2⟩
    · intro ρ ρ' hρρ' havoid
      have hzero : ∀ x ∈ Set.Icc ρ ρ', f x ≠ 0 := by
        intro x hx hfx
        have hmem : Int.fract x ∈ hfin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, by rw [← hper x]; exact hfx⟩
        apply havoid _ hmem ⌊x⌋
        rw [Int.fract_add_floor]
        exact hx
      rw [hiff, hiff]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hρρ' hfc.continuousOn ⟨h2, h1.le⟩
        exact hzero x hx hfx
      · intro h1
        by_contra h2
        push Not at h2
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hρρ' hfc.continuousOn ⟨h2, h1.le⟩
        exact hzero x hx hfx

lemma G3sum_eq_trig (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (X : ℝ)
    (b d l : ℕ) (ξ ρ : ℝ) :
    G3sum N k lam T Y X b d l ξ ρ = trig (Nb N k lam T Y b) (fun a => l * d * a)
      (fun a => (KcThm114.varpi N k lam a : ℂ) * eC ((l : ℝ) * (T a).1 * ξ / X)) ρ := by
  unfold G3sum trig
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Int.cast_natCast]

/-- The triples `(b, l, j)` of the test (G3). -/
noncomputable def G3triples (N k : ℕ) (lam : ℕ → ℝ) (Y D : ℕ) (d₁ γ₀ : ℝ) (c : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  G3divs N k lam Y D c ×ˢ Finset.Icc 1 ⌊Real.log (N : ℝ) ^ (2 * K0of d₁)⌋₊ ×ˢ
    Finset.range (⌊8 / deltaX N d₁ γ₀⌋₊ + 1)

lemma G3_iff_triples (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ)
    (c : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) (ρ : ℝ) :
    G3 N k lam T Y D d₁ γ₀ X c ρ ↔ ∀ t ∈ G3triples N k lam Y D d₁ γ₀ c,
      ¬ (Real.log (N : ℝ) ^ (-(2 * K0of d₁)) <
        ‖G3sum N k lam T Y X t.1 (c / t.1) t.2.1 (xiG N d₁ γ₀ t.2.2) ρ‖) := by
  have hA : 0 ≤ Real.log (N : ℝ) ^ (2 * K0of d₁) := Real.rpow_nonneg (by linarith) _
  have hδ : 0 < deltaX N d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
  have hB : 0 ≤ 8 / deltaX N d₁ γ₀ := by positivity
  constructor
  · intro h t ht
    simp only [G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at ht
    obtain ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, hl2⟩, hj⟩ := ht
    rw [not_lt]
    exact h t.1 hb hbc hD1 hD2 t.2.1 hl1 ((Nat.le_floor_iff hA).mp hl2) t.2.2
      ((Nat.le_floor_iff hB).mp (Nat.lt_succ_iff.mp hj))
  · intro h b hb hbc hD1 hD2 l hl1 hl2 j hj
    have := h (b, l, j) (by
      simp only [G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range]
      exact ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, Nat.le_floor hl2⟩, Nat.lt_succ_of_le (Nat.le_floor hj)⟩)
    exact not_lt.mp this

/-- **Lemma 10.16, second assertion.**  There is a finite set `Z ⊂ [0,1)` with
`#Z ≤ #(triples) · 2 ⌊L^(2K₀)⌋ (2D) (4Y)` such that, for a label `c`, the truth value of (G3) at
`ρ` changes only when `ρ` crosses a point of `Z + ℤ`. -/
theorem lemma1016_switch (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ)
    (c : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) :
    ∃ Z : Finset ℝ,
      Z.card ≤ (G3triples N k lam Y D d₁ γ₀ c).card *
        (2 * (⌊Real.log (N : ℝ) ^ (2 * K0of d₁)⌋₊ * (2 * D) * (4 * Y))) ∧
      (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (G3 N k lam T Y D d₁ γ₀ X c ρ ↔ G3 N k lam T Y D d₁ γ₀ X c ρ') := by
  set I := G3triples N k lam Y D d₁ γ₀ c
  set ε := Real.log (N : ℝ) ^ (-(2 * K0of d₁))
  have hε : 0 ≤ ε := Real.rpow_nonneg (by linarith) _
  set F := ⌊Real.log (N : ℝ) ^ (2 * K0of d₁)⌋₊
  have hex : ∀ t ∈ I, ∃ Z : Finset ℝ, Z.card ≤ 2 * (F * (2 * D) * (4 * Y)) ∧
      (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (ε < ‖G3sum N k lam T Y X t.1 (c / t.1) t.2.1 (xiG N d₁ γ₀ t.2.2) ρ‖ ↔
          ε < ‖G3sum N k lam T Y X t.1 (c / t.1) t.2.1 (xiG N d₁ γ₀ t.2.2) ρ'‖) := by
    intro t ht
    simp only [I, G3triples, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at ht
    obtain ⟨⟨_, _, _, hD2⟩, ⟨_, hl2⟩, _⟩ := ht
    have hn : ∀ a ∈ Nb N k lam T Y t.1, t.2.1 * (c / t.1) * a ≤ F * (2 * D) * (4 * Y) := by
      intro a ha
      have haY : a ≤ 4 * Y := by
        simp only [Nb, KcThm26.AY, Finset.mem_filter, Finset.mem_Icc] at ha
        exact ha.1.1.2
      exact Nat.mul_le_mul (Nat.mul_le_mul hl2 hD2.le) haY
    obtain ⟨Z, hZc, hZ01, hZ⟩ := trig_switch (Nb N k lam T Y t.1)
      (fun a => t.2.1 * (c / t.1) * a)
      (fun a => (KcThm114.varpi N k lam a : ℂ) *
        eC ((t.2.1 : ℝ) * (T a).1 * xiG N d₁ γ₀ t.2.2 / X)) ε hε _ hn
    refine ⟨Z, hZc, hZ01, fun ρ ρ' h1 h2 => ?_⟩
    rw [G3sum_eq_trig, G3sum_eq_trig]
    exact hZ ρ ρ' h1 h2
  choose! Zf hZf using hex
  refine ⟨I.biUnion Zf, ?_, ?_, ?_⟩
  · calc (I.biUnion Zf).card ≤ ∑ t ∈ I, (Zf t).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ I, 2 * (F * (2 * D) * (4 * Y)) := Finset.sum_le_sum fun t ht => (hZf t ht).1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz
    exact (hZf t ht).2.1 z hzt
  · intro ρ ρ' h1 h2
    rw [G3_iff_triples _ _ _ _ _ _ _ _ _ _ hL, G3_iff_triples _ _ _ _ _ _ _ _ _ _ hL]
    refine forall₂_congr fun t ht => not_congr ?_
    exact (hZf t ht).2.2 ρ ρ' h1 fun z hz m => h2 z (Finset.mem_biUnion.mpr ⟨t, ht, hz⟩) m

end KcSec10.Cells

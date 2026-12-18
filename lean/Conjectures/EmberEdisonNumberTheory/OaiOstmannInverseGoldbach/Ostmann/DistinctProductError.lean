import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CellDifferenceGCD
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GoodCellSums.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem dense_difference_sum_cover (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (A : Finset ℕ) (s : ℕ),
      0 < s → 0 ∈ A → s ∈ A → (∀ a ∈ A, a ≤ s) →
      δ * s + 1 ≤ A.card → ∀ n : ℕ, r ≤ n → ∀ t : ℕ,
      A.gcd id ∣ t → r * s ≤ t → t ≤ (n - r) * s →
      ∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a ∈ A) ∧ w.sum = t := by
  classical
  obtain ⟨r, hr, hcover⟩ := exists_uniform_cyclic_sum_cover δ hδ
  refine ⟨r, hr, ?_⟩
  intro A s hs h0 hend hbound hdensity n hrn t hdiv hlo hhi
  let g : ℕ := A.gcd id
  have hgs : g ∣ s := Finset.gcd_dvd hend
  have hg : 0 < g := by
    by_contra! h
    have : g = 0 := Nat.eq_zero_of_le_zero h
    rw [this, zero_dvd_iff] at hgs
    omega
  let q := s / g
  have hgqs : g * q = s := Nat.mul_div_cancel' hgs
  have hq : 0 < q := by nlinarith
  have hqs : q ≤ s := Nat.div_le_self _ _
  let U := A.image (fun a => a / g)
  have hU0 : 0 ∈ U := Finset.mem_image.mpr ⟨0, h0, by simp⟩
  have hUq : q ∈ U := Finset.mem_image.mpr ⟨s, hend, rfl⟩
  have hUbound : ∀ a ∈ U, a ≤ q := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.div_le_div_right (hbound b hb)
  have hUcard : U.card = A.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    have haeq : g * (a / g) = a := Nat.mul_div_cancel' (Finset.gcd_dvd ha)
    have hbeq : g * (b / g) = b := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
    exact haeq.symm.trans ((congrArg (fun x => g * x) hab).trans hbeq)
  let V := U.image (fun a : ℕ => (a : ZMod q))
  have hV0 : (0 : ZMod q) ∈ V := Finset.mem_image.mpr ⟨0, hU0, by simp⟩
  have hVgen : AddSubgroup.closure (V : Set (ZMod q)) = ⊤ :=
    normalized_cyclic_closure A s hend hs.ne' q
  have hVcard : U.card ≤ V.card + 1 := card_residue_image_lower U q hq hUbound
  have hVdensity : δ * q ≤ V.card := by
    have hh : (q : ℝ) ≤ s := by exact_mod_cast hqs
    have hc : (U.card : ℝ) ≤ V.card + 1 := by exact_mod_cast hVcard
    rw [hUcard] at hc
    nlinarith
  let : NeZero q := ⟨hq.ne'⟩
  have hwords := lift_cyclic_sum_cover U q r (hcover q V hV0 hVgen hVdensity)
  have htlo : r * q ≤ t / g := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    calc
      r * q * g = r * s := by rw [mul_assoc, mul_comm q g, hgqs]
      _ ≤ t := hlo
  have hthi : t / g ≤ (n - r) * q := by
    calc
      t / g ≤ ((n - r) * s) / g := Nat.div_le_div_right hhi
      _ = (n - r) * q := Nat.mul_div_assoc (n - r) hgs
  obtain ⟨w, hwlen, hwmem, hwsum⟩ :=
    integer_interval_sum_cover U q r n hq hU0 hUq hUbound hrn hwords (t / g) htlo hthi
  refine ⟨w.map (fun a => g * a), by simpa using hwlen, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hwmem b hb)
    have heq : g * (c / g) = c := Nat.mul_div_cancel' (Finset.gcd_dvd hc)
    rwa [heq]
  · rw [List.sum_map_mul_left]
    simp only [List.map_id', hwsum]
    exact Nat.mul_div_cancel' hdiv

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GoodCellTargets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def cellDifferences (I : Finset ℕ) (a : ℕ) : Finset ℕ :=
  I.image (fun x => x - a)

theorem cellDifferences_card (I : Finset ℕ) (a : ℕ) (hlo : ∀ x ∈ I, a ≤ x) :
    (cellDifferences I a).card = I.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy h
  have hx' := hlo x hx
  have hy' := hlo y hy
  change x - a = y - a at h
  omega


theorem dense_cell_exact_sum (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (I : Finset ℕ) (a b : ℕ),
      a < b → a ∈ I → b ∈ I → (∀ x ∈ I, a ≤ x ∧ x ≤ b) →
      δ * (b - a : ℕ) + 1 ≤ I.card → ∀ n : ℕ, r ≤ n → ∀ t : ℕ,
      (cellDifferences I a).gcd id ∣ t - n * a →
      n * a + r * (b - a) ≤ t → t ≤ n * a + (n - r) * (b - a) →
      ∃ w : List ℕ, w.length = n ∧ (∀ x ∈ w, x ∈ I) ∧ w.sum = t := by
  classical
  obtain ⟨r, hr, hcover⟩ := dense_difference_sum_cover δ hδ
  refine ⟨r, hr, ?_⟩
  intro I a b hab ha hb hbounds hdensity n hrn t hdiv htlo hthi
  let A := cellDifferences I a
  have h0 : 0 ∈ A := Finset.mem_image.mpr ⟨a, ha, Nat.sub_self _⟩
  have hs : b - a ∈ A := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hbound : ∀ x ∈ A, x ≤ b - a := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.sub_le_sub_right (hbounds y hy).2 a
  have hcard : A.card = I.card := cellDifferences_card I a (fun x hx => (hbounds x hx).1)
  obtain ⟨w, hwlen, hwmem, hwsum⟩ := hcover A (b - a) (Nat.sub_pos_of_lt hab)
    h0 hs hbound (by rwa [hcard]) n hrn (t - n * a) hdiv (by omega) (by omega)
  refine ⟨w.map (fun x => a + x), by simpa using hwlen, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hwmem y hy)
    rwa [Nat.add_sub_of_le (hbounds z hz).1]
  · have ht : n * a ≤ t := by omega
    have hsum (v : List ℕ) : (v.map (fun x => a + x)).sum = v.length * a + v.sum := by
      induction v with
      | nil => simp
      | cons x v ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
          omega
    rw [hsum w, hwlen, hwsum]
    omega

theorem dense_difference_gcd_bound (A : Finset ℕ) (s : ℕ) (hs : 0 < s)
    (hend : s ∈ A) (hbound : ∀ a ∈ A, a ≤ s) (δ : ℝ)
    (hdensity : δ * s + 1 ≤ A.card) :
    δ * (A.gcd id : ℕ) ≤ 1 := by
  classical
  let g : ℕ := A.gcd id
  have hgs : g ∣ s := Finset.gcd_dvd hend
  have hg : 0 < g := by
    by_contra! h
    have : g = 0 := Nat.eq_zero_of_le_zero h
    rw [this, zero_dvd_iff] at hgs
    omega
  let U := A.image (fun a => a / g)
  have hUcard : U.card = A.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    have haeq : g * (a / g) = a := Nat.mul_div_cancel' (Finset.gcd_dvd ha)
    have hbeq : g * (b / g) = b := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
    exact haeq.symm.trans ((congrArg (fun x => g * x) hab).trans hbeq)
  have hsubset : U ⊆ Finset.range (s / g + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hbound y hy)))
  have hc : A.card ≤ s / g + 1 := by
    simpa only [hUcard, Finset.card_range] using Finset.card_le_card hsubset
  have hcount : g * A.card ≤ s + g := by
    have hh := Nat.mul_le_mul_left g hc
    rw [Nat.mul_add, Nat.mul_div_cancel' hgs, Nat.mul_one] at hh
    exact hh
  have hr : (g : ℝ) * A.card ≤ s + g := by exact_mod_cast hcount
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  change δ * (g : ℝ) ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left hdensity hgr.le]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DistinctProductError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem distinct_product_error {A : Type*} [Fintype A] [DecidableEq A]
    (k : ℕ) (y : A → ℂ) (hy : ∀ a, ‖y a‖ ≤ 1) :
    ‖(∑ a, y a) ^ k - ∑ e : Fin k ↪ A, ∏ i, y (e i)‖ ≤
      ((Fintype.card A) ^ k - (Fintype.card A).descFactorial k : ℕ) := by
  let F : (Fin k → A) → ℂ := fun f => ∏ i, y (f i)
  have he : (∑ f : {f : Fin k → A // Function.Injective f}, F f) =
      ∑ e : Fin k ↪ A, ∏ i, y (e i) := by
    exact (Equiv.subtypeInjectiveEquivEmbedding (Fin k) A).sum_comp (fun e => ∏ i, y (e i))
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun f : Fin k → A => Function.Injective f) F
  rw [he] at hsplit
  have hdiff : (∑ a, y a) ^ k - ∑ e : Fin k ↪ A, ∏ i, y (e i) =
      ∑ f : {f : Fin k → A // ¬Function.Injective f}, F f := by
    rw [Fintype.sum_pow]
    change (∑ f, F f) - _ = _
    rw [← hsplit, add_sub_cancel_left]
  rw [hdiff]
  calc
    _ ≤ ∑ f : {f : Fin k → A // ¬Function.Injective f}, ‖F f‖ := norm_sum_le _ _
    _ ≤ ∑ _f : {f : Fin k → A // ¬Function.Injective f}, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro f _
      dsimp only [F]
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hy (f.1 i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      congr 1
      rw [Fintype.card_subtype_compl]
      have hc := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) A)
      rw [hc, Fintype.card_embedding_eq]
      simp


theorem normalized_distinct_product_error {A : Type*} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 1 ≤ k) (y : A → ℂ) (hy : ∀ a, ‖y a‖ ≤ 1)
    (hA : 0 < Fintype.card A) :
    ‖((∑ a, y a) / (Fintype.card A : ℂ)) ^ k -
      (∑ e : Fin k ↪ A, ∏ i, y (e i)) / (Fintype.card A : ℂ) ^ k‖ ≤
        (k : ℝ) ^ 2 / Fintype.card A := by
  let J := Fintype.card A
  have hJ : (0 : ℝ) < J := by exact_mod_cast hA
  have hpow : (0 : ℝ) < (J : ℝ) ^ k := pow_pos hJ k
  have hraw := distinct_product_error k y hy
  have hcount := pow_le_descFactorial_add J hA k
  have hcountR : ((J ^ k - J.descFactorial k : ℕ) : ℝ) ≤
      (k : ℝ) ^ 2 * (J : ℝ) ^ (k - 1) := by
    exact_mod_cast (show J ^ k - J.descFactorial k ≤ k ^ 2 * J ^ (k - 1) by omega)
  have hpoweq : (J : ℝ) ^ k = (J : ℝ) * (J : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [div_pow, ← sub_div, norm_div]
  have hnorm : ‖(Fintype.card A : ℂ) ^ k‖ = (J : ℝ) ^ k := by
    rw [norm_pow]
    simp [J]
  rw [hnorm]
  calc
    _ ≤ ((k : ℝ) ^ 2 * (J : ℝ) ^ (k - 1)) / (J : ℝ) ^ k :=
      div_le_div_of_nonneg_right (hraw.trans hcountR) hpow.le
    _ = _ := by
      rw [hpoweq]
      field_simp
      rfl

end Ostmann

end OAI

end

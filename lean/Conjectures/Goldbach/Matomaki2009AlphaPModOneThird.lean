import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

-- Finite character orthogonality and the fiber bound from CharacterWindowFiberEnergy.
namespace MatomakiAux.WindowEnergy

open scoped Classical

private def fiber (m : ℕ) (N : ℕ) (r : ZMod m) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun n => (n : ZMod m) = r)

private def wsum (m : ℕ) (N : ℕ) (w : ℕ → ℂ) (r : ZMod m) : ℂ :=
  ∑ n ∈ fiber m N r, w n

private theorem mem_fiber (m : ℕ) [NeZero m] {N : ℕ} {r : ZMod m} {n : ℕ} (hn : n ∈ fiber m N r) :
    n < N + 1 ∧ (n : ZMod m) = r := by
  simp only [fiber, Finset.mem_filter, Finset.mem_range] at hn
  exact hn

private theorem fiber_card (m : ℕ) [NeZero m] (N : ℕ) (r : ZMod m) : (fiber m N r).card ≤ 1 + N / m := by
  have hinj : Set.InjOn (fun n : ℕ => n / m) (fiber m N r : Set ℕ) := by
    intro a ha b hb hab
    replace hab : a / m = b / m := hab
    have ha' := mem_fiber m ha
    have hb' := mem_fiber m hb
    have hmod : a % m = b % m :=
      (ZMod.natCast_eq_natCast_iff' a b m).mp (by rw [ha'.2, hb'.2])
    calc a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
      _ = m * (b / m) + b % m := by rw [hab, hmod]
      _ = b := Nat.div_add_mod b m
  have himg : (fiber m N r).image (fun n : ℕ => n / m) ⊆ Finset.range (1 + N / m) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have h1 := (mem_fiber m hn).1
    have h2 : n / m ≤ N / m := Nat.div_le_div_right (Nat.le_of_lt_succ h1)
    exact Finset.mem_range.mpr (by omega)
  calc (fiber m N r).card = ((fiber m N r).image (fun n : ℕ => n / m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (1 + N / m)).card := Finset.card_le_card himg
    _ = 1 + N / m := Finset.card_range _

private theorem fiber_sum (m : ℕ) [NeZero m] (N : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ n ∈ Finset.range (N + 1), f n) = ∑ r : ZMod m, ∑ n ∈ fiber m N r, f n := by
  have h1 : ∀ n ∈ Finset.range (N + 1), f n = ∑ r : ZMod m, if (n : ZMod m) = r then f n else 0 := by
    intro n _
    simp
  calc (∑ n ∈ Finset.range (N + 1), f n)
      = ∑ n ∈ Finset.range (N + 1), ∑ r : ZMod m, if (n : ZMod m) = r then f n else 0 :=
        Finset.sum_congr rfl h1
    _ = ∑ r : ZMod m, ∑ n ∈ Finset.range (N + 1), if (n : ZMod m) = r then f n else 0 :=
        Finset.sum_comm
    _ = ∑ r : ZMod m, ∑ n ∈ fiber m N r, f n := by
        apply Finset.sum_congr rfl
        intro r _
        rw [fiber, Finset.sum_filter]

private theorem cs_sum (t : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ i ∈ t, z i‖ ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ‖z i‖ ^ 2 := by
  have hnorm : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    intro x
    have := Complex.sq_norm_sub_sq_re x
    linarith
  have h1 : ‖∑ i ∈ t, z i‖ ^ 2 = (∑ i ∈ t, (z i).re) ^ 2 + (∑ i ∈ t, (z i).im) ^ 2 := by
    rw [hnorm]
    simp only [Complex.re_sum, Complex.im_sum]
  have h2 : (∑ i ∈ t, (z i).re) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, (z i).re ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : (∑ i ∈ t, (z i).im) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, (z i).im ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4 : (∑ i ∈ t, ‖z i‖ ^ 2) = (∑ i ∈ t, (z i).re ^ 2) + ∑ i ∈ t, (z i).im ^ 2 := by
    simp_rw [hnorm]
    rw [Finset.sum_add_distrib]
  have h5 : (t.card : ℝ) * ((∑ i ∈ t, (z i).re ^ 2) + ∑ i ∈ t, (z i).im ^ 2)
      = (t.card : ℝ) * ∑ i ∈ t, (z i).re ^ 2 + (t.card : ℝ) * ∑ i ∈ t, (z i).im ^ 2 := by ring
  rw [h1, h4, h5]
  linarith [h2, h3]

private theorem units_sum (m : ℕ) [NeZero m] {M : Type*} [AddCommMonoid M] (g : ZMod m → M) :
    (∑ a : (ZMod m)ˣ, g (a : ZMod m))
      = ∑ r ∈ (Finset.univ : Finset (ZMod m)).filter IsUnit, g r := by
  refine Finset.sum_bij (fun (a : (ZMod m)ˣ) _ => (a : ZMod m)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
  · intro a₁ _ a₂ _ h
    exact Units.val_injective h
  · intro r hr
    have hu : IsUnit r := (Finset.mem_filter.mp hr).2
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  · intro a _
    rfl

private theorem sum_units_eq (m : ℕ) [NeZero m] (g : ZMod m → ℂ) (h0 : ∀ r, ¬ IsUnit r → g r = 0) :
    (∑ a : (ZMod m)ˣ, g (a : ZMod m)) = ∑ r : ZMod m, g r := by
  rw [units_sum m g, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : IsUnit r
  · simp [h]
  · simp [h, h0 r h]

private theorem sum_units_le (m : ℕ) [NeZero m] (g : ZMod m → ℝ) (h0 : ∀ r, 0 ≤ g r) :
    (∑ a : (ZMod m)ˣ, g (a : ZMod m)) ≤ ∑ r : ZMod m, g r := by
  rw [units_sum m g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => h0 i)

private theorem orth2 (m : ℕ) [NeZero m] (a b : (ZMod m)ˣ) :
    (∑ χ : DirichletCharacter ℂ m, χ (a : ZMod m) * star (χ (b : ZMod m))) =
      if a = b then (m.totient : ℂ) else 0 := by
  have hcb (χ : DirichletCharacter ℂ m) : star (χ (b : ZMod m)) = χ ((b : ZMod m)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  have h1 : (∑ χ : DirichletCharacter ℂ m, χ (a : ZMod m) * star (χ (b : ZMod m))) =
      ∑ χ : DirichletCharacter ℂ m, χ ((b : ZMod m)⁻¹) * χ (a : ZMod m) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [hcb χ, mul_comm]
  rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (a : ZMod m)]
  by_cases h : (b : ZMod m) = (a : ZMod m)
  · rw [ite_eq_left h, ite_eq_left (Units.val_inj.mp h).symm]
  · rw [ite_eq_right h, ite_eq_right (fun hab => h (by rw [hab]))]

private theorem parseval_star (m : ℕ) [NeZero m] (G : (ZMod m)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ m, ‖∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m))‖ ^ 2) =
      (m.totient : ℝ) * ∑ a : (ZMod m)ˣ, ‖G a‖ ^ 2 := by
  have hv (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hex (χ : DirichletCharacter ℂ m) :
      star (∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m))) *
          (∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m))) =
        ∑ a : (ZMod m)ˣ, ∑ b : (ZMod m)ˣ,
          (star (G a) * G b) * (χ (a : ZMod m) * star (χ (b : ZMod m))) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [star_mul, star_star]
    ring
  have hswap : ∀ (F : (ZMod m)ˣ → (ZMod m)ˣ → DirichletCharacter ℂ m → ℂ),
      (∑ χ : DirichletCharacter ℂ m, ∑ a : (ZMod m)ˣ, ∑ b : (ZMod m)ˣ, F a b χ) =
        ∑ a : (ZMod m)ˣ, ∑ b : (ZMod m)ˣ, ∑ χ : DirichletCharacter ℂ m, F a b χ := by
    intro F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hmain : (∑ χ : DirichletCharacter ℂ m,
        star (∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m))) *
          (∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m)))) =
      (m.totient : ℂ) * ∑ a : (ZMod m)ˣ, ((‖G a‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hex]
    rw [hswap]
    simp_rw [← Finset.mul_sum, orth2 m]
    have hcol : ∀ a b : (ZMod m)ˣ,
        (star (G a) * G b) * (if a = b then (m.totient : ℂ) else 0) =
          if a = b then ((‖G a‖ ^ 2 : ℝ) : ℂ) * (m.totient : ℂ) else 0 := by
      intro a b
      by_cases h : a = b
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, hv]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    simp_rw [hcol]
    simp
    rw [← Finset.sum_mul, mul_comm]
  have hfinal : (∑ χ : DirichletCharacter ℂ m,
        ((‖∑ a : (ZMod m)ˣ, G a * star (χ (a : ZMod m))‖ ^ 2 : ℝ) : ℂ)) =
      (m.totient : ℂ) * ∑ a : (ZMod m)ˣ, ((‖G a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hmain]
    apply Finset.sum_congr rfl
    intro χ _
    exact (hv _).symm
  simp only [← Complex.ofReal_sum] at hfinal
  exact_mod_cast hfinal


private theorem bound :
    ∀ (m : ℕ) [NeZero m] (N : ℕ) (w : ℕ → ℂ) (s : Finset (DirichletCharacter ℂ m)),
      (∑ χ ∈ s, ‖(∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))) /
          (Real.sqrt (m.totient : ℝ) : ℂ)‖^2) ≤
        (1 + (N/m : ℕ) : ℝ) * ∑ n ∈ Finset.range (N+1), ‖w n‖^2 := by
  intro m _ N w s
  classical
  have hm : 0 < m := NeZero.pos m
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsqrt : ‖((Real.sqrt (m.totient : ℝ) : ℂ))‖ ^ 2 = (m.totient : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (Nat.cast_nonneg m.totient)
  have hA : ∀ χ : DirichletCharacter ℂ m,
      (∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))) =
        ∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) * star (χ (a : ZMod m)) := by
    intro χ
    rw [fiber_sum m N (fun n => w n * star (χ (n : ZMod m)))]
    have h2 : ∀ r : ZMod m, (∑ n ∈ fiber m N r, w n * star (χ (n : ZMod m))) =
        wsum m N w r * star (χ r) := by
      intro r
      have h3 : ∀ n ∈ fiber m N r, w n * star (χ (n : ZMod m)) = w n * star (χ r) := by
        intro n hn
        rw [(mem_fiber m hn).2]
      calc (∑ n ∈ fiber m N r, w n * star (χ (n : ZMod m)))
          = ∑ n ∈ fiber m N r, w n * star (χ r) := Finset.sum_congr rfl h3
        _ = wsum m N w r * star (χ r) := by
            show ∑ n ∈ fiber m N r, w n * star (χ r) = (∑ n ∈ fiber m N r, w n) * star (χ r)
            rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun r _ => h2 r)]
    have h4 : ∀ r : ZMod m, ¬ IsUnit r → wsum m N w r * star (χ r) = 0 := by
      intro r hr
      rw [MulChar.map_nonunit χ hr, star_zero, mul_zero]
    exact (sum_units_eq m _ h4).symm
  have hP : (∑ χ : DirichletCharacter ℂ m,
      ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) * star (χ (a : ZMod m))‖ ^ 2) =
      (m.totient : ℝ) * ∑ a : (ZMod m)ˣ, ‖wsum m N w (a : ZMod m)‖ ^ 2 := parseval_star m _
  have hbound : (∑ χ ∈ s, ‖(∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))) /
      (Real.sqrt (m.totient : ℝ) : ℂ)‖ ^ 2) ≤
      ∑ a : (ZMod m)ˣ, ‖wsum m N w (a : ZMod m)‖ ^ 2 := by
    have hdiv : ∀ χ : DirichletCharacter ℂ m,
        ‖(∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))) /
            (Real.sqrt (m.totient : ℝ) : ℂ)‖ ^ 2 =
          ‖∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))‖ ^ 2 / (m.totient : ℝ) := by
      intro χ
      rw [norm_div, div_pow, hsqrt]
    have hsd : (∑ χ ∈ s, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) *
        star (χ (a : ZMod m))‖ ^ 2 / (m.totient : ℝ)) =
        (∑ χ ∈ s, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) *
          star (χ (a : ZMod m))‖ ^ 2) / (m.totient : ℝ) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    have hsub : (∑ χ ∈ s, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) *
        star (χ (a : ZMod m))‖ ^ 2) ≤
        ∑ χ : DirichletCharacter ℂ m, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) *
          star (χ (a : ZMod m))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => sq_nonneg _)
    simp_rw [hdiv, hA]
    rw [hsd, div_le_iff₀ hφ]
    calc (∑ χ ∈ s, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) * star (χ (a : ZMod m))‖ ^ 2)
        ≤ ∑ χ : DirichletCharacter ℂ m, ‖∑ a : (ZMod m)ˣ, wsum m N w (a : ZMod m) *
            star (χ (a : ZMod m))‖ ^ 2 := hsub
      _ = (m.totient : ℝ) * ∑ a : (ZMod m)ˣ, ‖wsum m N w (a : ZMod m)‖ ^ 2 := hP
      _ = (∑ a : (ZMod m)ˣ, ‖wsum m N w (a : ZMod m)‖ ^ 2) * (m.totient : ℝ) := by ring
  have hfin : (∑ r : ZMod m, ‖wsum m N w r‖ ^ 2) ≤
      (1 + (N / m : ℕ) : ℝ) * ∑ n ∈ Finset.range (N+1), ‖w n‖ ^ 2 := by
    have hcs : ∀ r : ZMod m, ‖wsum m N w r‖ ^ 2 ≤
        ((fiber m N r).card : ℝ) * ∑ n ∈ fiber m N r, ‖w n‖ ^ 2 := by
      intro r
      exact cs_sum (fiber m N r) w
    calc (∑ r : ZMod m, ‖wsum m N w r‖ ^ 2)
        ≤ ∑ r : ZMod m, ((fiber m N r).card : ℝ) * ∑ n ∈ fiber m N r, ‖w n‖ ^ 2 :=
          Finset.sum_le_sum (fun r _ => hcs r)
      _ ≤ ∑ r : ZMod m, (1 + (N / m : ℕ) : ℝ) * ∑ n ∈ fiber m N r, ‖w n‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun n _ => sq_nonneg _))
          calc ((fiber m N r).card : ℝ) ≤ ((1 + N / m : ℕ) : ℝ) := by exact_mod_cast fiber_card m N r
            _ = (1 + (N / m : ℕ) : ℝ) := by simp
      _ = (1 + (N / m : ℕ) : ℝ) * ∑ r : ZMod m, ∑ n ∈ fiber m N r, ‖w n‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = (1 + (N / m : ℕ) : ℝ) * ∑ n ∈ Finset.range (N+1), ‖w n‖ ^ 2 := by
          rw [fiber_sum m N]
  calc (∑ χ ∈ s, ‖(∑ n ∈ Finset.range (N+1), w n * star (χ (n : ZMod m))) /
      (Real.sqrt (m.totient : ℝ) : ℂ)‖ ^ 2)
      ≤ ∑ a : (ZMod m)ˣ, ‖wsum m N w (a : ZMod m)‖ ^ 2 := hbound
    _ ≤ ∑ r : ZMod m, ‖wsum m N w r‖ ^ 2 := sum_units_le m _ (fun r => sq_nonneg _)
    _ ≤ (1 + (N / m : ℕ) : ℝ) * ∑ n ∈ Finset.range (N+1), ‖w n‖ ^ 2 := hfin

end MatomakiAux.WindowEnergy

open Finset

namespace MatomakiAux

theorem largeApproximation {α : ℝ} (hα : Irrational α) (Q : ℕ) :
    ∃ u : ℚ, Q ≤ u.den ∧ |α - (u : ℝ)| < 1 / (u.den : ℝ) ^ 2 := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt ((|α| + 1) * (Q : ℝ))
  let box := (Icc (-(B : ℤ)) B) ×ˢ (range Q)
  obtain ⟨u, hu, hOut⟩ := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
    ).exists_notMem_finset (box.image (fun v : ℤ × ℕ => (v.1 : ℚ) / v.2))
  change |α - (u : ℝ)| < 1 / (u.den : ℝ) ^ 2 at hu
  refine ⟨u, ?_, hu⟩
  by_contra! h
  have hd : 1 ≤ (u.den : ℝ) := by exact_mod_cast u.pos
  have h1 : 1 / (u.den : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((u.den : ℝ) - 1)]
  have habs : |(u : ℝ)| ≤ |α| + 1 := by
    calc
      |(u : ℝ)| = |α - (α - (u : ℝ))| := by rw [sub_sub_cancel]
      _ ≤ |α| + |α - (u : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hnum : (u.num : ℝ) = (u : ℝ) * (u.den : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
  have hn : |(u.num : ℝ)| < (B : ℝ) := by
    rw [hnum, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u.den)]
    exact (mul_le_mul habs (by exact_mod_cast h.le) (by positivity)
      (by positivity)).trans_lt hB
  have hInt : -(B : ℤ) ≤ u.num ∧ u.num ≤ (B : ℤ) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hn
    constructor
    · exact_mod_cast hl.le
    · exact_mod_cast hr.le
  apply hOut
  exact mem_image.mpr ⟨(u.num, u.den), mem_product.mpr ⟨mem_Icc.mpr hInt, mem_range.mpr h⟩,
    u.num_div_den⟩

theorem transfer {α : ℝ} {u : ℚ} {p r : ℕ} {m : ℤ}
    (hApprox : |α - (u : ℝ)| < 1 / (u.den : ℝ) ^ 2) (hp : 0 < p)
    (heq : u.num * (p : ℤ) = m * (u.den : ℤ) + r) :
    |α * (p : ℝ) - (m : ℝ)| < (p : ℝ) / (u.den : ℝ) ^ 2 + (r : ℝ) / u.den := by
  have hd : (0 : ℝ) < u.den := by exact_mod_cast u.pos
  have heq' : (u.num : ℝ) * (p : ℝ) = (m : ℝ) * (u.den : ℝ) + (r : ℝ) := by exact_mod_cast heq
  have e : α * (p : ℝ) - (m : ℝ) =
      (α - (u : ℝ)) * p + (r : ℝ) / u.den := by
    rw [Rat.cast_def]
    field_simp
    linarith
  rw [e]
  calc
    _ ≤ |(α - (u : ℝ)) * p| + |(r : ℝ) / u.den| := abs_add_le _ _
    _ = |α - (u : ℝ)| * p + (r : ℝ) / u.den := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) / u.den)]
    _ < _ := by
      have h := mul_lt_mul_of_pos_right hApprox (show (0 : ℝ) < p by exact_mod_cast hp)
      linarith [show (1 / (u.den : ℝ) ^ 2) * p = (p : ℝ) / (u.den : ℝ) ^ 2 by ring]

end MatomakiAux
open Filter
open scoped Topology

namespace MatomakiAux

theorem fourthRootWindow (q : ℕ) :
    (q.sqrt.sqrt) ^ 4 ≤ q ∧ q < (q.sqrt.sqrt + 1) ^ 4 := by
  constructor
  · rw [show q.sqrt.sqrt ^ 4 = (q.sqrt.sqrt ^ 2) ^ 2 by ring]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp le_rfl)
  · rw [show (q.sqrt.sqrt + 1) ^ 4 = ((q.sqrt.sqrt + 1)^2)^2 by ring]
    exact Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))

theorem chooseScale {s : ℝ} (hs : 0 < s) (B : ℝ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ l : ℕ, B ≤ (l : ℝ) ∧
      15 * Real.log t ≤ (l : ℝ) ∧ (l : ℝ) ≤ (t : ℝ) ^ s := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr := (tendsto_rpow_atTop hs).comp hc
  have hg := ((isLittleO_log_rpow_atTop hs).bound (show 0 < (1/30 : ℝ) by norm_num))
  have hg' := hc.eventually hg
  apply eventually_atTop.mp
  filter_upwards [hr.eventually_ge_atTop (2 * max (max B 1) 2),
    hg', eventually_ge_atTop 2] with t hbig hlog ht
  change 2 * max (max B 1) 2 ≤ (t : ℝ) ^ s at hbig
  have ht0 : (0 : ℝ) ≤ t := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg ht0 _)] at hlog
  refine ⟨⌊(t : ℝ) ^ s⌋₊, ?_, ?_, Nat.floor_le (Real.rpow_nonneg ht0 _)⟩
  all_goals have hFloor := Nat.lt_floor_add_one ((t : ℝ) ^ s)
  · linarith [le_max_left B 1, le_max_left (max B 1) 2, le_max_right (max B 1) 2]
  · linarith [le_max_right (max B 1) 2]

theorem upperLog {t q n : ℕ} (ht : 2 ≤ t) (hq : q < (t+1)^4)
    (hn : 0 < n) (hnX : n ≤ t^6) (hq0 : 0 < q) :
    Real.log (2 * (q : ℝ) * n) ≤ 15 * Real.log t := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hq' : (q : ℝ) ≤ (2 * (t : ℝ))^4 := by
    have h : (q : ℝ) ≤ ((t : ℝ) + 1)^4 := by exact_mod_cast hq.le
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hq'' : (q : ℝ) ≤ (t : ℝ)^8 := by
    calc
      _ ≤ (2 * (t : ℝ))^4 := hq'
      _ ≤ ((t : ℝ) * t)^4 := by gcongr
      _ = _ := by ring
  have hh : 2 * (q : ℝ) * n ≤ (t : ℝ)^15 := by
    calc
      _ ≤ (t : ℝ) * (t : ℝ)^8 * (t : ℝ)^6 := by
        apply mul_le_mul
        · exact mul_le_mul ht' hq'' (by positivity) (by positivity)
        · exact_mod_cast hnX
        · positivity
        · positivity
      _ = _ := by ring
  exact (Real.log_le_log (by positivity) hh).trans_eq (by rw [Real.log_pow]; norm_num)

end MatomakiAux
open GoldbachProgression GoldbachSmoothing Filter Complex ArithmeticFunction Finset
open scoped BigOperators Topology
namespace MatomakiAux

theorem sharp_twisted_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring


noncomputable def thetaTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ (Finset.range (X+1)).filter Nat.Prime, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ)

theorem mangoldt_theta_difference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hX : 2 ≤ X) :
    ‖GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X‖ ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  classical
  have heq : GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X =
      ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) := by
    simp only [GoldbachProgression.twistedVonMangoldt, thetaTwist, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : Nat.Prime n
    · simp [hp, vonMangoldt_apply_prime]
    · simp [hp]
  rw [heq]
  calc
    _ ≤ ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n),
        ‖χ (n : ZMod q) * (vonMangoldt n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n), vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      simp only [Finset.sum_filter]
      symm
      apply Finset.sum_subset
      · intro n hn
        exact Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hn; omega)
      · intro n hn hnot
        have hzero : n = 0 := by
          have := Finset.mem_range.mp hn
          simp only [Finset.mem_Ioc, not_and] at hnot
          omega
        subst n
        simp
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ X by omega))


theorem log_ge_one {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
    nlinarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr h4


theorem primeTwistEstimate (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X → ‖thetaTwist χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨C, hC, h⟩ := sharp_twisted_grh hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro q _ χ X hX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL := log_ge_one (q := q) hX
  have hLog : Real.log X ≤ (Real.log (2 * (q : ℝ) * X)) ^ 2 := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < X)
      (show (X : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)
    nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * X) - 1)]
  calc
    _ ≤ ‖thetaTwist χ X - twistedVonMangoldt χ X‖ +
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log X +
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * X)) ^ 2 := by
      rw [norm_sub_rev (thetaTwist χ X)]
      exact add_le_add (mangoldt_theta_difference χ hX) (h q χ X hX)
    _ ≤ _ := by
      have hl := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2 * Real.sqrt (X : ℝ) by positivity)
      linarith

theorem shortEnergy {q R : ℕ} [NeZero q] (hR : R < q) :
    (∑ χ : DirichletCharacter ℂ q, ‖thetaTwist χ R‖ ^ 2) ≤
      (q.totient : ℝ) * (R + 1 : ℕ) * (Real.log R) ^ 2 := by
  classical
  let w (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0
  have hw (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ range (R+1), w n * star (χ (n : ZMod q))) = star (thetaTwist χ R) := by
    rw [thetaTwist, star_sum, Finset.sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Prime
    · simp only [w, ite_eq_left hn, star_mul, Complex.star_def, Complex.conj_ofReal]
    · simp [w, hn]
  have h := WindowEnergy.bound q R w univ
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : ‖((Real.sqrt (q.totient : ℝ) : ℝ) : ℂ)‖ ^ 2 = (q.totient : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hφ.le]
  simp only [hw, norm_div, div_pow, hs, norm_star, Nat.div_eq_of_lt hR, Nat.cast_zero, add_zero,
    one_mul] at h
  rw [← Finset.sum_div, div_le_iff₀ hφ] at h
  have hsum : (∑ n ∈ range (R+1), ‖w n‖ ^ 2) ≤ (R+1 : ℕ) * (Real.log R)^2 := by
    calc
      _ ≤ ∑ _n ∈ range (R+1), (Real.log R)^2 := by
        apply sum_le_sum
        intro n hn
        by_cases hp : n.Prime
        · have hnR : n ≤ R := by have := mem_range.mp hn; omega
          have hlog := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast hp.pos)
            (show (n : ℝ) ≤ R by exact_mod_cast hnR)
          simp only [w, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 2
        · simpa [w, hp] using sq_nonneg (Real.log R)
      _ = _ := by simp
  calc
    _ ≤ _ := h
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum hφ.le).trans_eq (by ring)

end MatomakiAux
open Complex Finset GoldbachProgression
open scoped Classical
namespace MatomakiAux

private theorem orthogonal_of_ne {q : ℕ} [NeZero q] {x y : ZMod q} (hxy : x ≠ y) :
    (∑ χ : DirichletCharacter ℂ q, χ x * star (χ y)) = 0 := by
  by_cases hy : IsUnit y
  · by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      rw [WindowEnergy.orth2,
        ite_eq_right (fun h => hxy (congrArg Units.val h))]
    · simp [MulChar.map_nonunit _ hx]
  · simp [MulChar.map_nonunit _ hy]

private theorem sum_of_no_pair {q R K X : ℕ} [NeZero q] (a : ZMod q) (hKX : K ≤ X)
    (hNo : ∀ p : ℕ, K < p → p ≤ X → p.Prime →
      ∀ r : ℕ, r ≤ R → r.Prime → a * (p : ZMod q) ≠ r) :
    (∑ χ : DirichletCharacter ℂ q, (χ a * (thetaTwist χ X - thetaTwist χ K)) *
      star (thetaTwist χ R)) = 0 := by
  classical
  let P (n : ℕ) := (range (n + 1)).filter Nat.Prime
  have hsub : P K ⊆ P X := Finset.filter_subset_filter _ (range_mono (by omega))
  have hd (χ : DirichletCharacter ℂ q) :
      thetaTwist χ X - thetaTwist χ K =
        ∑ p ∈ P X \ P K, χ (p : ZMod q) * (Real.log p : ℂ) :=
    (eq_sub_of_add_eq (sum_sdiff hsub)).symm
  let G (χ : DirichletCharacter ℂ q) (p r : ℕ) :=
    (χ (a * (p : ZMod q)) * star (χ (r : ZMod q))) * ((Real.log p : ℂ) * (Real.log r : ℂ))
  have hex (χ : DirichletCharacter ℂ q) :
      (χ a * (thetaTwist χ X - thetaTwist χ K)) * star (thetaTwist χ R) =
        ∑ p ∈ P X \ P K, ∑ r ∈ P R, G χ p r := by
    rw [hd]
    unfold thetaTwist
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro r _
    simp only [G, map_mul, Complex.star_def]
    ring
  simp_rw [hex]
  rw [sum_comm]
  apply sum_eq_zero
  intro p hp
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  obtain ⟨hpX, hpK⟩ := mem_sdiff.mp hp
  obtain ⟨hXp, hpP⟩ := mem_filter.mp hpX
  obtain ⟨hRr, hrP⟩ := mem_filter.mp hr
  have h1 : K < p := by
    by_contra! h
    exact hpK (mem_filter.mpr ⟨mem_range.mpr (by omega), hpP⟩)
  have h2 : p ≤ X := by have := mem_range.mp hXp; omega
  have h3 : r ≤ R := by have := mem_range.mp hRr; omega
  simp only [G, ← sum_mul, orthogonal_of_ne (hNo p h1 h2 hpP r h3 hrP), zero_mul]

private theorem shortL1 {q R : ℕ} [NeZero q] (hR : R < q) :
    (∑ χ : DirichletCharacter ℂ q, ‖thetaTwist χ R‖) ≤
      (q.totient : ℝ) * Real.sqrt (R+1 : ℕ) * Real.log R := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset (DirichletCharacter ℂ q))
    (fun _ => 1) (fun χ => ‖thetaTwist χ R‖)
  simp only [one_mul, one_pow, sum_const, card_univ, hc, nsmul_eq_mul, mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (shortEnergy hR) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem exists_prime_pair {q R K X : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hR : R < q) (hKX : K ≤ X) (E : ℝ) (hE : 0 ≤ E)
    (M : ℝ) (hM : 0 ≤ M)
    (hLong : ∀ χ : DirichletCharacter ℂ q,
      ‖thetaTwist χ X - thetaTwist χ K - (if χ = 1 then (M : ℂ) else 0)‖ ≤ E)
    (hLarge : (q.totient : ℝ) * Real.sqrt (R + 1 : ℕ) * Real.log R * E <
      M * ‖thetaTwist (1 : DirichletCharacter ℂ q) R‖) :
    ∃ p : ℕ, K < p ∧ p ≤ X ∧ p.Prime ∧ ∃ r : ℕ, r ≤ R ∧ r.Prime ∧ a * (p : ZMod q) = r := by
  classical
  by_contra! hNo
  have hz := sum_of_no_pair a hKX hNo
  let T (χ : DirichletCharacter ℂ q) := thetaTwist χ X - thetaTwist χ K
  let P (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then M else 0
  let W (χ : DirichletCharacter ℂ q) := star (thetaTwist χ R)
  have hP : (∑ χ : DirichletCharacter ℂ q, (χ a * P χ) * W χ) = (M : ℂ) * W 1 := by
    rw [sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (mem_univ _)]
    · simp [P, MulChar.one_apply ha]
    · intro χ _ hχ
      simp [P, hχ]
  have heq : (∑ χ : DirichletCharacter ℂ q, χ a * (P χ - T χ) * W χ) =
      (M : ℂ) * W 1 := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, hP]
    change _ - (∑ χ : DirichletCharacter ℂ q, χ a * (thetaTwist χ X - thetaTwist χ K) *
        star (thetaTwist χ R)) = _
    rw [hz, sub_zero]
  apply (not_le_of_gt hLarge)
  calc
    _ = ‖(M : ℂ) * W 1‖ := by simp [W, abs_of_nonneg hM]
    _ = _ := congrArg norm heq.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ a * (P χ - T χ) * W χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖thetaTwist χ R‖ * E := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul, norm_mul, norm_sub_rev, show ‖W χ‖ = ‖thetaTwist χ R‖ by simp [W], mul_comm _ E]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hTP : ‖T χ - P χ‖ ≤ E := by
        by_cases hχ : χ = 1 <;> simpa [T, P, hχ] using hLong χ
      exact (mul_le_mul (χ.norm_le_one a) hTP (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (shortL1 hR) hE

end MatomakiAux
open Finset GoldbachProgression
open scoped Classical
namespace MatomakiAux

theorem scaledPair {t l q K : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (ht : 2 ≤ t) (hl : 2 ≤ l) (hK : 2 ≤ K) (hKt : K ≤ t)
    (hq₁ : t^4 ≤ q) (hq₂ : q < (t+1)^4) (hl8 : l^8 ≤ t)
    (hlog : 15 * Real.log t ≤ (l : ℝ)) {C : ℝ} (hC : 0 < C)
    (hlC : 256 * (C+1) ≤ (l : ℝ))
    (hb : ∀ (χ : DirichletCharacter ℂ q) (n : ℕ), 2 ≤ n →
      ‖thetaTwist χ n - principalMainTerm χ n‖ ≤
      C * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * n))^2) :
    ∃ p : ℕ, K < p ∧ p ≤ t^6 ∧ p.Prime ∧
      ∃ r : ℕ, r ≤ t^2*l^8 ∧ r.Prime ∧ a * (p : ZMod q) = r := by
  classical
  let X := t^6
  let R := t^2*l^8
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have htpos : 0 < t := by omega
  have hx : t ≤ X := Nat.le_self_pow (by decide) _
  have hRlt : R < q := by
    have hsmall : t^2*l^8 ≤ t^2*t := Nat.mul_le_mul_left _ hl8
    have hgt : t^3 < t^4 := Nat.pow_lt_pow_right (by omega) (by decide)
    exact (lt_of_le_of_lt hsmall (by simpa [pow_succ] using hgt)).trans_le hq₁
  have hRX : R ≤ X := by
    calc
      _ ≤ t^2*t := Nat.mul_le_mul_left _ hl8
      _ = t^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right htpos (by decide)
  have hR2 : 2 ≤ R :=
    (ht.trans (Nat.le_self_pow (by decide : 2 ≠ 0) t)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8))
  have hKX := hKt.trans hx
  have hX2 := hK.trans hKX
  have hXcast : (X : ℝ) = (t : ℝ)^6 := by simp [X]
  have hRcast : (R : ℝ) = (t : ℝ)^2*(l : ℝ)^8 := by simp [R]
  have hq16 : (q.totient : ℝ) ≤ 16*(t : ℝ)^4 := by
    have h1 : (q : ℝ) ≤ ((t : ℝ)+1)^4 := by exact_mod_cast hq₂.le
    calc
      _ ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      _ ≤ _ := h1
      _ ≤ (2*(t : ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hlog' (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X) :
      |Real.log (2 * (q : ℝ) * n)| ≤ l := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (Real.log_nonneg (by nlinarith))]
    exact (upperLog ht hq₂ (by omega) hnX (NeZero.pos q)).trans hlog
  have hb' (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X)
      (D : ℝ) (hD : Real.sqrt (n : ℝ) ≤ D) :
      ‖thetaTwist χ n - principalMainTerm χ n‖ ≤ C * D * (l : ℝ)^2 := by
    apply (hb χ n hn).trans
    apply mul_le_mul
    · gcongr
    · exact (sq_le_sq.mpr (by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)] using hlog' n hn hnX))
    · positivity
    · exact mul_nonneg hC.le ((Real.sqrt_nonneg _).trans hD)
  have hsX : Real.sqrt (X : ℝ) ≤ (t : ℝ)^3 := (Real.sqrt_le_iff).2 ⟨by positivity, by rw [hXcast]; ring_nf; exact le_rfl⟩
  have hsK := (Real.sqrt_le_sqrt (show (K : ℝ) ≤ X by exact_mod_cast hKX)).trans hsX
  have hsR : Real.sqrt (R : ℝ) ≤ (t : ℝ)*l^4 := (Real.sqrt_le_iff).2 ⟨by positivity, by rw [hRcast]; ring_nf; exact le_rfl⟩
  let M : ℝ := X - (K : ℝ)
  let E : ℝ := 2*C*(t : ℝ)^3*l^2
  have hM : (t : ℝ)^6 / 2 ≤ M := by
    have hK' : (K : ℝ) ≤ t := by exact_mod_cast hKt
    have htpow : (t : ℝ) ^ 2 ≤ (t : ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
    dsimp only [M]; rw [hXcast]; nlinarith
  have hLong (χ : DirichletCharacter ℂ q) :
      ‖thetaTwist χ X - thetaTwist χ K - (if χ = 1 then (M : ℂ) else 0)‖ ≤ E := by
    have hid : thetaTwist χ X - thetaTwist χ K - (if χ = 1 then (M : ℂ) else 0) =
        (thetaTwist χ X - principalMainTerm χ X) - (thetaTwist χ K - principalMainTerm χ K) := by
      by_cases hχ : χ = 1 <;> simp [principalMainTerm, hχ, M]; ring
    rw [hid]
    have h := norm_sub_le (thetaTwist χ X - principalMainTerm χ X)
      (thetaTwist χ K - principalMainTerm χ K)
    dsimp [E]
    linarith [hb' χ X hX2 le_rfl _ hsX, hb' χ K hK hKX _ hsK]
  have hLow : (R : ℝ) / 2 ≤ ‖thetaTwist (1 : DirichletCharacter ℂ q) R‖ := by
    have hbR := hb' (1 : DirichletCharacter ℂ q) R hR2 hRX _ hsR
    simp only [principalMainTerm, ite_true] at hbR
    have h := norm_sub_le_norm_sub_add_norm_sub ((R : ℕ) : ℂ)
      (thetaTwist (1 : DirichletCharacter ℂ q) R) 0
    rw [sub_zero, sub_zero, norm_sub_rev, Complex.norm_natCast] at h
    have hcl : C ≤ (l : ℝ) / 2 := by linarith
    have h3 : (l : ℝ)^7 ≤ (l : ℝ)^8 := pow_le_pow_right₀ (by linarith) (by decide)
    have hRbound : C*((t : ℝ)*l^4)*l^2 ≤ (R : ℝ)/2 := by
      rw [hRcast]
      calc
        _ ≤ ((l : ℝ)/2)*((t : ℝ)*l^4)*l^2 := by gcongr
        _ = (t : ℝ)*l^7/2 := by ring
        _ ≤ (t : ℝ)^2*l^8/2 := by gcongr; nlinarith
    linarith
  have hsRs : Real.sqrt ((R+1 : ℕ) : ℝ) ≤ 2*(t : ℝ)*l^4 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    push_cast; rw [hRcast]
    have hR' : 2 ≤ (R : ℝ) := by exact_mod_cast hR2
    rw [hRcast] at hR'
    nlinarith
  have hlogR : Real.log R ≤ (l : ℝ) := by
    have hn : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    exact (Real.log_le_log hn (by nlinarith : (R : ℝ) ≤ 2*(q : ℝ)*R)).trans
      ((le_abs_self _).trans (hlog' R hR2 hRX))
  apply exists_prime_pair a ha hRlt hKX E (by dsimp [E]; positivity)
    M ((by positivity : 0 ≤ (t : ℝ)^6/2).trans hM) (fun χ => by
      by_cases hχ : χ = 1 <;> simpa [hχ] using hLong χ)
  calc
    _ ≤ (16*(t : ℝ)^4)*(2*(t : ℝ)*l^4)*l*E := by gcongr
    _ = 64*C*(t : ℝ)^8*l^7 := by dsimp [E]; ring
    _ < ((t : ℝ)^6/2)*((R : ℝ)/2) := by
      rw [hRcast, show ((t : ℝ)^6/2)*((t : ℝ)^2*l^8/2) = ((l : ℝ)/4)*((t : ℝ)^8*l^7) by ring]
      rw [mul_assoc (64*C)]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul hM hLow (by positivity) ((by positivity : 0 ≤ (t : ℝ)^6/2).trans hM)

end MatomakiAux
open MatomakiAux
open scoped Classical

namespace MatomakiAux

theorem scaledTransfer {α : ℝ} {u : ℚ} {p r t l : ℕ} {m : ℤ} {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/6) (ht : 2 ≤ t) (hl : 2 ≤ l)
    (hApprox : |α - (u : ℝ)| < 1 / (u.den : ℝ)^2)
    (heq : u.num * (p : ℤ) = m * (u.den : ℤ) + r)
    (hq : t^4 ≤ u.den) (hp : 0 < p) (hX : p ≤ t^6)
    (hR : r ≤ t^2*l^8) (hlpow : (l : ℝ) ≤ (t : ℝ)^(d/4)) :
    |α * (p : ℝ) - (m : ℝ)| < (p : ℝ)^(-((1 : ℝ)/3)+d) := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hq' : (t : ℝ)^4 ≤ u.den := by exact_mod_cast hq
  have hp' : (p : ℝ) ≤ (t : ℝ)^6 := by exact_mod_cast hX
  have hr' : (r : ℝ) ≤ (t : ℝ)^2*(l : ℝ)^8 := by exact_mod_cast hR
  have htpos : (0 : ℝ) < t := by linarith
  have hPower : (l : ℝ)^9 ≤ (t : ℝ)^(6*d) := by
    calc
      _ ≤ ((t : ℝ)^(d/4))^9 := pow_le_pow_left₀ (by positivity) hlpow _
      _ = (t : ℝ)^((d/4)*(9 : ℝ)) := (Real.rpow_mul_natCast htpos.le _ 9).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hSmall : 1+(l : ℝ)^8 ≤ (l : ℝ)^9 := by
    have hh : (1 : ℝ) ≤ (l : ℝ)^8 := one_le_pow₀ (by linarith)
    rw [pow_succ]; nlinarith
  apply (transfer hApprox hp heq).trans_le
  calc
    _ ≤ (t : ℝ)^6/((t : ℝ)^4)^2 + ((t : ℝ)^2*l^8)/(t : ℝ)^4 := by gcongr
    _ = (1+(l : ℝ)^8)/(t : ℝ)^2 := by field_simp
    _ ≤ (t : ℝ)^(6*d)/(t : ℝ)^2 := by gcongr; exact hSmall.trans hPower
    _ = ((t : ℝ)^6)^(-((1 : ℝ)/3)+d) := by
      rw [← Real.rpow_natCast_mul htpos.le 6, Nat.cast_ofNat, show (6 : ℝ)*(-(1/3)+d)=6*d-(2 : ℝ) by ring,
        Real.rpow_sub htpos, Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp) hp' (by linarith)

end MatomakiAux

theorem Conjectures.Goldbach.Matomaki2009AlphaPModOneThird : (
letI := Classical.propDecidable;
∀ α : ℝ, Irrational α →
  ∀ ε : ℝ, 0 < ε →
    ∀ X0 : ℕ,
      ∃ p : ℕ, X0 ≤ p ∧ Nat.Prime p ∧
        ∃ m : ℤ, |α * (p : ℝ) - (m : ℝ)| < (p : ℝ) ^ (-((1 : ℝ) / 3) + ε)
) := by
  classical
  intro α hα ε hε X0
  let d : ℝ := min ε (1 / 6)
  have hd : 0 < d := lt_min hε (by norm_num)
  have hd' : d ≤ 1 / 6 := min_le_right _ _
  let K := max X0 2
  have hK : 2 ≤ K := le_max_right _ _
  obtain ⟨C,hC,hb⟩ := primeTwistEstimate LFunction_eq_zero_re
  obtain ⟨T, hT⟩ := chooseScale (by positivity : 0 < d/4) (256*(C+1))
  obtain ⟨u, hq, hu⟩ := largeApproximation hα ((max T K)^4)
  let q := u.den
  let t := q.sqrt.sqrt
  have hi : max T K ≤ t := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by
    change ((max T K)^2)^2 ≤ u.den
    rwa [← pow_mul]))
  have htK := (le_max_right T K).trans hi
  have ht := hK.trans htK
  obtain ⟨l, hlC, hlog, hlpow⟩ := hT t ((le_max_left T K).trans hi)
  have hl : 2 ≤ l := by exact_mod_cast (show (2 : ℝ) ≤ l by linarith)
  have htp : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hl8 : l^8 ≤ t := by
    exact_mod_cast (calc
      (l : ℝ)^8 ≤ ((t : ℝ)^(d/4))^8 := pow_le_pow_left₀ (by positivity) hlpow 8
      _ = (t : ℝ)^((d/4)*(8 : ℝ)) := (Real.rpow_mul_natCast (zero_le_one.trans htp) _ 8).symm
      _ ≤ (t : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htp (by linarith)
      _ = _ := Real.rpow_one _)
  let : NeZero q := ⟨u.den_ne_zero⟩
  have ha : IsUnit (u.num : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime _ _).2 u.isCoprime_num_den.symm
  obtain ⟨lo,hi'⟩ := fourthRootWindow q
  obtain ⟨p,hpK,hpX,hp,r,hr,_,heq⟩ := scaledPair (u.num : ZMod q) ha ht hl hK htK lo hi'
    hl8 hlog hC hlC (hb q)
  have he : ((r : ℤ) : ZMod q) = ((u.num*(p : ℤ) : ℤ) : ZMod q) := by
    simpa only [Int.cast_natCast, Int.cast_mul] using heq.symm
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hz : u.num*(p : ℤ) = m*(u.den : ℤ)+r := by change u.num * (p : ℤ) - r = (u.den : ℤ)*m at hm; linarith [mul_comm m (u.den : ℤ)]
  refine ⟨p, (le_max_left X0 2).trans hpK.le, hp, m, ?_⟩
  apply (scaledTransfer hd hd' ht hl hu hz lo hp.pos hpX hr hlpow).trans_le
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp.ne_zero))
    (by dsimp only [d]; linarith [min_le_left ε (1 / 6 : ℝ)])

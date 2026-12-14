import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerMoment
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Uniformly small exceptional sets for translated or reflected integers,
including exceptional coincidences at zero. -/
noncomputable section
namespace ShortAP

open Finset Filter
open scoped Classical BigOperators

namespace EulerMoment

private theorem mass_good {X Y : ℕ} {v : ℤ} {δ : ℝ} (hv : v ≠ 0) (hy : v.natAbs ≤ Y)
    (hm : mass (D X) Y v.natAbs ≤ δ) : EulerGood X δ v := by
  refine ⟨hv, fun S hs => ?_⟩
  apply le_trans _ hm
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    obtain ⟨hp,hD,hd⟩ := hs p hp
    have hpY := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv)) hd).trans hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpY,hp⟩,hD⟩,hd⟩
  · intro p hp _
    have h1 : (2:ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.two_le
    have h2 : 0 < (p:ℝ) - 1 := by linarith
    positivity

private theorem sum_abs {α : Type} {s : Finset α} {f : α → ℤ} {Y : ℕ}
    (hf : Set.InjOn f (s : Set α)) (hy : ∀ i ∈ s, (f i).natAbs ≤ Y)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ i ∈ s, w (f i).natAbs) ≤ 2 * ∑ n ∈ range (Y+1), w n := by
  have hmap : ∀ t : Finset α, t ⊆ s →
      Set.InjOn (fun i => (f i).natAbs) (t : Set α) →
      (∑ i ∈ t, w (f i).natAbs) ≤ ∑ n ∈ range (Y+1), w n := by
    intro t ht hi
    refine sum_le_sum_of_injOn (fun i => (f i).natAbs) hi ?_ (fun _ _ => le_rfl)
      (fun n _ _ => hw n)
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (hy i (ht hi)))
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i), two_mul]
  refine add_le_add (hmap _ (filter_subset _ _) ?_) (hmap _ (filter_subset _ _) ?_)
  all_goals
    intro i hi j hj heq
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    apply hf hi hj
    change (f i).natAbs = (f j).natAbs at heq
    omega

private theorem bad_sum {X Y : ℕ} {δ T B : ℝ} (hD : 0 < D X) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (ht : T ≤ B * D X) {α : Type} {s : Finset α} {f : α → ℤ}
    (hf : Set.InjOn f (s : Set α)) (hy : ∀ i ∈ s, (f i).natAbs ≤ Y) :
    (∑ i ∈ s, if EulerGood X δ (f i) then (0:ℝ) else 1) * Real.exp (T*δ) ≤
      2 * ((Y:ℝ) * Real.exp (2 * Real.exp B * B) + Real.exp (T*δ)) := by
  let w (n : ℕ) : ℝ := if n = 0 then Real.exp (T*δ) else Real.exp (T * mass (D X) Y n)
  have hw : ∀ n, 0 ≤ w n := fun n => by unfold w; split <;> positivity
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ s, w (f i).natAbs := by
      refine sum_le_sum fun i hi => ?_
      split
      next => rw [zero_mul]; exact hw _
      next h =>
        rw [one_mul]
        unfold w
        split
        next => exact le_rfl
        next hn =>
          have hh : δ ≤ mass (D X) Y (f i).natAbs := le_of_not_ge fun hm =>
            h (mass_good (Int.natAbs_ne_zero.mp hn) (hy i hi) hm)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hT)
    _ ≤ 2 * ∑ n ∈ range (Y+1), w n := sum_abs hf hy w hw
    _ ≤ _ := by
      rw [sum_range_succ']
      simp only [w, Nat.succ_ne_zero, ite_false, ite_true]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (moment hD hT hB ht Y) _) (by norm_num)

private theorem log_bound (X : ℕ) (hD : 0 < D X) :
    Real.log (L X) ≤ 200000 * (D X : ℝ) := by
  have ht : Real.log (L X) / 100000 < (D X:ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (1:ℝ) ≤ D X := by exact_mod_cast hD
  linarith

theorem bad_sum_pow (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ {α : Type} (s : Finset α) (f : α → ℤ),
      Set.InjOn f (s : Set α) → (∀ i ∈ s, |f i| ≤ 100 * (X:ℤ)) →
      (∑ i ∈ s, if EulerGood X δ (f i) then (0:ℝ) else 1) * (L X:ℝ)^r ≤
        (X:ℝ) * L X := by
  let c : ℝ := r / δ
  let B : ℝ := c * 200000
  have hc : 0 ≤ c := by unfold c; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have ht : Tendsto (fun X => (L X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp L_tendsto
  filter_upwards [D_tendsto.eventually (eventually_ge_atTop 1),
    L_tendsto.eventually (eventually_ge_atTop 1), eventually_pow_le 1 r,
    ht.eventually (eventually_ge_atTop (2 * (100 * Real.exp (2 * Real.exp B * B) + 1)))]
      with X hD hL hp hconst
  intro α s f hf hy
  have hL' : (1:ℝ) ≤ L X := by exact_mod_cast hL
  have hsize : (L X:ℝ)^r ≤ X := by
    rw [one_mul] at hp
    exact_mod_cast hp
  let T := c * Real.log (L X)
  have hT : 0 ≤ T := mul_nonneg hc (Real.log_nonneg hL')
  have hTB : T ≤ B * D X := by
    unfold T B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_bound X hD) hc
  have he : Real.exp (T*δ) = (L X:ℝ)^r := by
    have he' : T*δ = (r:ℝ)*Real.log (L X) := by unfold T c; field_simp
    rw [he', Real.exp_nat_mul, Real.exp_log (by linarith)]
  have h := bad_sum (δ := δ) (Y := 100*X) hD hT hB hTB hf fun i hi => by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hy i hi)
    omega
  rw [he, Nat.cast_mul, Nat.cast_ofNat] at h
  apply h.trans
  calc
    _ ≤ 2 * (100 * (X:ℝ) * Real.exp (2 * Real.exp B * B) + X) := by gcongr
    _ = (X:ℝ) * (2 * (100 * Real.exp (2 * Real.exp B * B) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg _)

end EulerMoment

theorem euler_density (J K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ {α : Type} (s : Finset α),
      (X:ℝ) ≤ (s.card:ℝ) * (L X:ℝ)^J → ∀ f : α → ℤ,
      Set.InjOn f (s : Set α) → (∀ i ∈ s, |f i| ≤ 100 * (X:ℤ)) →
      (𝔼 i ∈ s, if EulerGood X δ (f i) then (0:ℝ) else 1) ≤ 1 / (L X:ℝ)^K := by
  filter_upwards [EulerMoment.bad_sum_pow (K+J+1) hδ,
    L_tendsto.eventually (eventually_ge_atTop 1)] with X hb hL
  intro α s hs f hf hy
  by_cases h : s.Nonempty
  · have hcard : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr h)
    have hL' : (0:ℝ) < L X := Nat.cast_pos.mpr hL
    rw [expect_eq_sum_div_card, div_le_div_iff₀ hcard (by positivity), one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < (L X:ℝ)^J * L X by positivity)
    rw [mul_assoc, ← mul_assoc ((L X:ℝ)^K), ← pow_add, ← pow_succ, ← mul_assoc (s.card:ℝ)]
    exact (hb s f hf hy).trans (mul_le_mul_of_nonneg_right hs hL'.le)
  · rw [not_nonempty_iff_eq_empty.mp h, expect_empty]
    positivity

theorem euler_density₂ (J K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ {α β : Type} (s : Finset α) (t : Finset β),
      (X:ℝ) ≤ (t.card:ℝ) * (L X:ℝ)^J → ∀ f : α → β → ℤ,
      (∀ i ∈ s, Set.InjOn (f i) (t : Set β)) →
      (∀ i ∈ s, ∀ j ∈ t, |f i j| ≤ 100 * (X:ℤ)) →
      (𝔼 i ∈ s, 𝔼 j ∈ t, if EulerGood X δ (f i j) then (0:ℝ) else 1) ≤ 1 / (L X:ℝ)^K := by
  filter_upwards [euler_density J K hδ] with X h
  intro α β s t ht f hf hy
  by_cases hs : s.Nonempty
  · exact expect_le hs fun i hi => h t ht (f i) (hf i hi) (hy i hi)
  · rw [not_nonempty_iff_eq_empty.mp hs, expect_empty]
    positivity

end ShortAP

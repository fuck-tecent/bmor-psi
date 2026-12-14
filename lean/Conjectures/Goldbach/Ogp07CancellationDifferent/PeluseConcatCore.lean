import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseConcatStep

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-! ## Section 3: General Multi-Direction Concatenation (`concat_all_dep` & `concat_fourfold`, KKL Prop 6.2) -/

private lemma boxPowR_equiv {a b : ℕ} (e : Fin a ≃ Fin b) (μ : Fin b → DirWeight) (f : ℤ → ℂ) :
    boxPowR (μ ∘ e) f = boxPowR μ f := by
  have h : a = b := by simpa using Fintype.card_congr e
  subst h
  unfold boxPowR
  exact congrArg Complex.re (boxPow_perm e μ f)

private def concatPermB (s q : ℕ) : Fin ((s + q) + (s + (q + 1))) ≃ Fin (((s + q) + (s + q)) + 1) where
  toFun := fun x =>
    if h1 : x.val < s + q then ⟨1 + (s + q) + x.val, by omega⟩
    else if h2 : x.val < (s + q) + s then ⟨1 + (x.val - (s + q)), by omega⟩
    else if h3 : x.val = (s + q) + s then ⟨0, by omega⟩
    else ⟨1 + s + (x.val - ((s + q) + s + 1)), by omega⟩
  invFun := fun y =>
    if h0 : y.val = 0 then ⟨(s + q) + s, by omega⟩
    else if h1 : y.val ≤ s then ⟨(s + q) + (y.val - 1), by omega⟩
    else if h2 : y.val ≤ s + q then ⟨(s + q) + s + (y.val - s), by omega⟩
    else ⟨y.val - (1 + (s + q)), by omega⟩
  left_inv := fun x => by
    ext; dsimp only
    by_cases h1 : x.val < s + q
    · simp only [eq_true h1, ↓reduceDIte, Fin.val_mk]
      have c0 : ¬ (1 + (s + q) + x.val = 0) := by omega
      have c1 : ¬ (1 + (s + q) + x.val ≤ s) := by omega
      have c2 : ¬ (1 + (s + q) + x.val ≤ s + q) := by omega
      simp only [eq_false c0, eq_false c1, eq_false c2, ↓reduceDIte, Fin.val_mk]; omega
    · by_cases h2 : x.val < (s + q) + s
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
        have c0 : ¬ (1 + (x.val - (s + q)) = 0) := by omega
        have c1 : 1 + (x.val - (s + q)) ≤ s := by omega
        simp only [eq_false c0, eq_true c1, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases h3 : x.val = (s + q) + s
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte, Fin.val_mk]; omega
        · simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceDIte, Fin.val_mk]
          have c0 : ¬ (1 + s + (x.val - ((s + q) + s + 1)) = 0) := by omega
          have c1 : ¬ (1 + s + (x.val - ((s + q) + s + 1)) ≤ s) := by omega
          have c2 : 1 + s + (x.val - ((s + q) + s + 1)) ≤ s + q := by omega
          simp only [eq_false c0, eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
  right_inv := fun y => by
    ext; dsimp only
    by_cases h0 : y.val = 0
    · simp only [eq_true h0, ↓reduceDIte, Fin.val_mk]
      have c1 : ¬ ((s + q) + s < s + q) := by omega
      have c2 : ¬ ((s + q) + s < (s + q) + s) := by omega
      simp only [eq_false c1, eq_false c2, ↓reduceDIte, Fin.val_mk]; omega
    · by_cases h1 : y.val ≤ s
      · simp only [eq_false h0, eq_true h1, ↓reduceDIte, Fin.val_mk]
        have c1 : ¬ ((s + q) + (y.val - 1) < s + q) := by omega
        have c2 : (s + q) + (y.val - 1) < (s + q) + s := by omega
        simp only [eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases h2 : y.val ≤ s + q
        · simp only [eq_false h0, eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
          have c1 : ¬ ((s + q) + s + (y.val - s) < s + q) := by omega
          have c2 : ¬ ((s + q) + s + (y.val - s) < (s + q) + s) := by omega
          have c3 : ¬ ((s + q) + s + (y.val - s) = (s + q) + s) := by omega
          simp only [eq_false c1, eq_false c2, eq_false c3, ↓reduceDIte, Fin.val_mk]; omega
        · simp only [eq_false h0, eq_false h1, eq_false h2, ↓reduceDIte, Fin.val_mk]
          have c1 : y.val - (1 + (s + q)) < s + q := by omega
          simp only [eq_true c1, ↓reduceDIte, Fin.val_mk]; omega

private def concatPermL {s q d_dep₀ d0 dK0 d_pass₀ : ℕ} (hp0_sum : d0 + dK0 = d_pass₀)
    (e0 : Fin (d0 + dK0) ≃ Fin d_pass₀) :
    Fin ((d_dep₀ + dK0) + (s + (d0 + q))) ≃ Fin ((s + q) + (d_dep₀ + d_pass₀)) where
  toFun := fun x =>
    if h1 : x.val < d_dep₀ then ⟨(s + q) + x.val, by omega⟩
    else if h2 : x.val < d_dep₀ + dK0 then
      ⟨(s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val, by omega⟩
    else if h3 : x.val < (d_dep₀ + dK0) + s then ⟨x.val - (d_dep₀ + dK0), by omega⟩
    else if h4 : x.val < (d_dep₀ + dK0) + s + d0 then
      ⟨(s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val, by omega⟩
    else ⟨s + (x.val - ((d_dep₀ + dK0) + s + d0)), by omega⟩
  invFun := fun y =>
    if h1 : y.val < s then ⟨(d_dep₀ + dK0) + y.val, by omega⟩
    else if h2 : y.val < s + q then ⟨(d_dep₀ + dK0) + s + d0 + (y.val - s), by omega⟩
    else if h3 : y.val < (s + q) + d_dep₀ then ⟨y.val - (s + q), by omega⟩
    else if hz : (e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val < d0 then
      ⟨(d_dep₀ + dK0) + s + (e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val, by omega⟩
    else ⟨d_dep₀ + ((e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val - d0), by omega⟩
  left_inv := fun x => by
    ext; dsimp only
    by_cases h1 : x.val < d_dep₀
    · simp only [eq_true h1, ↓reduceDIte, Fin.val_mk]
      have c1 : ¬ ((s + q) + x.val < s) := by omega
      have c2 : ¬ ((s + q) + x.val < s + q) := by omega
      have c3 : (s + q) + x.val < (s + q) + d_dep₀ := by omega
      simp only [eq_false c1, eq_false c2, eq_true c3, ↓reduceDIte, Fin.val_mk]; omega
    · by_cases h2 : x.val < d_dep₀ + dK0
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
        have hn1 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < s) := by omega
        have hn2 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < s + q) := by omega
        have hn3 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < (s + q) + d_dep₀) := by omega
        simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
        have harg : (⟨(s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val - ((s + q) + d_dep₀), by omega⟩ : Fin d_pass₀) =
            e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩) := by ext; simp
        simp only [harg, Equiv.symm_apply_apply, Fin.val_natAdd]
        have hge : ¬ (d0 + (x.val - d_dep₀) < d0) := by omega
        simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases h3 : x.val < (d_dep₀ + dK0) + s
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte, Fin.val_mk]
          have c1 : x.val - (d_dep₀ + dK0) < s := by omega
          simp only [eq_true c1, ↓reduceDIte, Fin.val_mk]; omega
        · by_cases h4 : x.val < (d_dep₀ + dK0) + s + d0
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte, Fin.val_mk]
            have hn1 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < s) := by omega
            have hn2 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < s + q) := by omega
            have hn3 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < (s + q) + d_dep₀) := by omega
            simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
            have harg : (⟨(s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val - ((s + q) + d_dep₀), by omega⟩ : Fin d_pass₀) =
                e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩) := by ext; simp
            simp only [harg, Equiv.symm_apply_apply, Fin.val_castAdd]
            have hlt : x.val - ((d_dep₀ + dK0) + s) < d0 := by omega
            simp only [eq_true hlt, ↓reduceDIte, Fin.val_mk]; omega
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte, Fin.val_mk]
            have c1 : ¬ (s + (x.val - ((d_dep₀ + dK0) + s + d0)) < s) := by omega
            have c2 : s + (x.val - ((d_dep₀ + dK0) + s + d0)) < s + q := by omega
            simp only [eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
  right_inv := fun y => by
    let toF : Fin (((d_dep₀ + dK0) + (s + (d0 + q)))) → Fin ((s + q) + (d_dep₀ + d_pass₀)) := fun x =>
      if h1 : x.val < d_dep₀ then ⟨(s + q) + x.val, by omega⟩
      else if h2 : x.val < d_dep₀ + dK0 then
        ⟨(s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val, by omega⟩
      else if h3 : x.val < (d_dep₀ + dK0) + s then ⟨x.val - (d_dep₀ + dK0), by omega⟩
      else if h4 : x.val < (d_dep₀ + dK0) + s + d0 then
        ⟨(s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val, by omega⟩
      else ⟨s + (x.val - ((d_dep₀ + dK0) + s + d0)), by omega⟩
    let invF : Fin ((s + q) + (d_dep₀ + d_pass₀)) → Fin (((d_dep₀ + dK0) + (s + (d0 + q)))) := fun y =>
      if h1 : y.val < s then ⟨(d_dep₀ + dK0) + y.val, by omega⟩
      else if h2 : y.val < s + q then ⟨(d_dep₀ + dK0) + s + d0 + (y.val - s), by omega⟩
      else if h3 : y.val < (s + q) + d_dep₀ then ⟨y.val - (s + q), by omega⟩
      else if hz : (e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val < d0 then
        ⟨(d_dep₀ + dK0) + s + (e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val, by omega⟩
      else ⟨d_dep₀ + ((e0.symm ⟨y.val - ((s + q) + d_dep₀), by omega⟩).val - d0), by omega⟩
    have hleft : ∀ x, invF (toF x) = x := fun x => by
      ext; dsimp only [toF, invF]
      by_cases h1 : x.val < d_dep₀
      · simp only [eq_true h1, ↓reduceDIte, Fin.val_mk]
        have c1 : ¬ ((s + q) + x.val < s) := by omega
        have c2 : ¬ ((s + q) + x.val < s + q) := by omega
        have c3 : (s + q) + x.val < (s + q) + d_dep₀ := by omega
        simp only [eq_false c1, eq_false c2, eq_true c3, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases h2 : x.val < d_dep₀ + dK0
        · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
          have hn1 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < s) := by omega
          have hn2 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < s + q) := by omega
          have hn3 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val < (s + q) + d_dep₀) := by omega
          simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
          have harg : (⟨(s + q) + d_dep₀ + (e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩)).val - ((s + q) + d_dep₀), by omega⟩ : Fin d_pass₀) =
              e0 (Fin.natAdd d0 ⟨x.val - d_dep₀, by omega⟩) := by ext; simp
          simp only [harg, Equiv.symm_apply_apply, Fin.val_natAdd]
          have hge : ¬ (d0 + (x.val - d_dep₀) < d0) := by omega
          simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
        · by_cases h3 : x.val < (d_dep₀ + dK0) + s
          · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte, Fin.val_mk]
            have c1 : x.val - (d_dep₀ + dK0) < s := by omega
            simp only [eq_true c1, ↓reduceDIte, Fin.val_mk]; omega
          · by_cases h4 : x.val < (d_dep₀ + dK0) + s + d0
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte, Fin.val_mk]
              have hn1 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < s) := by omega
              have hn2 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < s + q) := by omega
              have hn3 : ¬ ((s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val < (s + q) + d_dep₀) := by omega
              simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
              have harg : (⟨(s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩)).val - ((s + q) + d_dep₀), by omega⟩ : Fin d_pass₀) =
                  e0 (Fin.castAdd dK0 ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩) := by ext; simp
              simp only [harg, Equiv.symm_apply_apply, Fin.val_castAdd]
              have hlt : x.val - ((d_dep₀ + dK0) + s) < d0 := by omega
              simp only [eq_true hlt, ↓reduceDIte, Fin.val_mk]; omega
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte, Fin.val_mk]
              have c1 : ¬ (s + (x.val - ((d_dep₀ + dK0) + s + d0)) < s) := by omega
              have c2 : s + (x.val - ((d_dep₀ + dK0) + s + d0)) < s + q := by omega
              simp only [eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
    have hinj : Function.Injective toF := fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h]
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp; omega⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact congrArg toF (hleft x)

private def concatPermR {d_dep₀ d_dep₁ d01 dK0 dK1 d_pass₁ : ℕ} (hp1_sum : d01 + dK1 = d_pass₁)
    (e1 : Fin (d01 + dK1) ≃ Fin d_pass₁) :
    Fin (((d_dep₀ + d_dep₁) + d01) + (dK0 + dK1)) ≃ Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁)) where
  toFun := fun x =>
    if h1 : x.val < d_dep₀ then ⟨x.val, by omega⟩
    else if h2 : x.val < d_dep₀ + d_dep₁ then ⟨(d_dep₀ + dK0) + (x.val - d_dep₀), by omega⟩
    else if h3 : x.val < (d_dep₀ + d_dep₁) + d01 then
      ⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val, by omega⟩
    else if h4 : x.val < ((d_dep₀ + d_dep₁) + d01) + dK0 then ⟨d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)), by omega⟩
    else ⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val, by omega⟩
  invFun := fun y =>
    if h1 : y.val < d_dep₀ then ⟨y.val, by omega⟩
    else if h2 : y.val < d_dep₀ + dK0 then ⟨((d_dep₀ + d_dep₁) + d01) + (y.val - d_dep₀), by omega⟩
    else if h3 : y.val < (d_dep₀ + dK0) + d_dep₁ then ⟨d_dep₀ + (y.val - (d_dep₀ + dK0)), by omega⟩
    else if hz : (e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val < d01 then
      ⟨(d_dep₀ + d_dep₁) + (e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val, by omega⟩
    else ⟨((d_dep₀ + d_dep₁) + d01) + dK0 + ((e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val - d01), by omega⟩
  left_inv := fun x => by
    ext; dsimp only
    by_cases h1 : x.val < d_dep₀
    · simp only [eq_true h1, ↓reduceDIte, Fin.val_mk]
    · by_cases h2 : x.val < d_dep₀ + d_dep₁
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
        have c1 : ¬ ((d_dep₀ + dK0) + (x.val - d_dep₀) < d_dep₀) := by omega
        have c2 : ¬ ((d_dep₀ + dK0) + (x.val - d_dep₀) < d_dep₀ + dK0) := by omega
        have c3 : (d_dep₀ + dK0) + (x.val - d_dep₀) < (d_dep₀ + dK0) + d_dep₁ := by omega
        simp only [eq_false c1, eq_false c2, eq_true c3, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases h3 : x.val < (d_dep₀ + d_dep₁) + d01
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte, Fin.val_mk]
          have hn1 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < d_dep₀) := by omega
          have hn2 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < d_dep₀ + dK0) := by omega
          have hn3 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < (d_dep₀ + dK0) + d_dep₁) := by omega
          simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
          have harg : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩ : Fin d_pass₁) =
              e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩) := by ext; simp
          simp only [harg, Equiv.symm_apply_apply, Fin.val_castAdd]
          have hlt : x.val - (d_dep₀ + d_dep₁) < d01 := by omega
          simp only [eq_true hlt, ↓reduceDIte, Fin.val_mk]; omega
        · by_cases h4 : x.val < ((d_dep₀ + d_dep₁) + d01) + dK0
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte, Fin.val_mk]
            have c1 : ¬ (d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)) < d_dep₀) := by omega
            have c2 : d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)) < d_dep₀ + dK0 := by omega
            simp only [eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte, Fin.val_mk]
            have hn1 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < d_dep₀) := by omega
            have hn2 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < d_dep₀ + dK0) := by omega
            have hn3 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < (d_dep₀ + dK0) + d_dep₁) := by omega
            simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
            have harg : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩ : Fin d_pass₁) =
                e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩) := by ext; simp
            simp only [harg, Equiv.symm_apply_apply, Fin.val_natAdd]
            have hge : ¬ (d01 + (x.val - (((d_dep₀ + d_dep₁) + d01) + dK0)) < d01) := by omega
            simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
  right_inv := fun y => by
    let toF : Fin (((d_dep₀ + d_dep₁) + d01) + (dK0 + dK1)) → Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁)) := fun x =>
      if h1 : x.val < d_dep₀ then ⟨x.val, by omega⟩
      else if h2 : x.val < d_dep₀ + d_dep₁ then ⟨(d_dep₀ + dK0) + (x.val - d_dep₀), by omega⟩
      else if h3 : x.val < (d_dep₀ + d_dep₁) + d01 then
        ⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val, by omega⟩
      else if h4 : x.val < ((d_dep₀ + d_dep₁) + d01) + dK0 then ⟨d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)), by omega⟩
      else ⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val, by omega⟩
    let invF : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁)) → Fin (((d_dep₀ + d_dep₁) + d01) + (dK0 + dK1)) := fun y =>
      if h1 : y.val < d_dep₀ then ⟨y.val, by omega⟩
      else if h2 : y.val < d_dep₀ + dK0 then ⟨((d_dep₀ + d_dep₁) + d01) + (y.val - d_dep₀), by omega⟩
      else if h3 : y.val < (d_dep₀ + dK0) + d_dep₁ then ⟨d_dep₀ + (y.val - (d_dep₀ + dK0)), by omega⟩
      else if hz : (e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val < d01 then
        ⟨(d_dep₀ + d_dep₁) + (e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val, by omega⟩
      else ⟨((d_dep₀ + d_dep₁) + d01) + dK0 + ((e1.symm ⟨y.val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩).val - d01), by omega⟩
    have hleft : ∀ x, invF (toF x) = x := fun x => by
      ext; dsimp only [toF, invF]
      by_cases h1 : x.val < d_dep₀
      · simp only [eq_true h1, ↓reduceDIte, Fin.val_mk]
      · by_cases h2 : x.val < d_dep₀ + d_dep₁
        · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_mk]
          have c1 : ¬ ((d_dep₀ + dK0) + (x.val - d_dep₀) < d_dep₀) := by omega
          have c2 : ¬ ((d_dep₀ + dK0) + (x.val - d_dep₀) < d_dep₀ + dK0) := by omega
          have c3 : (d_dep₀ + dK0) + (x.val - d_dep₀) < (d_dep₀ + dK0) + d_dep₁ := by omega
          simp only [eq_false c1, eq_false c2, eq_true c3, ↓reduceDIte, Fin.val_mk]; omega
        · by_cases h3 : x.val < (d_dep₀ + d_dep₁) + d01
          · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte, Fin.val_mk]
            have hn1 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < d_dep₀) := by omega
            have hn2 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < d_dep₀ + dK0) := by omega
            have hn3 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val < (d_dep₀ + dK0) + d_dep₁) := by omega
            simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
            have harg : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩)).val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩ : Fin d_pass₁) =
                e1 (Fin.castAdd dK1 ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩) := by ext; simp
            simp only [harg, Equiv.symm_apply_apply, Fin.val_castAdd]
            have hlt : x.val - (d_dep₀ + d_dep₁) < d01 := by omega
            simp only [eq_true hlt, ↓reduceDIte, Fin.val_mk]; omega
          · by_cases h4 : x.val < ((d_dep₀ + d_dep₁) + d01) + dK0
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte, Fin.val_mk]
              have c1 : ¬ (d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)) < d_dep₀) := by omega
              have c2 : d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)) < d_dep₀ + dK0 := by omega
              simp only [eq_false c1, eq_true c2, ↓reduceDIte, Fin.val_mk]; omega
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte, Fin.val_mk]
              have hn1 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < d_dep₀) := by omega
              have hn2 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < d_dep₀ + dK0) := by omega
              have hn3 : ¬ ((d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val < (d_dep₀ + dK0) + d_dep₁) := by omega
              simp only [eq_false hn1, eq_false hn2, eq_false hn3, ↓reduceDIte]
              have harg : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩)).val - ((d_dep₀ + dK0) + d_dep₁), by omega⟩ : Fin d_pass₁) =
                  e1 (Fin.natAdd d01 ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩) := by ext; simp
              simp only [harg, Equiv.symm_apply_apply, Fin.val_natAdd]
              have hge : ¬ (d01 + (x.val - (((d_dep₀ + d_dep₁) + d01) + dK0)) < d01) := by omega
              simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
    have hinj : Function.Injective toF := fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h]
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp; omega⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact congrArg toF (hleft x)

/-- Sum of product weights over a `Fintype.piFinset` of `DirWeight` supports equals `1`. -/
private lemma sum_piFinset_dirWeight_eq_one :
    ∀ {t : ℕ} (μ : Fin t → DirWeight),
      ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp), ∏ i, (μ i).w (h i) = 1
  | 0, μ => by
    have hpi0 : Fintype.piFinset (fun i : Fin 0 => (μ i).supp) = {Fin.elim0} := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ i => Fin.elim0 i⟩
    rw [hpi0, Finset.sum_singleton]
    simp
  | t + 1, μ => by
    let E : (Fin (t + 1) → ℤ) ≃ ℤ × (Fin t → ℤ) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun ⟨a, u⟩ => by ext <;> simp [Fin.tail_cons] }
    have hpi : Fintype.piFinset (fun i : Fin (t + 1) => (μ i).supp) =
        ((μ 0).supp ×ˢ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp)).map E.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
      · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ i
        cases i using Fin.cases with
        | zero => simpa [E] using ha
        | succ j => simpa [E] using hu j
    rw [hpi, Finset.sum_map, Finset.sum_product]
    have hterm : ∀ a u, (∏ i : Fin (t + 1), (μ i).w (E.symm.toEmbedding (a, u) i)) =
        (μ 0).w a * ∏ i : Fin t, (μ i.succ).w (u i) := fun a u => by
      rw [Fin.prod_univ_succ]; simp [E]
    simp_rw [hterm, ← Finset.mul_sum, sum_piFinset_dirWeight_eq_one, mul_one]
    exact (μ 0).sum_eq_one

/-- Pull outer `DirWeight` coordinates out of `boxPowR` using `boxPow_append`. -/
lemma boxPowR_append_eq {k m : ℕ} (μ : Fin k → DirWeight) (ν : Fin m → DirWeight) (f : ℤ → ℂ) :
    boxPowR (Fin.append μ ν) f =
      ∑ h₁ ∈ Fintype.piFinset (fun i => (μ i).supp),
      ∑ h₁' ∈ Fintype.piFinset (fun i => (μ i).supp),
        (∏ i : Fin k, (μ i).w (h₁ i) * (μ i).w (h₁' i)) *
          boxPowR ν (deltaPrimeVec h₁ h₁' f) := by
  unfold boxPowR
  rw [boxPow_append, Complex.re_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h₁' _ => ?_
  rw [Complex.re_ofReal_mul]

/-- **KKL Proposition 6.2 (`concat_all_dep`)**: Concatenate all `s` `i`-dependent directions `H i` into
    differences `(H (v a) j).sub (H (v b) j)` with `a ≠ b`, duplicating passive `q` directions `K i`. -/
theorem concat_all_dep : ∀ (s q : ℕ),
    ∃ (m d_dep d_pass exp C_exp : ℕ)
      (depSpec : Fin d_dep → Fin s × Fin m × Fin m)
      (passSpec : Fin d_pass → Fin q × Fin m),
      1 ≤ m ∧ 1 ≤ exp ∧
      (∀ k : Fin d_dep, (depSpec k).2.1 ≠ (depSpec k).2.2) ∧
      (∀ j : Fin s, ∃ k : Fin d_dep, (depSpec k).1 = j) ∧
      (∀ u : Fin q, ∃ k : Fin d_pass, (passSpec k).1 = u) ∧
      ∀ {α : Type*} {N : ℕ}, 1 ≤ N → ∀ {A : ℝ}, 1 ≤ A →
        ∀ (I : Finset α), I.Nonempty →
        ∀ (H : α → Fin s → DirWeight) (K : α → Fin q → DirWeight)
          {f : ℤ → ℂ}, SuppTriple N A f →
        ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp ≤
          A ^ C_exp *
            (((I.card : ℝ) ^ m)⁻¹ *
              ∑ v ∈ Fintype.piFinset (fun _ : Fin m => I),
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun k : Fin d_dep =>
                      (H (v (depSpec k).2.1) (depSpec k).1).sub (H (v (depSpec k).2.2) (depSpec k).1))
                    (fun u : Fin d_pass => K (v (passSpec u).2) (passSpec u).1)) f) := by
  intro s
  induction s with
  | zero =>
    intro q
    refine ⟨1, 0, q, 1, 0, Fin.elim0, fun u => (u, 0), le_rfl, le_rfl,
      fun k => Fin.elim0 k, fun j => Fin.elim0 j, fun u => ⟨u, rfl⟩, ?_⟩
    intro α N _ A _ I _ H K f _
    simp only [pow_one, pow_zero, one_mul]
    let E1 : (Fin 1 → α) ≃ α :=
      { toFun := fun v => v 0
        invFun := fun a _ => a
        left_inv := fun v => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    have hpi1 : Fintype.piFinset (fun _ : Fin 1 => I) = I.map E1.symm.toEmbedding := by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun hv => ⟨v 0, hv 0, by ext i; fin_cases i; rfl⟩,
        fun ⟨a, ha, h⟩ i => by subst h; fin_cases i; exact ha⟩
    rw [hpi1, Finset.sum_map]
    refine le_of_eq (congrArg (((I.card : ℝ)⁻¹) * ·) (Finset.sum_congr rfl fun i _ => ?_))
    refine congrArg (((N : ℝ)⁻¹) * ·) (congrArg (fun ν => boxPowR ν f) ?_)
    ext u
    dsimp only [Equiv.toEmbedding_apply, E1, Equiv.coe_fn_symm_mk]
    cases u using Fin.addCases with
    | left a => exact Fin.elim0 a
    | right b => rw [Fin.append_right, Fin.append_right]
  | succ s ih =>
    intro q
    -- Stage 1: apply `ih (q + 1)` to `i₀`; Stage 2: apply `ih (d_p0_diff + q)` to `i₁`!
    obtain ⟨m₀, d_dep₀, d_pass₀, exp₀, C₀, dep₀, pass₀, hm₀, hexp₀, hne₀, hsurj_d₀, hsurj_p₀, hbound₀⟩ :=
      ih (q + 1)
    -- Split `pass₀` into entries pointing to index `0` (which is `(H i₁ 0).sub (H i₀ 0)`) and entries `u.succ` (pointing to `K i₀ u`)!
    let idx0List : List (Fin d_pass₀) := (List.finRange d_pass₀).filter (fun k => decide ((pass₀ k).1.val = 0))
    let idxKList : List (Fin d_pass₀) := (List.finRange d_pass₀).filter (fun k => decide ((pass₀ k).1.val ≠ 0))
    let d0 : ℕ := idx0List.length
    let dK0 : ℕ := idxKList.length
    have hd0_pos : 1 ≤ d0 := by
      obtain ⟨k, hk⟩ := hsurj_p₀ (0 : Fin (q + 1))
      have hmem : k ∈ idx0List := List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hk]⟩
      exact List.length_pos_of_mem hmem
    obtain ⟨m₁, d_dep₁, d_pass₁, exp₁, C₁, dep₁, pass₁, hm₁, hexp₁, hne₁, hsurj_d₁, hsurj_p₁, hbound₁⟩ :=
      ih (d0 + q)
    -- Split `pass₁` into `idx1DiffList` (first `d0` coords: `(H i₁ 0).sub (H i_{0, ε} 0)`) and `idx1KList` (last `q` coords: `K i₁ u`)!
    let idx1DiffList : List (Fin d_pass₁) := (List.finRange d_pass₁).filter (fun k => decide ((pass₁ k).1.val < d0))
    let idx1KList : List (Fin d_pass₁) := (List.finRange d_pass₁).filter (fun k => decide (d0 ≤ (pass₁ k).1.val))
    let d01 : ℕ := idx1DiffList.length
    let dK1 : ℕ := idx1KList.length
    -- Total indices: `m := m₀ + m₁`, total dep directions: `d_dep₀ + d_dep₁ + d01`, total pass directions: `dK0 + dK1`!
    let m : ℕ := m₀ + m₁
    let d_dep : ℕ := (d_dep₀ + d_dep₁) + d01
    let d_pass : ℕ := dK0 + dK1
    let depSpec : Fin d_dep → Fin (s + 1) × Fin m × Fin m :=
      Fin.append
        (Fin.append
          (fun k : Fin d_dep₀ => ((dep₀ k).1.succ, Fin.castAdd m₁ (dep₀ k).2.1, Fin.castAdd m₁ (dep₀ k).2.2))
          (fun k : Fin d_dep₁ => ((dep₁ k).1.succ, Fin.natAdd m₀ (dep₁ k).2.1, Fin.natAdd m₀ (dep₁ k).2.2)))
        (fun k : Fin d01 =>
          let pk := idx1DiffList.get k
          have hlt : (pass₁ pk).1.val < d0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
          let k0 := idx0List.get ⟨(pass₁ pk).1.val, hlt⟩
          ((0 : Fin (s + 1)), Fin.natAdd m₀ (pass₁ pk).2, Fin.castAdd m₁ (pass₀ k0).2))
    let passSpec : Fin d_pass → Fin q × Fin m :=
      Fin.append
        (fun k : Fin dK0 =>
          let pk := idxKList.get k
          have hne : (pass₀ pk).1.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
          (⟨(pass₀ pk).1.val - 1, by have := (pass₀ pk).1.isLt; omega⟩, Fin.castAdd m₁ (pass₀ pk).2))
        (fun k : Fin dK1 =>
          let pk := idx1KList.get k
          have hge : d0 ≤ (pass₁ pk).1.val := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
          (⟨(pass₁ pk).1.val - d0, by have := (pass₁ pk).1.isLt; omega⟩, Fin.natAdd m₀ (pass₁ pk).2))
    let exp_step : ℕ := 2 ^ (2 * (s + q) + 1)
    let C_step : ℕ := 2 ^ (2 * (s + q)) - 1
    let exp_tot : ℕ := exp_step * exp₀ * exp₁
    let C_tot : ℕ := C_step * exp₀ * exp₁ + C₀ * exp₁ + C₁
    refine ⟨m, d_dep, d_pass, exp_tot, C_tot, depSpec, passSpec,
      by omega, Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by norm_num)) hexp₀) hexp₁, ?_, ?_, ?_, ?_⟩
    · -- All `depSpec` pairs are distinct!
      intro k
      cases k using Fin.addCases with
      | left k01 =>
        cases k01 using Fin.addCases with
        | left k0 =>
          simp only [depSpec, Fin.append_left]
          intro h; exact hne₀ k0 (Fin.ext (by simpa using congrArg Fin.val h))
        | right k1 =>
          simp only [depSpec, Fin.append_left, Fin.append_right]
          intro h; exact hne₁ k1 (Fin.ext (by simpa using congrArg Fin.val h))
      | right k01 =>
        simp only [depSpec, Fin.append_right]
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hlt : (pass₁ (idx1DiffList.get k01)).1.val < d0 :=
          of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k01)).2
        have := (pass₀ (idx0List.get ⟨(pass₁ (idx1DiffList.get k01)).1.val, hlt⟩)).2.isLt
        omega
    · -- Surjectivity onto `Fin (s + 1)`
      intro j
      cases j using Fin.cases with
      | zero =>
        obtain ⟨pk, hpk⟩ := hsurj_p₁ ⟨0, by omega⟩
        have hmem : pk ∈ idx1DiffList := List.mem_filter.mpr ⟨List.mem_finRange pk, by simp [hpk]; omega⟩
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
        refine ⟨Fin.natAdd (d_dep₀ + d_dep₁) k, ?_⟩
        simp only [depSpec, Fin.append_right]
      | succ j' =>
        obtain ⟨k0, hk0⟩ := hsurj_d₀ j'
        refine ⟨Fin.castAdd d01 (Fin.castAdd d_dep₁ k0), ?_⟩
        simp only [depSpec, Fin.append_left, hk0]
    · -- Surjectivity onto `Fin q`
      intro u
      obtain ⟨pk, hpk⟩ := hsurj_p₀ u.succ
      have hmem : pk ∈ idxKList := List.mem_filter.mpr ⟨List.mem_finRange pk, by simp [hpk]⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      refine ⟨Fin.castAdd dK1 k, ?_⟩
      simp only [passSpec, Fin.append_left, hk, hpk, Fin.val_succ, Nat.add_sub_cancel]
    · -- Main analytic inequality!
      intro α N hN A hA I hI H K f hf
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
      have hAnn : 0 ≤ A := by linarith
      -- Step A: Apply `concat_step` to peel `H i 0` off `Fin.append (H i) (K i)`!
      let K_all : α → Fin (s + q) → DirWeight := fun i => Fin.append (Fin.tail (H i)) (K i)
      have hcons_eq : ∀ i : α,
          boxPowR (Fin.append (H i) (K i)) f =
          boxPowR (Fin.cons (α := fun _ => DirWeight) (H i 0) (K_all i)) f := by
        intro i
        let eC := finCongr (by omega : (s + 1) + q = (s + q) + 1)
        have hcomp : Fin.append (H i) (K i) =
            (Fin.cons (α := fun _ => DirWeight) (H i 0) (K_all i)) ∘ eC := by
          ext j
          simp only [Function.comp_apply, eC, finCongr_apply]
          cases j using Fin.addCases with
          | left a =>
            cases a using Fin.cases with
            | zero =>
              have h0 : Fin.cast (by omega : (s + 1) + q = (s + q) + 1) (Fin.castAdd q (0 : Fin (s + 1))) = 0 := by
                ext; simp
              rw [h0, Fin.append_left, Fin.cons_zero]
            | succ a' =>
              have hcast : Fin.cast (by omega : (s + 1) + q = (s + q) + 1) (Fin.castAdd q a'.succ) =
                  (Fin.castAdd q a').succ := by ext; simp
              rw [hcast, Fin.append_left, Fin.cons_succ]
              simp [K_all, Fin.append_left, Fin.tail]
          | right b =>
            have hcast : Fin.cast (by omega : (s + 1) + q = (s + q) + 1) (Fin.natAdd (s + 1) b) =
                (Fin.natAdd s b).succ := by ext; simp; omega
            rw [hcast, Fin.append_right, Fin.cons_succ]
            simp [K_all, Fin.append_right]
        rw [hcomp, boxPowR_equiv eC]
      have hstepA := concat_step hN hA I hI (fun i => H i 0) K_all hf
      simp_rw [← hcons_eq] at hstepA
      -- Step B: Hold `i₁` fixed; pull `K_all i₁` outside via `boxPowR_append_eq`, apply `hbound₀` to `i₀`!
      have hstepB :
          (((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
            (N : ℝ)⁻¹ * boxPowR
              (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                (Fin.append (K_all i₀) (K_all i₁))) f) ^ exp₀ ≤
          A ^ C₀ * (((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
            ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) := by
        -- Swap `i₀, i₁`, Jensen in `i₁`, then pull `K_all i₁` outside and Jensen in `h, h'`, then apply `hbound₀`!
        rw [Finset.sum_comm]
        have hI_split : ((I.card : ℝ) ^ 2)⁻¹ = (I.card : ℝ)⁻¹ * (I.card : ℝ)⁻¹ := by rw [sq, mul_inv]
        have hrew_lhs :
            ((I.card : ℝ) ^ 2)⁻¹ * ∑ i₁ ∈ I, ∑ i₀ ∈ I,
              (N : ℝ)⁻¹ * boxPowR
                (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                  (Fin.append (K_all i₀) (K_all i₁))) f =
            (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (I.card : ℝ)⁻¹ * ∑ i₀ ∈ I,
              (N : ℝ)⁻¹ * boxPowR
                (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                  (Fin.append (K_all i₀) (K_all i₁))) f := by
          rw [hI_split, mul_assoc, Finset.mul_sum]
        rw [hrew_lhs]
        have hj1 :
            ((I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (I.card : ℝ)⁻¹ * ∑ i₀ ∈ I,
              (N : ℝ)⁻¹ * boxPowR
                (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                  (Fin.append (K_all i₀) (K_all i₁))) f) ^ exp₀ ≤
            (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I,
              ((I.card : ℝ)⁻¹ * ∑ i₀ ∈ I,
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                    (Fin.append (K_all i₀) (K_all i₁))) f) ^ exp₀ := by
          have hprob : ∑ _i₁ ∈ I, (I.card : ℝ)⁻¹ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hIpos)]
          have hj := sum_mul_pow_le_of_prob I (fun _ => (I.card : ℝ)⁻¹) (fun _ _ => by positivity) hprob
            (fun i₁ => (I.card : ℝ)⁻¹ * ∑ i₀ ∈ I,
              (N : ℝ)⁻¹ * boxPowR
                (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                  (Fin.append (K_all i₀) (K_all i₁))) f)
            (fun i₁ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i₀ _ =>
              mul_nonneg (by positivity) (boxPow_real_nonneg (Nat.succ_pos _) _ hf.2.choose_spec.2.2).2))
            exp₀
          simpa [← Finset.mul_sum] using hj
        refine hj1.trans ?_
        have hpow_m0 : ((I.card : ℝ) ^ (m₀ + 1))⁻¹ = (I.card : ℝ)⁻¹ * ((I.card : ℝ) ^ m₀)⁻¹ := by
          rw [pow_succ, mul_inv]; ring
        have hrhs_B :
            A ^ C₀ * (((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
              ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (Fin.append (Fin.tail (H i₁)) (K i₁))
                    (Fin.append
                      (fun k : Fin d_dep₀ =>
                        (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                      (fun k : Fin d_pass₀ =>
                        (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                          (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) =
            (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I,
              A ^ C₀ * (((I.card : ℝ) ^ m₀)⁻¹ *
                ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
                  (N : ℝ)⁻¹ * boxPowR
                    (Fin.append
                      (Fin.append (Fin.tail (H i₁)) (K i₁))
                      (Fin.append
                        (fun k : Fin d_dep₀ =>
                          (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                        (fun k : Fin d_pass₀ =>
                          (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                            (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) := by
          rw [hpow_m0, mul_left_comm (A ^ C₀), ← mul_assoc, mul_assoc (I.card : ℝ)⁻¹, mul_assoc (I.card : ℝ)⁻¹]
          refine congrArg (((I.card : ℝ)⁻¹) * ·) ?_
          rw [mul_comm ((I.card : ℝ) ^ m₀)⁻¹ (A ^ C₀), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => by rw [mul_assoc]
        rw [hrhs_B]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₁ _ => ?_) (by positivity)
        -- For fixed `i₁`, permute `cons (diff) (append (K_all i₀) (K_all i₁))` to `append (K_all i₁) (append (tail H i₀) (cons (diff) (K i₀)))`!
        let H₀ : α → Fin s → DirWeight := fun i₀ => Fin.tail (H i₀)
        let K₀ : α → Fin (q + 1) → DirWeight := fun i₀ =>
          Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0)) (K i₀)
        have hperm_i0 : ∀ i₀ : α,
            boxPowR (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
              (Fin.append (K_all i₀) (K_all i₁))) f =
            boxPowR (Fin.append (K_all i₁) (Fin.append (H₀ i₀) (K₀ i₀))) f := by
          intro i₀
          let e := concatPermB s q
          have hcomp :
              Fin.append (K_all i₁) (Fin.append (H₀ i₀) (K₀ i₀)) =
              (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                (Fin.append (K_all i₀) (K_all i₁))) ∘ e := by
            ext x
            dsimp only [Function.comp_apply, e, concatPermB, Equiv.coe_fn_mk]
            by_cases h1 : x.val < s + q
            · simp only [eq_true h1, ↓reduceDIte]
              have hx : x = Fin.castAdd (s + (q + 1)) ⟨x.val, h1⟩ := by ext; rfl
              have hy : (⟨1 + (s + q) + x.val, by omega⟩ : Fin (((s + q) + (s + q)) + 1)) =
                  (Fin.natAdd (s + q) ⟨x.val, h1⟩).succ := by ext; simp; omega
              conv_lhs => rw [hx]
              conv_rhs => rw [hy]
              rw [Fin.append_left, Fin.cons_succ, Fin.append_right]
            · by_cases h2 : x.val < (s + q) + s
              · simp only [eq_false h1, eq_true h2, ↓reduceDIte]
                let j : Fin s := ⟨x.val - (s + q), by omega⟩
                have hx : x = Fin.natAdd (s + q) (Fin.castAdd (q + 1) j) := by ext; simp [j]; omega
                have hy : (⟨1 + (x.val - (s + q)), by omega⟩ : Fin (((s + q) + (s + q)) + 1)) =
                    (Fin.castAdd (s + q) (Fin.castAdd q j)).succ := by ext; simp [j]; omega
                conv_lhs => rw [hx]
                conv_rhs => rw [hy]
                rw [Fin.append_right, Fin.append_left, Fin.cons_succ, Fin.append_left]
                simp [K_all, H₀, Fin.append_left]
              · by_cases h3 : x.val = (s + q) + s
                · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte]
                  have hx : x = Fin.natAdd (s + q) (Fin.natAdd s (0 : Fin (q + 1))) := by ext; simp [h3]
                  have hy : (⟨0, by omega⟩ : Fin (((s + q) + (s + q)) + 1)) = 0 := rfl
                  conv_lhs => rw [hx]
                  conv_rhs => rw [hy]
                  rw [Fin.append_right, Fin.append_right, Fin.cons_zero]
                  simp [K₀]
                · simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceDIte]
                  let u : Fin q := ⟨x.val - ((s + q) + s + 1), by omega⟩
                  have hx : x = Fin.natAdd (s + q) (Fin.natAdd s u.succ) := by ext; simp [u]; omega
                  have hy : (⟨1 + s + (x.val - ((s + q) + s + 1)), by omega⟩ : Fin (((s + q) + (s + q)) + 1)) =
                      (Fin.castAdd (s + q) (Fin.natAdd s u)).succ := by ext; simp [u]; omega
                  conv_lhs => rw [hx]
                  conv_rhs => rw [hy]
                  rw [Fin.append_right, Fin.append_right, Fin.cons_succ, Fin.append_left]
                  simp [K_all, K₀, Fin.append_right]
          rw [hcomp, boxPowR_equiv e]
        -- Swap `∑ i₀` inside `∑ h₁, ∑ h₁'`, apply Jensen in `(h₁, h₁')`, then apply `hbound₀`!
        let P1 := Fintype.piFinset (fun j : Fin (s + q) => (K_all i₁ j).supp)
        let W1 : (Fin (s + q) → ℤ) × (Fin (s + q) → ℤ) → ℝ :=
          fun p => ∏ j : Fin (s + q), (K_all i₁ j).w (p.1 j) * (K_all i₁ j).w (p.2 j)
        have hrew_i0 : ∀ i₀ : α,
            boxPowR
              (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                (Fin.append (K_all i₀) (K_all i₁))) f =
            ∑ h₁ ∈ P1, ∑ h₁' ∈ P1, W1 (h₁, h₁') *
              boxPowR (Fin.append (H₀ i₀) (K₀ i₀)) (deltaPrimeVec h₁ h₁' f) := fun i₀ => by
          rw [hperm_i0 i₀, boxPowR_append_eq]
        simp_rw [hrew_i0]
        have hW1_nn : ∀ p ∈ P1 ×ˢ P1, 0 ≤ W1 p := fun p _ =>
          Finset.prod_nonneg fun j _ => mul_nonneg ((K_all i₁ j).nonneg _) ((K_all i₁ j).nonneg _)
        have hW1_sum : ∑ p ∈ P1 ×ˢ P1, W1 p = 1 := by
          rw [Finset.sum_product]
          have h1 : ∀ h₁ h₁' : Fin (s + q) → ℤ,
              W1 (h₁, h₁') = (∏ j : Fin (s + q), (K_all i₁ j).w (h₁ j)) *
                (∏ j : Fin (s + q), (K_all i₁ j).w (h₁' j)) := fun _ _ => Finset.prod_mul_distrib
          simp_rw [h1, ← Finset.sum_mul_sum]
          dsimp only [P1]
          rw [sum_piFinset_dirWeight_eq_one, mul_one]
        have hswap_h :
            (I.card : ℝ)⁻¹ * ∑ i₀ ∈ I, (N : ℝ)⁻¹ *
              ∑ h₁ ∈ P1, ∑ h₁' ∈ P1, W1 (h₁, h₁') *
                boxPowR (Fin.append (H₀ i₀) (K₀ i₀)) (deltaPrimeVec h₁ h₁' f) =
            ∑ p ∈ P1 ×ˢ P1, W1 p *
              ((I.card : ℝ)⁻¹ * ∑ i₀ ∈ I, (N : ℝ)⁻¹ *
                boxPowR (Fin.append (H₀ i₀) (K₀ i₀)) (deltaPrimeVec p.1 p.2 f)) := by
          rw [Finset.sum_product, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => ?_
          refine Finset.sum_congr rfl fun i₀ _ => by ring
        rw [hswap_h]
        have hj_W1 := sum_mul_pow_le_of_prob (P1 ×ˢ P1) W1 hW1_nn hW1_sum
          (fun p => (I.card : ℝ)⁻¹ * ∑ i₀ ∈ I, (N : ℝ)⁻¹ *
            boxPowR (Fin.append (H₀ i₀) (K₀ i₀)) (deltaPrimeVec p.1 p.2 f))
          (fun p _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i₀ _ =>
            mul_nonneg (by positivity)
              (boxPow_real_nonneg (by omega) _ (suppTriple_deltaPrimeVec hf p.1 p.2).2.choose_spec.2.2).2))
          exp₀
        refine hj_W1.trans ?_
        have hle_W1 :
            ∑ p ∈ P1 ×ˢ P1, W1 p *
              ((I.card : ℝ)⁻¹ * ∑ i₀ ∈ I, (N : ℝ)⁻¹ *
                boxPowR (Fin.append (H₀ i₀) (K₀ i₀)) (deltaPrimeVec p.1 p.2 f)) ^ exp₀ ≤
            A ^ C₀ * (((I.card : ℝ) ^ m₀)⁻¹ *
              ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I), (N : ℝ)⁻¹ *
                ∑ h₁ ∈ P1, ∑ h₁' ∈ P1, W1 (h₁, h₁') *
                  boxPowR
                    (Fin.append
                      (fun k : Fin d_dep₀ =>
                        (H₀ (v₀ (dep₀ k).2.1) (dep₀ k).1).sub (H₀ (v₀ (dep₀ k).2.2) (dep₀ k).1))
                      (fun k : Fin d_pass₀ => K₀ (v₀ (pass₀ k).2) (pass₀ k).1))
                    (deltaPrimeVec h₁ h₁' f)) := by
          calc ∑ p ∈ P1 ×ˢ P1, W1 p * _
              ≤ ∑ p ∈ P1 ×ˢ P1, W1 p *
                  (A ^ C₀ * (((I.card : ℝ) ^ m₀)⁻¹ *
                    ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I), (N : ℝ)⁻¹ *
                      boxPowR
                        (Fin.append
                          (fun k : Fin d_dep₀ =>
                            (H₀ (v₀ (dep₀ k).2.1) (dep₀ k).1).sub (H₀ (v₀ (dep₀ k).2.2) (dep₀ k).1))
                          (fun k : Fin d_pass₀ => K₀ (v₀ (pass₀ k).2) (pass₀ k).1))
                        (deltaPrimeVec p.1 p.2 f))) :=
                Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
                  (hbound₀ hN hA I hI H₀ K₀ (suppTriple_deltaPrimeVec hf p.1 p.2)) (hW1_nn p hp)
            _ = _ := by
                rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
                simp_rw [Finset.mul_sum]
                conv_rhs => rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h₁ _ => ?_
                conv_rhs => rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h₁' _ => ?_
                refine Finset.sum_congr rfl fun v₀ _ => by ring
        refine hle_W1.trans (le_of_eq ?_)
        congr 1; congr 1
        refine Finset.sum_congr rfl fun v₀ _ => ?_
        congr 1
        exact (boxPowR_append_eq (K_all i₁) _ f).symm
      -- Step C: Now hold `v₀` fixed; pull `v₀`-only directions outside via `boxPowR_append_eq`, apply `hbound₁` to `i₁`!
      have hstepC :
          (((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
            ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) ^ exp₁ ≤
          A ^ C₁ * (((I.card : ℝ) ^ m)⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin m => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d_dep =>
                    (H (v (depSpec k).2.1) (depSpec k).1).sub (H (v (depSpec k).2.2) (depSpec k).1))
                  (fun u : Fin d_pass => K (v (passSpec u).2) (passSpec u).1)) f) := by
        rw [Finset.sum_comm]
        have hpow_split : ((I.card : ℝ) ^ (m₀ + 1))⁻¹ = ((I.card : ℝ) ^ m₀)⁻¹ * (I.card : ℝ)⁻¹ := by
          rw [pow_succ, mul_inv]
        have hrew_v0 :
            ((I.card : ℝ) ^ (m₀ + 1))⁻¹ * ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I), ∑ i₁ ∈ I,
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f =
            ((I.card : ℝ) ^ m₀)⁻¹ * ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f := by
          rw [hpow_split, mul_assoc, Finset.mul_sum]
        rw [hrew_v0]
        -- Jensen over `v₀ ∈ I^{m₀}`!
        have hj_v0 :
            (((I.card : ℝ) ^ m₀)⁻¹ * ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) ^ exp₁ ≤
            ((I.card : ℝ) ^ m₀)⁻¹ * ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              ((I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f) ^ exp₁ := by
          let S0 := Fintype.piFinset (fun _ : Fin m₀ => I)
          have hcardS0 : (S0.card : ℝ) = (I.card : ℝ) ^ m₀ := by
            have : S0.card = I.card ^ m₀ := by simp [S0, Fintype.card_piFinset]
            exact_mod_cast this
          have hprob : ∑ _v₀ ∈ S0, ((I.card : ℝ) ^ m₀)⁻¹ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardS0, mul_inv_cancel₀ (by positivity)]
          let Gv : (Fin m₀ → α) → ℝ := fun v₀ =>
            (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ * boxPowR
              (Fin.append
                (Fin.append (Fin.tail (H i₁)) (K i₁))
                (Fin.append
                  (fun k : Fin d_dep₀ =>
                    (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                  (fun k : Fin d_pass₀ =>
                    (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                      (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f
          have hdp0_pos : 1 ≤ d_pass₀ := by
            obtain ⟨pk, _⟩ := hsurj_p₀ 0
            have := pk.isLt; omega
          have hj := sum_mul_pow_le_of_prob S0 (fun _ => ((I.card : ℝ) ^ m₀)⁻¹) (fun _ _ => by positivity)
            hprob Gv
            (fun v₀ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i₁ _ =>
              mul_nonneg (by positivity) (boxPow_real_nonneg (by omega) _ hf.2.choose_spec.2.2).2))
            exp₁
          simpa [S0, Gv, ← Finset.mul_sum] using hj
        refine hj_v0.trans ?_
        -- Reindex RHS `v : Fin (m₀ + m₁) → α` as `(v₀, v₁) ∈ I^{m₀} × I^{m₁}`!
        let Ev : (Fin m → α) ≃ (Fin m₀ → α) × (Fin m₁ → α) :=
          { toFun := fun v => (fun a => v (Fin.castAdd m₁ a), fun b => v (Fin.natAdd m₀ b))
            invFun := fun p => Fin.append p.1 p.2
            left_inv := fun v => by
              ext j; cases j using Fin.addCases with
              | left a => simp [Fin.append_left]
              | right b => simp [Fin.append_right]
            right_inv := fun ⟨a, b⟩ => by ext j <;> simp [Fin.append_left, Fin.append_right] }
        have hpi_m : Fintype.piFinset (fun _ : Fin m => I) =
            (Fintype.piFinset (fun _ : Fin m₀ => I) ×ˢ
             Fintype.piFinset (fun _ : Fin m₁ => I)).map Ev.symm.toEmbedding := by
          ext v
          simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
          constructor
          · intro hv; exact ⟨Ev v, ⟨fun a => hv _, fun b => hv _⟩, Ev.symm_apply_apply v⟩
          · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ j
            cases j using Fin.addCases with
            | left l => simpa [Ev, Fin.append_left] using ha l
            | right l => simpa [Ev, Fin.append_right] using hb l
        rw [hpi_m, Finset.sum_map, Finset.sum_product]
        have hpow_m : ((I.card : ℝ) ^ m)⁻¹ = ((I.card : ℝ) ^ m₀)⁻¹ * ((I.card : ℝ) ^ m₁)⁻¹ := by
          dsimp only [m]; rw [pow_add, mul_inv]
        have hrhs_C :
            A ^ C₁ * (((I.card : ℝ) ^ m)⁻¹ *
              ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              ∑ v₁ ∈ Fintype.piFinset (fun _ : Fin m₁ => I),
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun k : Fin d_dep =>
                      (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.1) (depSpec k).1).sub
                        (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.2) (depSpec k).1))
                    (fun u : Fin d_pass => K (Ev.symm.toEmbedding (v₀, v₁) (passSpec u).2) (passSpec u).1)) f) =
            ((I.card : ℝ) ^ m₀)⁻¹ * ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              A ^ C₁ * (((I.card : ℝ) ^ m₁)⁻¹ *
                ∑ v₁ ∈ Fintype.piFinset (fun _ : Fin m₁ => I),
                  (N : ℝ)⁻¹ * boxPowR
                    (Fin.append
                      (fun k : Fin d_dep =>
                        (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.1) (depSpec k).1).sub
                          (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.2) (depSpec k).1))
                      (fun u : Fin d_pass => K (Ev.symm.toEmbedding (v₀, v₁) (passSpec u).2) (passSpec u).1)) f) := by
          rw [hpow_m, mul_left_comm (A ^ C₁), ← mul_assoc, mul_assoc ((I.card : ℝ) ^ m₀)⁻¹, mul_assoc ((I.card : ℝ) ^ m₀)⁻¹]
          refine congrArg ((((I.card : ℝ) ^ m₀)⁻¹) * ·) ?_
          rw [mul_comm ((I.card : ℝ) ^ m₁)⁻¹ (A ^ C₁), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₀ _ => by rw [mul_assoc]
        rw [hrhs_C]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v₀ _ => ?_) (by positivity)
        -- For fixed `v₀`: separate the `v₀`-only directions `U_v0` (length `d_dep₀ + dK0`) from the `i₁`-dependent ones (`Fin.tail (H i₁)` and `K₁ i₁`)!
        let U_v0 : Fin (d_dep₀ + dK0) → DirWeight :=
          Fin.append
            (fun k : Fin d_dep₀ =>
              (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
            (fun k : Fin dK0 =>
              let pk := idxKList.get k
              have hne : (pass₀ pk).1.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
              K (v₀ (pass₀ pk).2) ⟨(pass₀ pk).1.val - 1, by have := (pass₀ pk).1.isLt; omega⟩)
        let H₁ : α → Fin s → DirWeight := fun i₁ => Fin.tail (H i₁)
        let K₁ : α → Fin (d0 + q) → DirWeight := fun i₁ =>
          Fin.append
            (fun k : Fin d0 => (H i₁ 0).sub (H (v₀ (pass₀ (idx0List.get k)).2) 0))
            (K i₁)
        -- Key bijection: `idx0List ++ idxKList` is a permutation of `Fin d_pass₀`!
        have hperm_p0 : d0 + dK0 = d_pass₀ ∧
            ∃ e0 : Fin (d0 + dK0) ≃ Fin d_pass₀,
              (∀ k : Fin d0, e0 (Fin.castAdd dK0 k) = idx0List.get k) ∧
              (∀ k : Fin dK0, e0 (Fin.natAdd d0 k) = idxKList.get k) := by
          have hnodup0 : idx0List.Nodup := (List.nodup_finRange d_pass₀).filter _
          have hnodupK : idxKList.Nodup := (List.nodup_finRange d_pass₀).filter _
          have hdisj : List.Disjoint idx0List idxKList := by
            intro x hx0 hxK
            have h1 := of_decide_eq_true (List.mem_filter.mp hx0).2
            have h2 := of_decide_eq_true (List.mem_filter.mp hxK).2
            exact h2 h1
          have hnodup_app : (idx0List ++ idxKList).Nodup :=
            List.nodup_append.mpr ⟨hnodup0, hnodupK, fun x hx0 y hxK hxy => by subst hxy; exact hdisj hx0 hxK⟩
          have hmem_all : ∀ x : Fin d_pass₀, x ∈ idx0List ++ idxKList := fun x => by
            rw [List.mem_append]
            by_cases h0 : (pass₀ x).1.val = 0
            · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
            · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
          have hlen_eq : (idx0List ++ idxKList).length = d_pass₀ := by
            have hperm : (idx0List ++ idxKList).Perm (List.finRange d_pass₀) :=
              (List.perm_ext_iff_of_nodup hnodup_app (List.nodup_finRange d_pass₀)).mpr
                fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_all x⟩
            simpa using hperm.length_eq
          have hlen_sum : d0 + dK0 = d_pass₀ := by simpa [d0, dK0] using hlen_eq
          let fn : Fin (d0 + dK0) → Fin d_pass₀ := fun x =>
            (idx0List ++ idxKList).get ⟨x.val, by rw [List.length_append]; exact x.isLt⟩
          have hinj : Function.Injective fn := by
            intro x₁ x₂ heq
            have h := (List.Nodup.get_inj_iff hnodup_app).mp heq
            exact Fin.ext (by simpa using congrArg Fin.val h)
          have hbij : Function.Bijective fn :=
            (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hlen_sum]⟩
          refine ⟨hlen_sum, Equiv.ofBijective fn hbij, ?_, ?_⟩
          · intro k
            change (idx0List ++ idxKList).get ⟨k.val, _⟩ = idx0List.get k
            exact List.getElem_append_left k.isLt
          · intro k
            change (idx0List ++ idxKList).get ⟨d0 + k.val, _⟩ = idxKList.get k
            simp [d0]
        -- Key bijection: `idx1DiffList ++ idx1KList` is a permutation of `Fin d_pass₁`!
        have hperm_p1 : d01 + dK1 = d_pass₁ ∧
            ∃ e1 : Fin (d01 + dK1) ≃ Fin d_pass₁,
              (∀ k : Fin d01, e1 (Fin.castAdd dK1 k) = idx1DiffList.get k) ∧
              (∀ k : Fin dK1, e1 (Fin.natAdd d01 k) = idx1KList.get k) := by
          have hnodup0 : idx1DiffList.Nodup := (List.nodup_finRange d_pass₁).filter _
          have hnodupK : idx1KList.Nodup := (List.nodup_finRange d_pass₁).filter _
          have hdisj : List.Disjoint idx1DiffList idx1KList := by
            intro x hx0 hxK
            have h1 := of_decide_eq_true (List.mem_filter.mp hx0).2
            have h2 := of_decide_eq_true (List.mem_filter.mp hxK).2
            omega
          have hnodup_app : (idx1DiffList ++ idx1KList).Nodup :=
            List.nodup_append.mpr ⟨hnodup0, hnodupK, fun x hx0 y hxK hxy => by subst hxy; exact hdisj hx0 hxK⟩
          have hmem_all : ∀ x : Fin d_pass₁, x ∈ idx1DiffList ++ idx1KList := fun x => by
            rw [List.mem_append]
            by_cases h0 : (pass₁ x).1.val < d0
            · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
            · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [show d0 ≤ (pass₁ x).1.val by omega]⟩)
          have hlen_eq : (idx1DiffList ++ idx1KList).length = d_pass₁ := by
            have hperm : (idx1DiffList ++ idx1KList).Perm (List.finRange d_pass₁) :=
              (List.perm_ext_iff_of_nodup hnodup_app (List.nodup_finRange d_pass₁)).mpr
                fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_all x⟩
            simpa using hperm.length_eq
          have hlen_sum : d01 + dK1 = d_pass₁ := by simpa [d01, dK1] using hlen_eq
          let fn : Fin (d01 + dK1) → Fin d_pass₁ := fun x =>
            (idx1DiffList ++ idx1KList).get ⟨x.val, by rw [List.length_append]; exact x.isLt⟩
          have hinj : Function.Injective fn := by
            intro x₁ x₂ heq
            have h := (List.Nodup.get_inj_iff hnodup_app).mp heq
            exact Fin.ext (by simpa using congrArg Fin.val h)
          have hbij : Function.Bijective fn :=
            (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hlen_sum]⟩
          refine ⟨hlen_sum, Equiv.ofBijective fn hbij, ?_, ?_⟩
          · intro k
            change (idx1DiffList ++ idx1KList).get ⟨k.val, _⟩ = idx1DiffList.get k
            exact List.getElem_append_left k.isLt
          · intro k
            change (idx1DiffList ++ idx1KList).get ⟨d01 + k.val, _⟩ = idx1KList.get k
            simp [d01]
        obtain ⟨hp0_sum, e0, he0_l, he0_r⟩ := hperm_p0
        obtain ⟨hp1_sum, e1, he1_l, he1_r⟩ := hperm_p1
        -- Permute LHS inner `boxPowR` for each `i₁` into `boxPowR (Fin.append U_v0 (Fin.append (H₁ i₁) (K₁ i₁))) f`!
        have hperm_lhs : ∀ i₁ : α,
            boxPowR
              (Fin.append
                (Fin.append (Fin.tail (H i₁)) (K i₁))
                (Fin.append
                  (fun k : Fin d_dep₀ =>
                    (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                  (fun k : Fin d_pass₀ =>
                    (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                      (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f =
            boxPowR (Fin.append U_v0 (Fin.append (H₁ i₁) (K₁ i₁))) f := by
          intro i₁
          let eL := concatPermL (s := s) (q := q) (d_dep₀ := d_dep₀) hp0_sum e0
          have hcomp :
              Fin.append U_v0 (Fin.append (H₁ i₁) (K₁ i₁)) =
              (Fin.append
                (Fin.append (Fin.tail (H i₁)) (K i₁))
                (Fin.append
                  (fun k : Fin d_dep₀ =>
                    (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                  (fun k : Fin d_pass₀ =>
                    (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                      (K (v₀ (pass₀ k).2))) (pass₀ k).1))) ∘ eL := by
            ext x
            dsimp only [Function.comp_apply, eL, concatPermL, Equiv.coe_fn_mk]
            by_cases h1 : x.val < d_dep₀
            · simp only [eq_true h1, ↓reduceDIte]
              have hx : x = Fin.castAdd (s + (d0 + q)) (Fin.castAdd dK0 ⟨x.val, h1⟩) := by ext; rfl
              have hy : (⟨(s + q) + x.val, by omega⟩ : Fin ((s + q) + (d_dep₀ + d_pass₀))) =
                  Fin.natAdd (s + q) (Fin.castAdd d_pass₀ ⟨x.val, h1⟩) := by ext; rfl
              conv_lhs => rw [hx]
              conv_rhs => rw [hy]
              rw [Fin.append_left, Fin.append_right, Fin.append_left]
              simp only [U_v0, Fin.append_left]
            · by_cases h2 : x.val < d_dep₀ + dK0
              · simp only [eq_false h1, eq_true h2, ↓reduceDIte]
                let k : Fin dK0 := ⟨x.val - d_dep₀, by omega⟩
                have hx : x = Fin.castAdd (s + (d0 + q)) (Fin.natAdd d_dep₀ k) := by ext; simp [k]; omega
                have hy : (⟨(s + q) + d_dep₀ + (e0 (Fin.natAdd d0 k)).val, by omega⟩ : Fin ((s + q) + (d_dep₀ + d_pass₀))) =
                    Fin.natAdd (s + q) (Fin.natAdd d_dep₀ (e0 (Fin.natAdd d0 k))) := by ext; simp; omega
                conv_lhs => rw [hx]
                conv_rhs => rw [hy]
                rw [Fin.append_left, Fin.append_right, Fin.append_right, he0_r k]
                simp only [U_v0, Fin.append_right]
                have hne : (pass₀ (idxKList.get k)).1.val ≠ 0 :=
                  of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
                have hsucc : (pass₀ (idxKList.get k)).1 =
                    (⟨(pass₀ (idxKList.get k)).1.val - 1, by have := (pass₀ (idxKList.get k)).1.isLt; omega⟩ : Fin q).succ := by
                  ext; simp only [Fin.val_succ]; omega
                conv_rhs => rw [hsucc, Fin.cons_succ]
              · by_cases h3 : x.val < (d_dep₀ + dK0) + s
                · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte]
                  let j : Fin s := ⟨x.val - (d_dep₀ + dK0), by omega⟩
                  have hx : x = Fin.natAdd (d_dep₀ + dK0) (Fin.castAdd (d0 + q) j) := by ext; simp [j]; omega
                  have hy : (⟨x.val - (d_dep₀ + dK0), by omega⟩ : Fin ((s + q) + (d_dep₀ + d_pass₀))) =
                      Fin.castAdd (d_dep₀ + d_pass₀) (Fin.castAdd q j) := by ext; simp [j]
                  conv_lhs => rw [hx]
                  conv_rhs => rw [hy]
                  rw [Fin.append_right, Fin.append_left, Fin.append_left, Fin.append_left]
                · by_cases h4 : x.val < (d_dep₀ + dK0) + s + d0
                  · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte]
                    let k : Fin d0 := ⟨x.val - ((d_dep₀ + dK0) + s), by omega⟩
                    have hx : x = Fin.natAdd (d_dep₀ + dK0) (Fin.natAdd s (Fin.castAdd q k)) := by ext; simp [k]; omega
                    have hy : (⟨(s + q) + d_dep₀ + (e0 (Fin.castAdd dK0 k)).val, by omega⟩ : Fin ((s + q) + (d_dep₀ + d_pass₀))) =
                        Fin.natAdd (s + q) (Fin.natAdd d_dep₀ (e0 (Fin.castAdd dK0 k))) := by ext; simp; omega
                    conv_lhs => rw [hx]
                    conv_rhs => rw [hy]
                    rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right, he0_l k]
                    simp only [K₁, Fin.append_left]
                    have h0 : (pass₀ (idx0List.get k)).1 = 0 :=
                      Fin.ext (of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2)
                    rw [h0, Fin.cons_zero]
                  · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte]
                    let u : Fin q := ⟨x.val - ((d_dep₀ + dK0) + s + d0), by omega⟩
                    have hx : x = Fin.natAdd (d_dep₀ + dK0) (Fin.natAdd s (Fin.natAdd d0 u)) := by ext; simp [u]; omega
                    have hy : (⟨s + (x.val - ((d_dep₀ + dK0) + s + d0)), by omega⟩ : Fin ((s + q) + (d_dep₀ + d_pass₀))) =
                        Fin.castAdd (d_dep₀ + d_pass₀) (Fin.natAdd s u) := by ext; simp [u]
                    conv_lhs => rw [hx]
                    conv_rhs => rw [hy]
                    rw [Fin.append_right, Fin.append_right, Fin.append_left, Fin.append_right]
                    simp [K₁, Fin.append_right]
          rw [hcomp, boxPowR_equiv eL]
        -- Pull `U_v0` outside, Jensen in `(h₁, h₁')`, apply `hbound₁`, reassemble `boxPowR_append_eq`, and permute to `depSpec`/`passSpec`!
        let P0 := Fintype.piFinset (fun j : Fin (d_dep₀ + dK0) => (U_v0 j).supp)
        let W0 : (Fin (d_dep₀ + dK0) → ℤ) × (Fin (d_dep₀ + dK0) → ℤ) → ℝ :=
          fun p => ∏ j : Fin (d_dep₀ + dK0), (U_v0 j).w (p.1 j) * (U_v0 j).w (p.2 j)
        have hrew_lhs : ∀ i₁ : α,
            boxPowR
              (Fin.append
                (Fin.append (Fin.tail (H i₁)) (K i₁))
                (Fin.append
                  (fun k : Fin d_dep₀ =>
                    (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                  (fun k : Fin d_pass₀ =>
                    (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                      (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f =
            ∑ h₁ ∈ P0, ∑ h₁' ∈ P0, W0 (h₁, h₁') *
              boxPowR (Fin.append (H₁ i₁) (K₁ i₁)) (deltaPrimeVec h₁ h₁' f) := fun i₁ => by
          rw [hperm_lhs i₁, boxPowR_append_eq]
        simp_rw [hrew_lhs]
        have hW0_nn : ∀ p ∈ P0 ×ˢ P0, 0 ≤ W0 p := fun p _ =>
          Finset.prod_nonneg fun j _ => mul_nonneg ((U_v0 j).nonneg _) ((U_v0 j).nonneg _)
        have hW0_sum : ∑ p ∈ P0 ×ˢ P0, W0 p = 1 := by
          rw [Finset.sum_product]
          have h1 : ∀ h₁ h₁' : Fin (d_dep₀ + dK0) → ℤ,
              W0 (h₁, h₁') = (∏ j : Fin (d_dep₀ + dK0), (U_v0 j).w (h₁ j)) *
                (∏ j : Fin (d_dep₀ + dK0), (U_v0 j).w (h₁' j)) := fun _ _ => Finset.prod_mul_distrib
          simp_rw [h1, ← Finset.sum_mul_sum]
          dsimp only [P0]
          rw [sum_piFinset_dirWeight_eq_one, mul_one]
        have hswap_h0 :
            (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ *
              ∑ h₁ ∈ P0, ∑ h₁' ∈ P0, W0 (h₁, h₁') *
                boxPowR (Fin.append (H₁ i₁) (K₁ i₁)) (deltaPrimeVec h₁ h₁' f) =
            ∑ p ∈ P0 ×ˢ P0, W0 p *
              ((I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ *
                boxPowR (Fin.append (H₁ i₁) (K₁ i₁)) (deltaPrimeVec p.1 p.2 f)) := by
          rw [Finset.sum_product, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => ?_
          refine Finset.sum_congr rfl fun i₁ _ => by ring
        rw [hswap_h0]
        have hj_W0 := sum_mul_pow_le_of_prob (P0 ×ˢ P0) W0 hW0_nn hW0_sum
          (fun p => (I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ *
            boxPowR (Fin.append (H₁ i₁) (K₁ i₁)) (deltaPrimeVec p.1 p.2 f))
          (fun p _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i₁ _ =>
            mul_nonneg (by positivity)
              (boxPow_real_nonneg (by omega) _ (suppTriple_deltaPrimeVec hf p.1 p.2).2.choose_spec.2.2).2))
          exp₁
        refine hj_W0.trans ?_
        have hle_W0 :
            ∑ p ∈ P0 ×ˢ P0, W0 p *
              ((I.card : ℝ)⁻¹ * ∑ i₁ ∈ I, (N : ℝ)⁻¹ *
                boxPowR (Fin.append (H₁ i₁) (K₁ i₁)) (deltaPrimeVec p.1 p.2 f)) ^ exp₁ ≤
            A ^ C₁ * (((I.card : ℝ) ^ m₁)⁻¹ *
              ∑ v₁ ∈ Fintype.piFinset (fun _ : Fin m₁ => I), (N : ℝ)⁻¹ *
                boxPowR
                  (Fin.append U_v0
                    (Fin.append
                      (fun k : Fin d_dep₁ =>
                        (H₁ (v₁ (dep₁ k).2.1) (dep₁ k).1).sub (H₁ (v₁ (dep₁ k).2.2) (dep₁ k).1))
                      (fun k : Fin d_pass₁ => K₁ (v₁ (pass₁ k).2) (pass₁ k).1))) f) := by
          calc ∑ p ∈ P0 ×ˢ P0, W0 p * _
              ≤ ∑ p ∈ P0 ×ˢ P0, W0 p *
                  (A ^ C₁ * (((I.card : ℝ) ^ m₁)⁻¹ *
                    ∑ v₁ ∈ Fintype.piFinset (fun _ : Fin m₁ => I), (N : ℝ)⁻¹ *
                      boxPowR
                        (Fin.append
                          (fun k : Fin d_dep₁ =>
                            (H₁ (v₁ (dep₁ k).2.1) (dep₁ k).1).sub (H₁ (v₁ (dep₁ k).2.2) (dep₁ k).1))
                          (fun k : Fin d_pass₁ => K₁ (v₁ (pass₁ k).2) (pass₁ k).1))
                        (deltaPrimeVec p.1 p.2 f))) :=
                Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
                  (hbound₁ hN hA I hI H₁ K₁ (suppTriple_deltaPrimeVec hf p.1 p.2)) (hW0_nn p hp)
            _ = A ^ C₁ * (((I.card : ℝ) ^ m₁)⁻¹ *
                  ∑ v₁ ∈ Fintype.piFinset (fun _ : Fin m₁ => I), (N : ℝ)⁻¹ *
                    ∑ h₁ ∈ P0, ∑ h₁' ∈ P0, W0 (h₁, h₁') *
                      boxPowR
                        (Fin.append
                          (fun k : Fin d_dep₁ =>
                            (H₁ (v₁ (dep₁ k).2.1) (dep₁ k).1).sub (H₁ (v₁ (dep₁ k).2.2) (dep₁ k).1))
                          (fun k : Fin d_pass₁ => K₁ (v₁ (pass₁ k).2) (pass₁ k).1))
                        (deltaPrimeVec h₁ h₁' f)) := by
                rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
                simp_rw [Finset.mul_sum]
                conv_rhs => rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h₁ _ => ?_
                conv_rhs => rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h₁' _ => ?_
                refine Finset.sum_congr rfl fun v₁ _ => by ring
            _ = _ := by
                congr 2; refine Finset.sum_congr rfl fun v₁ _ => ?_
                congr 1; exact (boxPowR_append_eq U_v0 _ f).symm
        refine hle_W0.trans (le_of_eq ?_)
        congr 2
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        congr 1
        -- Permute `Fin.append U_v0 (Fin.append dep₁ pass₁)` to `Fin.append depSpec passSpec` at `v = Fin.append v₀ v₁`!
        let eR := concatPermR (d_dep₀ := d_dep₀) (d_dep₁ := d_dep₁) (dK0 := dK0) hp1_sum e1
        have hcomp_R :
            (Fin.append
              (fun k : Fin d_dep =>
                (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.1) (depSpec k).1).sub
                  (H (Ev.symm.toEmbedding (v₀, v₁) (depSpec k).2.2) (depSpec k).1))
              (fun u : Fin d_pass => K (Ev.symm.toEmbedding (v₀, v₁) (passSpec u).2) (passSpec u).1)) =
            (Fin.append U_v0
              (Fin.append
                (fun k : Fin d_dep₁ =>
                  (H₁ (v₁ (dep₁ k).2.1) (dep₁ k).1).sub (H₁ (v₁ (dep₁ k).2.2) (dep₁ k).1))
                (fun k : Fin d_pass₁ => K₁ (v₁ (pass₁ k).2) (pass₁ k).1))) ∘ eR := by
          ext x
          dsimp only [Function.comp_apply, eR, concatPermR, Equiv.coe_fn_mk, Equiv.toEmbedding_apply, Ev, Equiv.coe_fn_symm_mk]
          by_cases h1 : x.val < d_dep₀
          · simp only [eq_true h1, ↓reduceDIte]
            let k : Fin d_dep₀ := ⟨x.val, h1⟩
            have hx : x = Fin.castAdd d_pass (Fin.castAdd d01 (Fin.castAdd d_dep₁ k)) := by ext; rfl
            have hy : (⟨x.val, by omega⟩ : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁))) =
                Fin.castAdd (d_dep₁ + d_pass₁) (Fin.castAdd dK0 k) := by ext; rfl
            conv_lhs => rw [hx]
            conv_rhs => rw [hy]
            rw [Fin.append_left, Fin.append_left]
            simp only [depSpec, U_v0, Fin.append_left]
          · by_cases h2 : x.val < d_dep₀ + d_dep₁
            · simp only [eq_false h1, eq_true h2, ↓reduceDIte]
              let k : Fin d_dep₁ := ⟨x.val - d_dep₀, by omega⟩
              have hx : x = Fin.castAdd d_pass (Fin.castAdd d01 (Fin.natAdd d_dep₀ k)) := by ext; simp [k]; omega
              have hy : (⟨(d_dep₀ + dK0) + (x.val - d_dep₀), by omega⟩ : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁))) =
                  Fin.natAdd (d_dep₀ + dK0) (Fin.castAdd d_pass₁ k) := by ext; simp [k]
              conv_lhs => rw [hx]
              conv_rhs => rw [hy]
              rw [Fin.append_left, Fin.append_right, Fin.append_left]
              simp [depSpec, H₁, Fin.append_left, Fin.append_right, Fin.tail]
            · by_cases h3 : x.val < (d_dep₀ + d_dep₁) + d01
              · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceDIte]
                let k : Fin d01 := ⟨x.val - (d_dep₀ + d_dep₁), by omega⟩
                have hx : x = Fin.castAdd d_pass (Fin.natAdd (d_dep₀ + d_dep₁) k) := by ext; simp [k]; omega
                have hy : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.castAdd dK1 k)).val, by omega⟩ : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁))) =
                    Fin.natAdd (d_dep₀ + dK0) (Fin.natAdd d_dep₁ (e1 (Fin.castAdd dK1 k))) := by ext; simp; omega
                conv_lhs => rw [hx]
                conv_rhs => rw [hy]
                rw [Fin.append_left, Fin.append_right, Fin.append_right, he1_l k]
                simp only [depSpec, Fin.append_right]
                have hlt : (pass₁ (idx1DiffList.get k)).1.val < d0 :=
                  of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
                have hidx : (pass₁ (idx1DiffList.get k)).1 = Fin.castAdd q ⟨(pass₁ (idx1DiffList.get k)).1.val, hlt⟩ := by
                  ext; rfl
                conv_rhs => rw [hidx]
                simp only [K₁, Fin.append_left]
              · by_cases h4 : x.val < ((d_dep₀ + d_dep₁) + d01) + dK0
                · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceDIte]
                  let k : Fin dK0 := ⟨x.val - ((d_dep₀ + d_dep₁) + d01), by omega⟩
                  have hx : x = Fin.natAdd d_dep (Fin.castAdd dK1 k) := by ext; simp [k, d_dep]; omega
                  have hy : (⟨d_dep₀ + (x.val - ((d_dep₀ + d_dep₁) + d01)), by omega⟩ : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁))) =
                      Fin.castAdd (d_dep₁ + d_pass₁) (Fin.natAdd d_dep₀ k) := by ext; simp [k]
                  conv_lhs => rw [hx]
                  conv_rhs => rw [hy]
                  rw [Fin.append_right, Fin.append_left]
                  simp [passSpec, U_v0, Fin.append_left, Fin.append_right]
                · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte]
                  let k : Fin dK1 := ⟨x.val - (((d_dep₀ + d_dep₁) + d01) + dK0), by omega⟩
                  have hx : x = Fin.natAdd d_dep (Fin.natAdd dK0 k) := by ext; simp [k, d_dep]; omega
                  have hy : (⟨(d_dep₀ + dK0) + d_dep₁ + (e1 (Fin.natAdd d01 k)).val, by omega⟩ : Fin ((d_dep₀ + dK0) + (d_dep₁ + d_pass₁))) =
                      Fin.natAdd (d_dep₀ + dK0) (Fin.natAdd d_dep₁ (e1 (Fin.natAdd d01 k))) := by ext; simp; omega
                  conv_lhs => rw [hx]
                  conv_rhs => rw [hy]
                  rw [Fin.append_right, Fin.append_right, Fin.append_right, he1_r k]
                  simp only [passSpec, Fin.append_right]
                  have hge : d0 ≤ (pass₁ (idx1KList.get k)).1.val :=
                    of_decide_eq_true (List.mem_filter.mp (List.get_mem _ k)).2
                  have hidx : (pass₁ (idx1KList.get k)).1 =
                      Fin.natAdd d0 ⟨(pass₁ (idx1KList.get k)).1.val - d0, by have := (pass₁ (idx1KList.get k)).1.isLt; omega⟩ := by
                    ext; simp only [Fin.val_natAdd]; omega
                  conv_rhs => rw [hidx]
                  simp only [K₁, Fin.append_right]
        rw [hcomp_R, boxPowR_equiv eR]
      -- Combine Steps A, B, C!
      have hAB :
          (((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp_step) ^ exp₀ ≤
          (A ^ C_step) ^ exp₀ * (A ^ C₀ * (((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
            ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (Fin.append (Fin.tail (H i₁)) (K i₁))
                  (Fin.append
                    (fun k : Fin d_dep₀ =>
                      (H (v₀ (dep₀ k).2.1) (dep₀ k).1.succ).sub (H (v₀ (dep₀ k).2.2) (dep₀ k).1.succ))
                    (fun k : Fin d_pass₀ =>
                      (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H (v₀ (pass₀ k).2) 0))
                        (K (v₀ (pass₀ k).2))) (pass₀ k).1))) f)) := by
        have hlhs_nn : 0 ≤ ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp_step :=
          pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by positivity) (boxPow_real_nonneg (by omega) _ hf.2.choose_spec.2.2).2)) _
        calc (((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp_step) ^ exp₀
            ≤ (A ^ C_step * (((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                    (Fin.append (K_all i₀) (K_all i₁))) f)) ^ exp₀ :=
              pow_le_pow_left₀ hlhs_nn hstepA exp₀
          _ = (A ^ C_step) ^ exp₀ * ((((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.cons (α := fun _ => DirWeight) ((H i₁ 0).sub (H i₀ 0))
                    (Fin.append (K_all i₀) (K_all i₁))) f) ^ exp₀) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hstepB (by positivity)
      have hABC :
          ((((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp_step) ^ exp₀) ^ exp₁ ≤
          ((A ^ C_step) ^ exp₀ * A ^ C₀) ^ exp₁ * (A ^ C₁ * (((I.card : ℝ) ^ m)⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin m => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d_dep =>
                    (H (v (depSpec k).2.1) (depSpec k).1).sub (H (v (depSpec k).2.2) (depSpec k).1))
                  (fun u : Fin d_pass => K (v (passSpec u).2) (passSpec u).1)) f)) := by
        have hnn : 0 ≤ (((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) (K i)) f) ^ exp_step) ^ exp₀ :=
          pow_nonneg (pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by positivity) (boxPow_real_nonneg (by omega) _ hf.2.choose_spec.2.2).2)) _) _
        calc _ ≤ ((A ^ C_step) ^ exp₀ * A ^ C₀ * (((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
                ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I), _)) ^ exp₁ := by
              rw [mul_assoc ((A ^ C_step) ^ exp₀) (A ^ C₀)]
              exact pow_le_pow_left₀ hnn hAB exp₁
          _ = ((A ^ C_step) ^ exp₀ * A ^ C₀) ^ exp₁ * ((((I.card : ℝ) ^ (m₀ + 1))⁻¹ *
                ∑ i₁ ∈ I, ∑ v₀ ∈ Fintype.piFinset (fun _ : Fin m₀ => I), _) ^ exp₁) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hstepC (by positivity)
      have hexp_eq : exp_tot = exp_step * exp₀ * exp₁ := rfl
      rw [hexp_eq, pow_mul, pow_mul]
      refine hABC.trans (le_of_eq ?_)
      have hA_eq : ((A ^ C_step) ^ exp₀ * A ^ C₀) ^ exp₁ * A ^ C₁ = A ^ C_tot := by
        dsimp only [C_tot]
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_assoc C_step]
      rw [← mul_assoc, hA_eq]

/-- **Two-Round Concatenation (`concat_fourfold`)**: Applies `concat_all_dep` twice to produce 4-fold
    differences `((H (v a₁) j).sub (H (v a₂) j)).sub ((H (v a₃) j).sub (H (v a₄) j))` with
    ALL FOUR indices `a₁, a₂, a₃, a₄ : Fin T` pairwise distinct, while preserving passive `L`! -/
theorem concat_fourfold (s q : ℕ) (hsq : 1 ≤ s + q) :
    ∃ (T d_dep d_pass exp C_exp : ℕ)
      (depJ : Fin d_dep → Fin s)
      (depIdx : Fin d_dep → Fin 4 → Fin T)
      (passU : Fin d_pass → Fin q),
      1 ≤ T ∧ 1 ≤ exp ∧
      (∀ k : Fin d_dep, Function.Injective (depIdx k)) ∧
      (∀ j : Fin s, ∃ k : Fin d_dep, depJ k = j) ∧
      (∀ u : Fin q, ∃ k : Fin d_pass, passU k = u) ∧
      ∀ {α : Type*} {N : ℕ}, 1 ≤ N → ∀ {A : ℝ}, 1 ≤ A →
        ∀ (I : Finset α), I.Nonempty →
        ∀ (H : α → Fin s → DirWeight) (L : Fin q → DirWeight)
          {f : ℤ → ℂ}, SuppTriple N A f →
        ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) L) f) ^ exp ≤
          A ^ C_exp *
            (((I.card : ℝ) ^ T)⁻¹ *
              ∑ v ∈ Fintype.piFinset (fun _ : Fin T => I),
                (N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun k : Fin d_dep =>
                      ((H (v (depIdx k 0)) (depJ k)).sub (H (v (depIdx k 1)) (depJ k))).sub
                      ((H (v (depIdx k 2)) (depJ k)).sub (H (v (depIdx k 3)) (depJ k))))
                    (fun u : Fin d_pass => L (passU u))) f) := by
  obtain ⟨m₁, d₁, p₁, exp₁, C₁, dep₁, pass₁, hm₁, hexp₁, hne₁, hsurj_d₁, hsurj_p₁, hbound₁⟩ :=
    concat_all_dep s q
  obtain ⟨m₂, d₂, p₂, exp₂, C₂, dep₂, pass₂, hm₂, hexp₂, hne₂, hsurj_d₂, hsurj_p₂, hbound₂⟩ :=
    concat_all_dep d₁ p₁
  let T : ℕ := m₂ * m₁
  let E_T : Fin m₂ × Fin m₁ ≃ Fin T := finProdFinEquiv
  refine ⟨T, d₂, p₂, exp₁ * exp₂, C₁ * exp₂ + C₂,
    fun k => (dep₁ (dep₂ k).1).1,
    fun k r =>
      match r with
      | ⟨0, _⟩ => E_T ((dep₂ k).2.1, (dep₁ (dep₂ k).1).2.1)
      | ⟨1, _⟩ => E_T ((dep₂ k).2.1, (dep₁ (dep₂ k).1).2.2)
      | ⟨2, _⟩ => E_T ((dep₂ k).2.2, (dep₁ (dep₂ k).1).2.1)
      | ⟨3, _⟩ => E_T ((dep₂ k).2.2, (dep₁ (dep₂ k).1).2.2),
    fun u => (pass₁ (pass₂ u).1).1,
    Nat.mul_pos hm₂ hm₁, Nat.mul_pos hexp₁ hexp₂, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of the 4-tuple `(a₁, a₂, a₃, a₄)`!
    intro k r₁ r₂ heq
    fin_cases r₁ <;> fin_cases r₂
    all_goals first | rfl | (
      have hpair := E_T.injective heq
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      first | exact absurd h1 (hne₂ k) | exact absurd h1.symm (hne₂ k)
            | exact absurd h2 (hne₁ (dep₂ k).1) | exact absurd h2.symm (hne₁ (dep₂ k).1))
  · -- Surjectivity onto `Fin s`
    intro j
    obtain ⟨k₁, hk₁⟩ := hsurj_d₁ j
    obtain ⟨k₂, hk₂⟩ := hsurj_d₂ k₁
    exact ⟨k₂, by dsimp only; rw [hk₂, hk₁]⟩
  · -- Surjectivity onto `Fin q`
    intro u
    obtain ⟨k₁, hk₁⟩ := hsurj_p₁ u
    obtain ⟨k₂, hk₂⟩ := hsurj_p₂ k₁
    exact ⟨k₂, by dsimp only; rw [hk₂, hk₁]⟩
  · -- Analytic bound: apply Round 1 (`hbound₁`), raise to `exp₂`, apply Round 2 (`hbound₂`) on `I₂ = piFinset (Fin m₁ → I)`!
    intro α N hN A hA I hI H L f hf
    have h1 := hbound₁ hN hA I hI H (fun _ => L) hf
    let I₂ : Finset (Fin m₁ → α) := Fintype.piFinset (fun _ : Fin m₁ => I)
    have hI₂_ne : I₂.Nonempty := by
      rcases hI with ⟨a₀, ha₀⟩
      exact ⟨fun _ => a₀, Fintype.mem_piFinset.mpr fun _ => ha₀⟩
    have hI₂_card : (I₂.card : ℝ) = (I.card : ℝ) ^ m₁ := by
      have : I₂.card = I.card ^ m₁ := by simp [I₂, Fintype.card_piFinset]
      exact_mod_cast this
    let H₂ : (Fin m₁ → α) → Fin d₁ → DirWeight := fun v k =>
      (H (v (dep₁ k).2.1) (dep₁ k).1).sub (H (v (dep₁ k).2.2) (dep₁ k).1)
    let L₂ : (Fin m₁ → α) → Fin p₁ → DirWeight := fun _ u => L (pass₁ u).1
    have h2 := hbound₂ hN hA I₂ hI₂_ne H₂ L₂ hf
    rw [hI₂_card] at h2
    have hnn1 : 0 ≤ ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) L) f) ^ exp₁ :=
      pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by positivity) (boxPow_real_nonneg hsq _ hf.2.choose_spec.2.2).2)) _
    -- Combine `h1` and `h2` and reindex `Fin m₂ → (Fin m₁ → α)` with `Fin T → α` via `E_T`!
    rw [pow_mul]
    calc (((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.append (H i) L) f) ^ exp₁) ^ exp₂
        ≤ (A ^ C₁ * (((I.card : ℝ) ^ m₁)⁻¹ * ∑ v ∈ I₂, (N : ℝ)⁻¹ * boxPowR (Fin.append (H₂ v) (L₂ v)) f)) ^ exp₂ :=
          pow_le_pow_left₀ hnn1 h1 exp₂
      _ = (A ^ C₁) ^ exp₂ * ((((I.card : ℝ) ^ m₁)⁻¹ * ∑ v ∈ I₂, (N : ℝ)⁻¹ * boxPowR (Fin.append (H₂ v) (L₂ v)) f) ^ exp₂) :=
          mul_pow _ _ _
      _ ≤ (A ^ C₁) ^ exp₂ * (A ^ C₂ * ((((I.card : ℝ) ^ m₁) ^ m₂)⁻¹ *
            ∑ w ∈ Fintype.piFinset (fun _ : Fin m₂ => I₂),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d₂ => (H₂ (w (dep₂ k).2.1) (dep₂ k).1).sub (H₂ (w (dep₂ k).2.2) (dep₂ k).1))
                  (fun u : Fin p₂ => L₂ (w (pass₂ u).2) (pass₂ u).1)) f)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A ^ (C₁ * exp₂ + C₂) * (((I.card : ℝ) ^ T)⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin T => I),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d₂ =>
                    ((H (v (E_T ((dep₂ k).2.1, (dep₁ (dep₂ k).1).2.1))) (dep₁ (dep₂ k).1).1).sub
                      (H (v (E_T ((dep₂ k).2.1, (dep₁ (dep₂ k).1).2.2))) (dep₁ (dep₂ k).1).1)).sub
                    ((H (v (E_T ((dep₂ k).2.2, (dep₁ (dep₂ k).1).2.1))) (dep₁ (dep₂ k).1).1).sub
                      (H (v (E_T ((dep₂ k).2.2, (dep₁ (dep₂ k).1).2.2))) (dep₁ (dep₂ k).1).1)))
                  (fun u : Fin p₂ => L (pass₁ (pass₂ u).1).1)) f) := by
          rw [← mul_assoc, ← pow_mul, ← pow_add, ← pow_mul, mul_comm m₁ m₂]
          congr 2
          let Ew : (Fin m₂ → Fin m₁ → α) ≃ (Fin T → α) :=
            { toFun := fun w t => w (E_T.symm t).1 (E_T.symm t).2
              invFun := fun v a b => v (E_T (a, b))
              left_inv := fun w => by ext a b; simp
              right_inv := fun v => by ext t; simp }
          refine Finset.sum_bij (fun w _ => Ew w) ?_ ?_ ?_ ?_
          · intro w hw
            rw [Fintype.mem_piFinset] at hw ⊢
            intro t
            exact Fintype.mem_piFinset.mp (hw (E_T.symm t).1) (E_T.symm t).2
          · intro w₁ _ w₂ _ heq; exact Ew.injective heq
          · intro v hv
            rw [Fintype.mem_piFinset] at hv
            refine ⟨Ew.symm v, Fintype.mem_piFinset.mpr fun a => Fintype.mem_piFinset.mpr fun b => hv _,
              Ew.apply_symm_apply v⟩
          · intro w _
            congr 2
            ext x
            cases x using Fin.addCases with
            | left k =>
              simp only [Fin.append_left, H₂, Ew, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
            | right u =>
              simp only [Fin.append_right, L₂]

end Conjectures.Goldbach.Ogp07.Peluse

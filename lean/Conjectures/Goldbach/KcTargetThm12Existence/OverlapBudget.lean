import Mathlib

open scoped BigOperators
open Filter

namespace KCSevenOverlap

private theorem pow_one_add_le_linear (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : 0 ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hsq : u * u ≤ u := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu1)]
    have hd := mul_le_mul_of_nonneg_left hsq hb
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + u)
    rw [pow_succ, pow_succ]
    linarith only [h, hd]

/-- The reciprocal cost of a nonempty change of marks, with at most one from each interval. -/
theorem sum_reciprocals_le {k J : ℕ} (M : Fin k → Finset ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hJδ : (J : ℝ) * δ ≤ 1)
    (hcard : ∀ i, (M i).card ≤ J)
    (hprime : ∀ i p, p ∈ M i → 1 < p ∧ 1 / (p : ℝ) ≤ δ) :
    let options := fun i => insert 1 (M i)
    let all := Fintype.piFinset options
    let changed : Finset ℕ := (all.image fun f => ∏ i, f i).erase 1
    (∑ e ∈ changed, (1 : ℝ) / (e : ℝ)) ≤ 2 ^ k * (J : ℝ) * δ := by
  classical
  dsimp only
  let options := fun i => insert 1 (M i)
  let all := Fintype.piFinset options
  let unit : Fin k → ℕ := fun _ => 1
  let num : (Fin k → ℕ) → ℕ := fun f => ∏ i, f i
  let im := (all.image num).erase 1
  change (∑ e ∈ im, (1 : ℝ) / e) ≤ _
  have hu : unit ∈ all := Fintype.mem_piFinset.mpr (fun _ => Finset.mem_insert_self _ _)
  have hNu : num unit = 1 := by simp [num, unit]
  have hmaps (e : ℕ) (he : e ∈ im) : ∃ f ∈ all.erase unit, num f = e := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨f, Finset.mem_erase.mpr ⟨?_, hf⟩, rfl⟩
    rintro rfl
    exact hne hNu
  let choose (e : ℕ) := if he : e ∈ im then (hmaps e he).choose else unit
  have hc (e : ℕ) (he : e ∈ im) : choose e ∈ all.erase unit ∧ num (choose e) = e := by
    simpa [choose, he] using (hmaps e he).choose_spec
  have hsurj : (∑ e ∈ im, (1 : ℝ) / (e : ℝ)) ≤
      ∑ f ∈ all.erase unit, (1 : ℝ) / (num f : ℝ) := by
    refine Finset.sum_le_sum_of_injOn choose ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro a ha b hb hab
      rw [← (hc a ha).2, ← (hc b hb).2, hab]
    · intro f hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
      exact (hc e he).1
    · intro e he
      rw [(hc e he).2]
  have htotal : (∑ f ∈ all, (1 : ℝ) / (num f : ℝ)) ≤ (1 + J * δ) ^ k := by
    simp only [num, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    rw [← Finset.prod_univ_sum options (fun (_ : Fin k) (p : ℕ) => (p : ℝ)⁻¹)]
    calc
      _ ≤ ∏ _ : Fin k, (1 + (J : ℝ) * δ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        intro i _
        have h1 : 1 ∉ M i := fun hm => (hprime i 1 hm).1.false
        rw [show options i = insert 1 (M i) from rfl, Finset.sum_insert h1]
        simp only [Nat.cast_one, inv_one]
        gcongr
        calc
          _ ≤ ∑ _p ∈ M i, δ :=
            Finset.sum_le_sum (fun p hp => by simpa [one_div] using (hprime i p hp).2)
          _ = ((M i).card : ℝ) * δ := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) hδ
      _ = _ := by simp
  have hremove : (∑ f ∈ all.erase unit, (1 : ℝ) / (num f : ℝ)) + 1 =
      ∑ f ∈ all, (1 : ℝ) / (num f : ℝ) := by
    simpa only [hNu, Nat.cast_one, div_one] using
      Finset.sum_erase_add all (fun f => (1 : ℝ) / (num f : ℝ)) hu
  have hb := pow_one_add_le_linear k (mul_nonneg (Nat.cast_nonneg J) hδ) hJδ
  nlinarith only [hremove, hsurj, htotal, hb, mul_nonneg (Nat.cast_nonneg J) hδ]

/-- Combine the two choices of shared part over all departing products in a fixed memory. -/
theorem overlap_card_le {ι : Type*} (S : Finset ι) (sameLarge : ι → Prop)
    [DecidablePred sameLarge] (b e : ι → ℕ) (B E : Finset ℕ)
    {Y A D C M R Jδ K : ℝ} (hY : 0 < Y)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hJδ : 0 ≤ Jδ) (hK : 0 ≤ K)
    (hB : (B.card : ℝ) ≤ M) (hE : (E.card : ℝ) ≤ R)
    (hRec : (∑ x ∈ E, (1 : ℝ) / (x : ℝ)) ≤ K * Jδ)
    (hSame : ((S.filter sameLarge).card : ℝ) ≤ A * Y)
    (hIntoB : ∀ u ∈ S, ¬ sameLarge u → b u ∈ B)
    (hIntoE : ∀ u ∈ S, ¬ sameLarge u → e u ≠ 1 → e u ∈ E)
    (hNoChange : ∀ n ∈ B,
      ((S.filter (fun u => ¬ sameLarge u ∧ b u = n ∧ e u = 1)).card : ℝ) ≤ D * Y ^ (4 / 5 : ℝ))
    (hChange : ∀ n ∈ B, ∀ q ∈ E,
      ((S.filter (fun u => ¬ sameLarge u ∧ b u = n ∧ e u ≠ 1 ∧ e u = q)).card : ℝ) ≤
        C * (Y ^ (199 / 200 : ℝ) + Y / (q : ℝ)))
    (hBudget : M * (Y ^ (-(1 : ℝ) / 5) + R * Y ^ (-(1 : ℝ) / 200) + K * Jδ) ≤ 1) :
    (S.card : ℝ) ≤ (A + D + C) * Y := by
  classical
  let S' := S.filter (fun u => ¬ sameLarge u)
  let F (n : ℕ) := S'.filter (fun u => b u = n)
  have htB : Set.MapsTo b (S' : Set ι) (B : Set ℕ) := fun u hu =>
    hIntoB u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
  have hCount : (S'.card : ℝ) = ∑ n ∈ B, ((F n).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise htB
  have hF (n : ℕ) (hn : n ∈ B) :
      ((F n).card : ℝ) ≤ D * Y ^ (4 / 5 : ℝ) +
        C * (R * Y ^ (199 / 200 : ℝ) + Y * (K * Jδ)) := by
    let G := (F n).filter (fun u => e u ≠ 1)
    have hG (u : ι) (hu : u ∈ G) : u ∈ S ∧ ¬ sameLarge u ∧ b u = n ∧ e u ≠ 1 := by
      simpa [G, F, S', and_assoc] using hu
    have htE : Set.MapsTo e (G : Set ι) (E : Set ℕ) := fun u hu =>
      hIntoE u (hG u hu).1 (hG u hu).2.1 (hG u hu).2.2.2
    have hcountG : (G.card : ℝ) =
        ∑ q ∈ E, ((G.filter (fun u => e u = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise htE
    have hSplt : (F n).card = ((F n).filter (fun u => e u = 1)).card + G.card :=
      (Finset.card_filter_add_card_filter_not (fun u => e u = 1)).symm
    rw [hSplt, Nat.cast_add, hcountG]
    apply add_le_add
    · have hEq : (F n).filter (fun u => e u = 1) =
          S.filter (fun u => ¬ sameLarge u ∧ b u = n ∧ e u = 1) := by
        ext u
        simp [F, S', and_assoc]
      simpa only [hEq] using hNoChange n hn
    · calc
        _ ≤ ∑ q ∈ E, C * (Y ^ (199 / 200 : ℝ) + Y / (q : ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          have hEq : G.filter (fun u => e u = q) =
              S.filter (fun u => ¬ sameLarge u ∧ b u = n ∧ e u ≠ 1 ∧ e u = q) := by
            ext u
            simp [G, F, S', and_assoc]
          simpa only [hEq] using hChange n hn q hq
        _ = C * ((E.card : ℝ) * Y ^ (199 / 200 : ℝ) + Y * ∑ q ∈ E, (1 : ℝ) / (q : ℝ)) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add, div_eq_mul_inv]
          ring
        _ ≤ _ := by
          gcongr

  have hcountS := Finset.card_filter_add_card_filter_not (s := S) sameLarge
  rw [← hcountS, Nat.cast_add]
  have hRest : (S'.card : ℝ) ≤ M * (D * Y ^ (4 / 5 : ℝ) +
      C * (R * Y ^ (199 / 200 : ℝ) + Y * (K * Jδ))) := by
    rw [show ((S.filter (fun u => ¬ sameLarge u)).card : ℝ) = (S'.card : ℝ) from rfl, hCount]
    calc
      _ ≤ ∑ _n ∈ B, (D * Y ^ (4 / 5 : ℝ) + C * (R * Y ^ (199 / 200 : ℝ) + Y * (K * Jδ))) :=
        Finset.sum_le_sum hF
      _ = (B.card : ℝ) * (D * Y ^ (4 / 5 : ℝ) + C * (R * Y ^ (199 / 200 : ℝ) + Y * (K * Jδ))) := by simp [mul_add]
      _ ≤ M * (D * Y ^ (4 / 5 : ℝ) + C * (R * Y ^ (199 / 200 : ℝ) + Y * (K * Jδ))) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
  refine (add_le_add hSame hRest).trans ?_
  have h4 : Y ^ (4 / 5 : ℝ) = Y * Y ^ (-(1 : ℝ) / 5) := by
    calc
      _ = Y ^ (1 - 1 / 5 : ℝ) := by norm_num
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hY, Real.rpow_one]; ring_nf
  have h199 : Y ^ (199 / 200 : ℝ) = Y * Y ^ (-(1 : ℝ) / 200) := by
    calc
      _ = Y ^ (1 - 1 / 200 : ℝ) := by norm_num
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hY, Real.rpow_one]; ring_nf
  rw [h4, h199]
  have hgroup : M * (D * (Y * Y ^ (-(1 : ℝ) / 5)) +
        C * (R * (Y * Y ^ (-(1 : ℝ) / 200)) + Y * (K * Jδ))) ≤
        (D + C) * Y * (M * (Y ^ (-(1 : ℝ) / 5) + R * Y ^ (-(1 : ℝ) / 200) + K * Jδ)) := by
      have hA' : 0 ≤ M * C * Y * Y ^ (-(1 : ℝ) / 5) := by positivity
      have hB' : 0 ≤ M * D * R * Y * Y ^ (-(1 : ℝ) / 200) := by positivity
      have hC' : 0 ≤ M * D * Y * K * Jδ := by positivity
      nlinarith only [hA', hB', hC']
  have hh := hgroup.trans (mul_le_of_le_one_right (by positivity) hBudget)
  linarith only [hh]

end KCSevenOverlap

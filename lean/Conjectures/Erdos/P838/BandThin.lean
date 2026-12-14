import Conjectures.Erdos.P838.BandPath

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem sum_le_choose_color {α : Type*} (P : Finset α) (z : α → ℝ) (w : α → α → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) {k : ℕ} (hk : 0 < k) (B : ℝ)
    (hB : ∀ b ∈ P, ∑ a ∈ P.filter (fun a => z a < z b), w a b ≤ k * B) :
    ∃ f : α → Fin k, ∀ b ∈ P, ∑ a ∈ P.filter (fun a => z a < z b ∧ f a = f b), w a b ≤ B := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  suffices main : ∀ Q : Finset α, Q ⊆ P → ∃ f : α → Fin k,
      ∀ b ∈ Q, ∑ a ∈ Q.filter (fun a => z a < z b ∧ f a = f b), w a b ≤ B by
    exact main P Subset.rfl
  intro Q
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    intro hQP
    by_cases hQ : Q.Nonempty
    · obtain ⟨v, hv, hmax⟩ := Q.exists_max_image z hQ
      let R := Q.erase v
      obtain ⟨f, hf⟩ := ih R (erase_ssubset hv) ((erase_subset _ _).trans hQP)
      let E := Q.filter (fun a => z a < z v)
      have hE : ∑ a ∈ E, w a v ≤ k * B := by
        apply le_trans _ (hB v (hQP hv))
        apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a v)
        intro a ha
        exact mem_filter.mpr ⟨hQP (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
      obtain ⟨c, _, hc⟩ := exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
        (s := E) (t := (univ : Finset (Fin k))) (f := f) (w := fun a => w a v) (b := B)
        (fun _ _ => mem_univ _) univ_nonempty
        (by simpa [nsmul_eq_mul] using hE)
      let g := Function.update f v c
      have hne {a b : α} (hb : b ∈ Q) (hab : z a < z b) : a ≠ v := by
        rintro rfl
        exact (hmax b hb).not_gt hab
      refine ⟨g, fun b hb => ?_⟩
      rcases eq_or_ne b v with rfl | hbv
      · have heq : (Q.filter (fun a => z a < z b ∧ g a = g b)) = E.filter (fun a => f a = c) := by
          ext a
          simp only [E, mem_filter]
          constructor
          · rintro ⟨ha, hab, hag⟩
            refine ⟨⟨ha, hab⟩, ?_⟩
            rwa [show g a = f a from Function.update_of_ne (hne hb hab) _ _,
              show g b = c from Function.update_self _ _ _] at hag
          · rintro ⟨⟨ha, hab⟩, hac⟩
            exact ⟨ha, hab, by rw [show g a = f a from Function.update_of_ne (hne hb hab) _ _,
              show g b = c from Function.update_self _ _ _, hac]⟩
        rw [heq]
        exact hc
      · have heq : (Q.filter (fun a => z a < z b ∧ g a = g b)) =
            R.filter (fun a => z a < z b ∧ f a = f b) := by
          ext a
          simp only [R, mem_filter, mem_erase]
          have hgb : g b = f b := Function.update_of_ne hbv _ _
          constructor
          · rintro ⟨ha, hab, hag⟩
            have hav := hne hb hab
            exact ⟨⟨hav, ha⟩, hab, by rwa [show g a = f a from Function.update_of_ne hav _ _, hgb] at hag⟩
          · rintro ⟨⟨hav, ha⟩, hab, haf⟩
            exact ⟨ha, hab, by rw [show g a = f a from Function.update_of_ne hav _ _, hgb, haf]⟩
        rw [heq]
        exact hf b (mem_erase.mpr ⟨hbv, hb⟩)
    · exact ⟨fun _ => ⟨0, hk⟩, fun b hb => (hQ ⟨b, hb⟩).elim⟩

theorem exists_large_color {α β : Type*} [Fintype β] [Nonempty β]
    (P : Finset α) (f : α → β) :
    ∃ c : β, P.card ≤ Fintype.card β * (P.filter (fun a => f a = c)).card := by
  let W : β → ℕ := fun c => (P.filter (fun a => f a = c)).card
  obtain ⟨c, _, hc⟩ := (univ : Finset β).exists_max_image W univ_nonempty
  refine ⟨c, ?_⟩
  calc
    P.card = ∑ c : β, W c := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _c : β, W c := sum_le_sum (fun j hj => hc j hj)
    _ = Fintype.card β * W c := by simp

def minGap (P : Finset Pt) (a b : Pt) : ℝ := min (gap true P a b) (gap false P a b)

def edgeWeight (P : Finset Pt) (a b : Pt) : ℝ := Real.exp (-minGap P a b)

theorem exists_thin_subset {P : Finset Pt} (hP : Regular P) (ell : ℝ) {k : ℕ} (hk : 0 < k)
    (hD : capTotal P + cupTotal P ≤ k * Real.exp (-ell)) :
    ∃ S ⊆ P, P.card ≤ k * S.card ∧ ∀ b ∈ S,
      ∑ a ∈ S.filter (fun a => x a < x b), edgeWeight P a b ≤ Real.exp (-ell) := by
  obtain ⟨f, hf⟩ := sum_le_choose_color P x (edgeWeight P) (fun _ _ => Real.exp_nonneg _)
    hk (Real.exp (-ell)) (fun b hb => (weight_sum_le hP hb).trans hD)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, hc⟩ := exists_large_color P f
  let S := P.filter (fun a => f a = c)
  have hSCard : P.card ≤ k * S.card := by
    rw [Fintype.card_fin] at hc
    dsimp [S]
    convert hc using 3
    ext a
    simp
  refine ⟨S, filter_subset _ _, hSCard, fun b hb => ?_⟩
  have hbc := (mem_filter.mp hb).2
  convert hf b (mem_filter.mp hb).1 using 2
  ext a
  simp only [S, mem_filter, hbc]
  tauto

theorem thin_gap_lower {P S : Finset Pt} {ell : ℝ}
    (hWeight : ∀ b ∈ S, ∑ a ∈ S.filter (fun a => x a < x b), edgeWeight P a b ≤ Real.exp (-ell))
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    ell ≤ minGap P a b := by
  have hh : edgeWeight P a b ≤ Real.exp (-ell) := by
    refine le_trans ?_ (hWeight b hb)
    exact single_le_sum (f := fun a => edgeWeight P a b) (fun a _ => Real.exp_nonneg _)
      (mem_filter.mpr ⟨ha, hab⟩)
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hh)

theorem thin_count_upper {P S : Finset Pt} {ell : ℝ}
    (hWeight : ∀ b ∈ S, ∑ a ∈ S.filter (fun a => x a < x b), edgeWeight P a b ≤ Real.exp (-ell))
    {b : Pt} (hb : b ∈ S) (h : ℝ) :
    ((S.filter (fun a => x a < x b ∧ minGap P a b < h)).card : ℝ) ≤ Real.exp (h - ell) := by
  let T := S.filter (fun a => x a < x b ∧ minGap P a b < h)
  have hh : ∑ a ∈ T, edgeWeight P a b ≤ Real.exp (-ell) := by
    apply le_trans _ (hWeight b hb)
    apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => Real.exp_nonneg _)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  have hc : (T.card : ℝ) * Real.exp (-h) ≤ Real.exp (-ell) := by
    apply le_trans _ hh
    calc
      _ = ∑ _a ∈ T, Real.exp (-h) := by simp
      _ ≤ _ := sum_le_sum (fun a ha => Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp ha).2.2.le))
  rw [show h - ell = -ell - -h by ring, Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hc

end Erdos838

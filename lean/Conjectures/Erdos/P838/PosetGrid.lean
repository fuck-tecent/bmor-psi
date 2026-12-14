import Conjectures.Erdos.P838.PosetOrders

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*} {s : Finset α} {π : α → ℝ}

def prefixMass (s : Finset α) (π u : α → ℝ) (i : α) : ℝ :=
  ∑ j ∈ s.filter (fun j => u j < u i), π j

def midrank (s : Finset α) (π u : α → ℝ) (i : α) : ℝ := prefixMass s π u i + π i / 2

theorem prefixMass_add_le_of_lt (hπ : IsLaw s π) (u : α → ℝ) {i j : α}
    (hi : i ∈ s) (hij : u i < u j) : prefixMass s π u i + π i ≤ prefixMass s π u j := by
  unfold prefixMass
  have hs : insert i (s.filter fun k => u k < u i) ⊆ s.filter fun k => u k < u j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨hi, hij⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans hij⟩
  have hn : i ∉ s.filter (fun k => u k < u i) := by simp
  simpa [Finset.sum_insert hn, add_comm] using
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun k hk _ => (hπ.pos k (Finset.mem_filter.mp hk).1).le)

theorem midrank_lt_of_lt (hπ : IsLaw s π) {u : α → ℝ} {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (hij : u i < u j) : midrank s π u i < midrank s π u j := by
  unfold midrank
  linarith [prefixMass_add_le_of_lt hπ u hi hij, hπ.pos i hi, hπ.pos j hj]

theorem midrank_lt_iff (hπ : IsLaw s π) {u : α → ℝ} {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (hu : Set.InjOn u (s : Set α)) : midrank s π u i < midrank s π u j ↔ u i < u j := by
  refine ⟨fun h => ?_, midrank_lt_of_lt hπ hi hj⟩
  rcases lt_trichotomy (u i) (u j) with hlt | he | hgt
  · exact hlt
  · have h' := hu hi hj he
    subst j
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (midrank_lt_of_lt hπ hj hi hgt)).elim

theorem midrank_pos_lt_one (hπ : IsLaw s π) (u : α → ℝ) {i : α} (hi : i ∈ s) :
    0 < midrank s π u i ∧ midrank s π u i < 1 := by
  have hn : i ∉ s.filter (fun k => u k < u i) := by simp
  have hsub : insert i (s.filter (fun k => u k < u i)) ⊆ s :=
    Finset.insert_subset hi (Finset.filter_subset _ _)
  have hlo : 0 ≤ prefixMass s π u i :=
    Finset.sum_nonneg fun j hj => (hπ.pos j (Finset.mem_filter.mp hj).1).le
  have hhi := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => (hπ.pos j hj).le)
  rw [Finset.sum_insert hn, hπ.total] at hhi
  change π i + prefixMass s π u i ≤ 1 at hhi
  dsimp [midrank]
  exact ⟨by linarith [hπ.pos i hi], by linarith [hπ.pos i hi]⟩

theorem mass_midrank_interval_le (hπ : IsLaw s π) {u : α → ℝ}
    (hu : Set.InjOn u (s : Set α)) {δ : ℝ} (hδ : ∀ i ∈ s, π i ≤ δ)
    {lo hi : ℝ} (hlh : lo ≤ hi) :
    ∑ i ∈ s.filter (fun i => lo ≤ midrank s π u i ∧ midrank s π u i ≤ hi), π i ≤ hi - lo + δ := by
  let C := s.filter (fun i => lo ≤ midrank s π u i ∧ midrank s π u i ≤ hi)
  have hsub : C ⊆ s := Finset.filter_subset _ _
  have hd : 0 ≤ δ := (hπ.pos _ hπ.nonempty.choose_spec).le.trans (hδ _ hπ.nonempty.choose_spec)
  have hsep : (C : Set α).Pairwise (fun i j =>
      prefixMass s π u i + π i ≤ prefixMass s π u j ∨ prefixMass s π u j + π j ≤ prefixMass s π u i) := by
    intro i hi j hj hne
    change i ∈ C at hi
    change j ∈ C at hj
    rcases lt_or_gt_of_ne (fun h => hne (hu (hsub hi) (hsub hj) h)) with hij | hji
    · exact Or.inl (prefixMass_add_le_of_lt hπ u (hsub hi) hij)
    · exact Or.inr (prefixMass_add_le_of_lt hπ u (hsub hj) hji)
  have hb (i : α) (hi' : i ∈ C) :
      lo - δ / 2 ≤ prefixMass s π u i ∧ prefixMass s π u i + π i ≤ hi + δ / 2 := by
    have h := (Finset.mem_filter.mp hi').2
    change lo ≤ prefixMass s π u i + π i / 2 ∧ prefixMass s π u i + π i / 2 ≤ hi at h
    exact ⟨by linarith [h.1, hδ i (hsub hi')], by linarith [h.2, hδ i (hsub hi')]⟩
  have h := (packed_intervals (fun i hi => hπ.pos i (hsub hi)) hsep (by linarith) hb).1
  change (∑ i ∈ C, π i) ≤ _
  linarith

def gridBin (m : ℕ) (t : ℝ) : ℕ := ⌊(m : ℝ) * t⌋₊

theorem gridBin_monotone (m : ℕ) : Monotone (gridBin m) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))

theorem gridBin_lt {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : gridBin m t < m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (Nat.floor_lt (mul_nonneg hm'.le ht.1)).mpr
  simpa using mul_lt_mul_of_pos_left ht.2 hm'

theorem gridBin_bounds {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (gridBin m t : ℝ) / m ≤ t ∧ t < ((gridBin m t : ℝ) + 1) / m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hr⟩ := (Nat.floor_eq_iff (mul_nonneg hm'.le ht)).mp (rfl : gridBin m t = gridBin m t)
  exact ⟨(div_le_iff₀ hm').mpr (by simpa [mul_comm] using hl),
    (lt_div_iff₀ hm').mpr (by simpa [mul_comm] using hr)⟩

theorem pushLaw_midrank_bin_le (hπ : IsLaw s π) {u : α → ℝ} (hu : Set.InjOn u (s : Set α))
    {δ : ℝ} (hδ : ∀ i ∈ s, π i ≤ δ) {m : ℕ} {b : ℝ → ℕ}
    (hbin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (b t : ℝ) / m ≤ t ∧ t ≤ (b t + 1 : ℝ) / m)
    (hm : 0 < m) (j : ℕ) : pushLaw s π (b ∘ midrank s π u) j ≤ (m : ℝ)⁻¹ + δ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let lo := (j : ℝ) / m
  let hi := (j + 1 : ℝ) / m
  have hwidth : hi - lo = (m : ℝ)⁻¹ := by
    dsimp [hi, lo]
    rw [add_div, one_div, add_sub_cancel_left]
  have hle : lo ≤ hi := by linarith [inv_pos.mpr hm', hwidth]
  unfold pushLaw
  rw [← hwidth, Finset.filter_congr_decidable]
  refine le_trans ?_ (mass_midrank_interval_le hπ hu hδ hle)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => (hπ.pos i (Finset.mem_filter.mp hi).1).le)
  intro i hi'
  obtain ⟨his, hij⟩ := Finset.mem_filter.mp hi'
  have hbound := hbin (midrank s π u i) (midrank_pos_lt_one hπ u his)
  change b (midrank s π u i) = j at hij
  rw [hij] at hbound
  exact Finset.mem_filter.mpr ⟨his, hbound⟩

theorem sum_pushLaw_mul (f : α → β) (g : β → ℝ) :
    ∑ j ∈ s.image f, pushLaw s π f j * g j = ∑ i ∈ s, π i * g (f i) := by
  unfold pushLaw
  simp_rw [Finset.sum_mul]
  have he : ∀ j ∈ s.image f, (∑ i ∈ s.filter (fun i => f i = j), π i * g j) =
      ∑ i ∈ s.filter (fun i => f i = j), π i * g (f i) := by
    intro j _
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl he, Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi)]

def pairMass (s : Finset α) (π : α → ℝ) (P : α → α → Prop) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, π i * (π j * if P i j then 1 else 0)

theorem pairMass_comparable (R : α → α → Prop) :
    pairMass s π (fun i j => R i j ∨ R j i) = comparableProb s R π := by
  unfold pairMass comparableProb
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem pairMass_pushLaw (f : α → β) (P : β → β → Prop) :
    pairMass (s.image f) (pushLaw s π f) P = pairMass s π (fun i j => P (f i) (f j)) := by
  simp only [pairMass, ← Finset.mul_sum]
  simp_rw [sum_pushLaw_mul]

theorem pairMass_tie_le (hπ : IsLaw s π) (f : α → β) {B : ℝ}
    (hb : ∀ j ∈ s.image f, pushLaw s π f j ≤ B) : pairMass s π (fun i j => f i = f j) ≤ B := by
  rw [← pairMass_pushLaw f Eq]
  let t := s.image f
  let q := pushLaw s π f
  have hq := hπ.project f
  have he (i : β) (hi : i ∈ t) : (∑ j ∈ t, q j * (if i = j then 1 else 0)) = q i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · exact fun hn => (hn hi).elim
  unfold pairMass
  simp_rw [← Finset.mul_sum]
  change (∑ i ∈ t, q i * ∑ j ∈ t, q j * (if i = j then 1 else 0)) ≤ B
  calc
    _ = ∑ i ∈ t, q i * q i := Finset.sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ ∑ i ∈ t, q i * B := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hq.pos i hi).le
    _ = B := by rw [← Finset.sum_mul, hq.total, one_mul]

theorem comparableProb_cell_lower {u v : α → ℝ} {bu bv : ℝ → ℕ} (hπ : IsLaw s π)
    (hu : Monotone bu) (hv : Monotone bv) {B₁ B₂ : ℝ}
    (hbu : ∀ j, pushLaw s π (bu ∘ u) j ≤ B₁)
    (hbv : ∀ j, pushLaw s π (bv ∘ v) j ≤ B₂) :
    comparableProb s (reversal u v) π - B₁ - B₂ ≤
      comparableProb (s.image (cell u v bu bv)) cellOrder (pushLaw s π (cell u v bu bv)) := by
  let P := fun i j => reversal u v i j ∨ reversal u v j i
  let Q := fun i j => cellOrder (cell u v bu bv i) (cell u v bu bv j) ∨
    cellOrder (cell u v bu bv j) (cell u v bu bv i)
  let U := fun i j => bu (u i) = bu (u j)
  let V := fun i j => bv (v i) = bv (v j)
  have h₁ : pairMass s π U ≤ B₁ := pairMass_tie_le hπ (bu ∘ u) (fun j _ => hbu j)
  have h₂ : pairMass s π V ≤ B₂ := pairMass_tie_le hπ (bv ∘ v) (fun j _ => hbv j)
  have hQ (i j : α) (h : reversal u v i j) (hU : ¬ U i j) (hV : ¬ V i j) :
      cellOrder (cell u v bu bv i) (cell u v bu bv j) :=
    ⟨lt_of_le_of_ne (hu h.1.le) hU, lt_of_le_of_ne (hv h.2.le) (Ne.symm hV)⟩
  have hs : pairMass s π P ≤ pairMass s π Q + pairMass s π U + pairMass s π V := by
    simp only [pairMass, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hnonneg := mul_nonneg (hπ.pos i hi).le (hπ.pos j hj).le
    have hgood : P i j → ¬ U i j → ¬ V i j → Q i j :=
      fun h hU hV => h.elim (fun hd => Or.inl (hQ i j hd hU hV))
        (fun hd => Or.inr (hQ j i hd (Ne.symm hU) (Ne.symm hV)))
    by_cases h : P i j <;> by_cases hq : Q i j <;> by_cases hU : U i j <;> by_cases hV : V i j
    all_goals
      first
      | exact (hq (hgood h hU hV)).elim
      | simp only [h, hq, hU, hV, ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero]
        nlinarith
  have he : @Finset.image α (ℕ × ℕ) (Classical.decEq _) (cell u v bu bv) s =
      s.image (cell u v bu bv) := by ext j; simp
  rw [← pairMass_comparable, ← pairMass_comparable, ← he, pairMass_pushLaw]
  change pairMass s π P - B₁ - B₂ ≤ pairMass s π Q
  linarith

end Erdos838.Poset

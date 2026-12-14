import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDefs

/- Counting bound for degenerate samples in the schedule space. -/

namespace GBDiag.Schedule
open Finset
open scoped Classical BigOperators
noncomputable section

private lemma card_rad_ge {m N : ℕ} (hN : m ≤ N) : m ≤ (rad N).card := by
  rw [rad, Int.card_Icc]
  omega

private lemma card_seg_ge {m N : ℕ} (hN : m ≤ N) : m ≤ (seg N).card := by
  rw [seg, Int.card_Icc]
  omega

private lemma nonempty_of_le_card {α : Type*} {S : Finset α} {m : ℕ}
    (hm : 1 ≤ m) (hS : m ≤ S.card) : S.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le hm hS)

private lemma expect_le_const {α : Type*} {S : Finset α} {f : α → ℝ} {c : ℝ}
    (hS : S.Nonempty) (hf : ∀ x ∈ S, f x ≤ c) : (𝔼 x ∈ S, f x) ≤ c := by
  calc
    (𝔼 x ∈ S, f x) ≤ 𝔼 _x ∈ S, c := Finset.expect_le_expect hf
    _ = c := Finset.expect_const hS c

private lemma expect_ind_le_inv {α : Type*} {S : Finset α} {P : α → Prop}
    [DecidablePred P] {m : ℕ}
    (hm : 1 ≤ m) (hS : m ≤ S.card)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x = y) :
    (𝔼 x ∈ S, if P x then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hS_le : (m : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hS
  have hcard : (S.filter P).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact huniq x hx.1 y hy.1 hx.2 hy.2
  rw [Finset.expect_eq_sum_div_card]
  have hsum : (∑ x ∈ S, if P x then (1 : ℝ) else 0) = ((S.filter P).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  calc
    ((S.filter P).card : ℝ) / (S.card : ℝ)
        ≤ 1 / (S.card : ℝ) := by
          gcongr
          exact_mod_cast hcard
    _ ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hS_le

private lemma expect_sum_comm {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    (𝔼 x ∈ S, ∑ y ∈ T, f x y) = ∑ y ∈ T, 𝔼 x ∈ S, f x y := by
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_div]
  rw [Finset.sum_comm]

private lemma expect_prod_fst {α β : Type*} {A : Finset α} {B : Finset β}
    (hB : B.Nonempty) (f : α → ℝ) :
    (𝔼 p ∈ A ×ˢ B, f p.1) = 𝔼 a ∈ A, f a := by
  rw [Finset.expect_product]
  simp only [Finset.expect_const hB]

private lemma expect_prod_snd {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (f : β → ℝ) :
    (𝔼 p ∈ A ×ˢ B, f p.2) = 𝔼 b ∈ B, f b := by
  rw [Finset.expect_product, Finset.expect_comm]
  simp only [Finset.expect_const hA]

private lemma expect_space_eq (Z Y P Q : ℕ) (f : Sample → ℝ) :
    (𝔼 s ∈ space Z Y P Q, f s) =
    𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, 𝔼 p₁ ∈ seg P, 𝔼 p₂ ∈ seg P, 𝔼 q₁ ∈ seg Q, 𝔼 q₂ ∈ seg Q,
      f ((h, g), ((p₁, p₂), (q₁, q₂))) := by
  simp only [space, Finset.expect_product]

private lemma irregular_pointwise {j a b C B : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (s : Sample) :
    (if Regular j a b C B s then (0 : ℝ) else 1) ≤
      (if s.1.1 = 0 then (1 : ℝ) else 0) +
      (if s.1.2 = 0 then (1 : ℝ) else 0) +
      (if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) +
      (if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) +
      (if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) +
      (if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) +
      ∑ i ∈ band B, (if step j s i = 0 then (1 : ℝ) else 0) := by
  have h01 : (0 : ℝ) ≤ (if s.1.1 = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h02 : (0 : ℝ) ≤ (if s.1.2 = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h03 : (0 : ℝ) ≤ (if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h04 : (0 : ℝ) ≤ (if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h05 : (0 : ℝ) ≤ (if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have h06 : (0 : ℝ) ≤ (if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have h07 : (0 : ℝ) ≤ ∑ i ∈ band B, (if step j s i = 0 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hreg : Regular j a b C B s
  · simp only [hreg, ↓reduceIte]
    linarith
  · simp only [hreg, ↓reduceIte]
    by_cases h1 : s.1.1 = 0
    · have : (if s.1.1 = 0 then (1 : ℝ) else 0) = 1 := by simp [h1]
      linarith
    by_cases h2 : s.1.2 = 0
    · have : (if s.1.2 = 0 then (1 : ℝ) else 0) = 1 := by simp [h2]
      linarith
    by_cases h3 : s.2.1.2 = s.2.1.1
    · have : (if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) = 1 := by simp [h3]
      linarith
    by_cases h4 : s.2.2.2 = s.2.2.1
    · have : (if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) = 1 := by simp [h4]
      linarith
    by_cases h5 : u j a s = v j b s
    · have : (if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) = 1 := by simp [h2, h5]
      linarith
    by_cases h6 : u j a s = -v j b s
    · have : (if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) = 1 := by simp [h2, h6]
      linarith
    by_cases h7 : ∃ i ∈ band B, step j s i = 0
    · obtain ⟨i, hi, hstep⟩ := h7
      have hle : (1 : ℝ) ≤ ∑ i' ∈ band B, (if step j s i' = 0 then (1 : ℝ) else 0) := by
        calc
          (1 : ℝ) = if step j s i = 0 then (1 : ℝ) else 0 := by simp [hstep]
          _ ≤ ∑ i' ∈ band B, (if step j s i' = 0 then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun i' => if step j s i' = 0 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hi
      linarith
    · exfalso
      apply hreg
      refine ⟨h1, h2, ?_⟩
      have hu : u j a s ≠ 0 := by
        rw [u]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.mpr h3)
        · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
        · split_ifs <;> simp [h1]
      have hv : v j b s ≠ 0 := by
        rw [v]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.mpr h4)
        · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
        · split_ifs <;> simp [h2]
      have huv_sub : u j a s - v j b s ≠ 0 := sub_ne_zero.mpr h5
      have huv_add : u j a s + v j b s ≠ 0 := by
        intro hadd
        exact h6 (eq_neg_of_add_eq_zero_left hadd)
      have hprod : ∏ i ∈ band B, k j C s i ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [k]
        refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)) ?_
        intro hstep
        exact h7 ⟨i, hi, hstep⟩
      rw [disc]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv_sub) huv_add) hprod

private lemma expect_v_eq_le {m j b Q : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hQ : m ≤ Q)
    (h g p₁ p₂ q₁ target : ℤ) :
    (𝔼 q₂ ∈ seg Q, if g ≠ 0 ∧ v j b ((h, g), ((p₁, p₂), (q₁, q₂))) = target
      then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
  refine expect_ind_le_inv hm (card_seg_ge hQ) ?_
  intro q₂ _ q₂' _ hq hq'
  have hc : (b : ℤ) * (if j = 3 then g else 1) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)) ?_
    split_ifs <;> simp [hq.1]
  have heq : v j b ((h, g), ((p₁, p₂), (q₁, q₂))) = v j b ((h, g), ((p₁, p₂), (q₁, q₂'))) :=
    hq.2.trans hq'.2.symm
  simp only [v] at heq
  have hsub : q₂ - q₁ = q₂' - q₁ := mul_left_cancel₀ hc heq
  omega

theorem irregular_prob {m j a b C B Z Y P Q : ℕ}
    (hm : 1 ≤ m) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hZ : m ≤ Z) (hY : m ≤ Y) (hP : m ≤ P) (hQ : m ≤ Q) :
    (𝔼 s ∈ space Z Y P Q, if Regular j a b C B s then (0 : ℝ) else 1) ≤
      ((B:ℝ) + 6) / m := by
  have hZ_ne : (rad Z).Nonempty := nonempty_of_le_card hm (card_rad_ge hZ)
  have hY_ne : (rad Y).Nonempty := nonempty_of_le_card hm (card_rad_ge hY)
  have hP_ne : (seg P).Nonempty := nonempty_of_le_card hm (card_seg_ge hP)
  have hQ_ne : (seg Q).Nonempty := nonempty_of_le_card hm (card_seg_ge hQ)
  have hZY_ne : (rad Z ×ˢ rad Y).Nonempty := hZ_ne.product hY_ne
  have hPP_ne : (seg P ×ˢ seg P).Nonempty := hP_ne.product hP_ne
  have hQQ_ne : (seg Q ×ˢ seg Q).Nonempty := hQ_ne.product hQ_ne
  have hPQ_ne : ((seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q)).Nonempty := hPP_ne.product hQQ_ne
  have h1 : (𝔼 s ∈ space Z Y P Q, if s.1.1 = 0 then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
    rw [space, expect_prod_fst hPQ_ne (fun hg : ℤ × ℤ => if hg.1 = 0 then (1 : ℝ) else 0),
      expect_prod_fst hY_ne (fun h : ℤ => if h = 0 then (1 : ℝ) else 0)]
    exact expect_ind_le_inv hm (card_rad_ge hZ) fun x _ y _ hx hy => hx.trans hy.symm
  have h2 : (𝔼 s ∈ space Z Y P Q, if s.1.2 = 0 then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
    rw [space, expect_prod_fst hPQ_ne (fun hg : ℤ × ℤ => if hg.2 = 0 then (1 : ℝ) else 0),
      expect_prod_snd hZ_ne (fun g : ℤ => if g = 0 then (1 : ℝ) else 0)]
    exact expect_ind_le_inv hm (card_rad_ge hY) fun x _ y _ hx hy => hx.trans hy.symm
  have h3 : (𝔼 s ∈ space Z Y P Q, if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
    rw [space,
      expect_prod_snd hZY_ne (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => if pq.1.2 = pq.1.1 then (1 : ℝ) else 0),
      expect_prod_fst hQQ_ne (fun p : ℤ × ℤ => if p.2 = p.1 then (1 : ℝ) else 0),
      Finset.expect_product]
    refine expect_le_const hP_ne fun _ _ => ?_
    exact expect_ind_le_inv hm (card_seg_ge hP) fun x _ y _ hx hy => hx.trans hy.symm
  have h4 : (𝔼 s ∈ space Z Y P Q, if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
    rw [space,
      expect_prod_snd hZY_ne (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => if pq.2.2 = pq.2.1 then (1 : ℝ) else 0),
      expect_prod_snd hPP_ne (fun q : ℤ × ℤ => if q.2 = q.1 then (1 : ℝ) else 0),
      Finset.expect_product]
    refine expect_le_const hQ_ne fun _ _ => ?_
    exact expect_ind_le_inv hm (card_seg_ge hQ) fun x _ y _ hx hy => hx.trans hy.symm
  have h5 : (𝔼 s ∈ space Z Y P Q, if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) ≤
      1 / (m : ℝ) := by
    rw [expect_space_eq]
    dsimp only
    refine expect_le_const hZ_ne fun h _ => expect_le_const hY_ne fun g _ =>
      expect_le_const hP_ne fun p₁ _ => expect_le_const hP_ne fun p₂ _ =>
      expect_le_const hQ_ne fun q₁ _ => ?_
    have hcongr : ∀ q₂ ∈ seg Q,
        (if g ≠ 0 ∧ u j a ((h, g), ((p₁, p₂), (q₁, q₂))) =
            v j b ((h, g), ((p₁, p₂), (q₁, q₂))) then (1 : ℝ) else 0) =
        (if g ≠ 0 ∧ v j b ((h, g), ((p₁, p₂), (q₁, q₂))) =
            (a : ℤ) * (if j = 1 then 1 else h) * (p₂ - p₁) then (1 : ℝ) else 0) := by
      intro q₂ _
      apply if_congr _ rfl rfl
      simp only [u, eq_comm]
    rw [Finset.expect_congr rfl hcongr]
    exact expect_v_eq_le hm hb hQ h g p₁ p₂ q₁ _
  have h6 : (𝔼 s ∈ space Z Y P Q, if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) ≤
      1 / (m : ℝ) := by
    rw [expect_space_eq]
    dsimp only
    refine expect_le_const hZ_ne fun h _ => expect_le_const hY_ne fun g _ =>
      expect_le_const hP_ne fun p₁ _ => expect_le_const hP_ne fun p₂ _ =>
      expect_le_const hQ_ne fun q₁ _ => ?_
    have hcongr : ∀ q₂ ∈ seg Q,
        (if g ≠ 0 ∧ u j a ((h, g), ((p₁, p₂), (q₁, q₂))) =
            -v j b ((h, g), ((p₁, p₂), (q₁, q₂))) then (1 : ℝ) else 0) =
        (if g ≠ 0 ∧ v j b ((h, g), ((p₁, p₂), (q₁, q₂))) =
            -((a : ℤ) * (if j = 1 then 1 else h) * (p₂ - p₁)) then (1 : ℝ) else 0) := by
      intro q₂ _
      apply if_congr _ rfl rfl
      simp only [u]
      exact ⟨fun ⟨hg, he⟩ => ⟨hg, by omega⟩, fun ⟨hg, he⟩ => ⟨hg, by omega⟩⟩
    rw [Finset.expect_congr rfl hcongr]
    exact expect_v_eq_le hm hb hQ h g p₁ p₂ q₁ _
  have h7 : ∀ i ∈ band B,
      (𝔼 s ∈ space Z Y P Q, if step j s i = 0 then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
    intro i _
    have hcongr : ∀ s ∈ space Z Y P Q,
        (if step j s i = 0 then (1 : ℝ) else 0) =
        (if (i : ℤ) * (if j = 3 then s.1.1 else 1) + s.1.2 = 0 then (1 : ℝ) else 0) :=
      fun s _ => if_congr (by rfl) rfl rfl
    rw [Finset.expect_congr rfl hcongr, space,
      expect_prod_fst hPQ_ne (fun hg : ℤ × ℤ =>
        if (i : ℤ) * (if j = 3 then hg.1 else 1) + hg.2 = 0 then (1 : ℝ) else 0),
      Finset.expect_product]
    refine expect_le_const hZ_ne fun h _ => ?_
    refine expect_ind_le_inv hm (card_rad_ge hY) ?_
    intro g _ g' _ hg hg'
    exact add_left_cancel (hg.trans hg'.symm)
  have h7sum : (𝔼 s ∈ space Z Y P Q, ∑ i ∈ band B, if step j s i = 0 then (1 : ℝ) else 0) ≤
      (B : ℝ) / (m : ℝ) := by
    rw [expect_sum_comm]
    calc
      (∑ i ∈ band B, 𝔼 s ∈ space Z Y P Q, if step j s i = 0 then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ band B, (1 / (m : ℝ)) := Finset.sum_le_sum h7
      _ = ((band B).card : ℝ) * (1 / (m : ℝ)) := by simp
      _ = (B : ℝ) / (m : ℝ) := by
        rw [band, Nat.card_Ico, show 2 * B - B = B by omega]
        ring
  calc
    (𝔼 s ∈ space Z Y P Q, if Regular j a b C B s then (0 : ℝ) else 1)
        ≤ 𝔼 s ∈ space Z Y P Q,
            ((if s.1.1 = 0 then (1 : ℝ) else 0) +
             (if s.1.2 = 0 then (1 : ℝ) else 0) +
             (if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) +
             (if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) +
             (if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) +
             (if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) +
             ∑ i ∈ band B, (if step j s i = 0 then (1 : ℝ) else 0)) :=
          Finset.expect_le_expect fun s _ => irregular_pointwise ha hb hC s
    _ = (𝔼 s ∈ space Z Y P Q, if s.1.1 = 0 then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, if s.1.2 = 0 then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, if s.2.1.2 = s.2.1.1 then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, if s.2.2.2 = s.2.2.1 then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, if s.1.2 ≠ 0 ∧ u j a s = v j b s then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, if s.1.2 ≠ 0 ∧ u j a s = -v j b s then (1 : ℝ) else 0) +
        (𝔼 s ∈ space Z Y P Q, ∑ i ∈ band B, if step j s i = 0 then (1 : ℝ) else 0) := by
          simp only [Finset.expect_add_distrib]
    _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) +
        1 / (m : ℝ) + 1 / (m : ℝ) + (B : ℝ) / (m : ℝ) := by linarith
    _ = ((B : ℝ) + 6) / m := by ring

end
end GBDiag.Schedule

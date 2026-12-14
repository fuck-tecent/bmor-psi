import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

private lemma prod_one_add_eq_sum_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 + f p) = ∑ r ∈ S.powerset, ∏ p ∈ r, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_powerset] at hr1
      rw [Finset.mem_image] at hr2
      rcases hr2 with ⟨t, _, rfl⟩
      exact hxs (hr1 (Finset.mem_insert_self x t))
    rw [Finset.sum_union hdisj]
    rw [Finset.sum_image (by
      intro t1 ht1 t2 ht2 hEq
      simp only [Finset.mem_coe, Finset.mem_powerset] at ht1 ht2
      have h1 : x ∉ t1 := fun h => hxs (ht1 h)
      have h2 : x ∉ t2 := fun h => hxs (ht2 h)
      have := congr_arg (fun u => Finset.erase u x) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
    have hterm : ∑ t ∈ s.powerset, ∏ p ∈ insert x t, f p =
        f x * ∑ t ∈ s.powerset, ∏ p ∈ t, f p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_insert (fun h => hxs (Finset.mem_powerset.mp ht h))]
    rw [hterm]
    ring

private lemma sum_neg_one_pow_powerset (S : Finset ℕ) :
    ∑ r ∈ S.powerset, (-1 : ℝ) ^ r.card = if S = ∅ then 1 else 0 := by
  have h := prod_one_add_eq_sum_powerset S (fun _ => (-1 : ℝ))
  have h1 : ∑ r ∈ S.powerset, (-1 : ℝ) ^ r.card = ∏ _p ∈ S, (1 + (-1 : ℝ)) := by
    rw [h]
    refine Finset.sum_congr rfl fun r _ => by simp
  rw [h1]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero hx (by ring)

theorem Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare : (by
  classical
  exact ∀ (P : Finset ℕ) (D : Finset (Finset ℕ)) (h : ℕ → ℝ),
    ∅ ∈ D → D ⊆ P.powerset →
    (∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D) →
    (∀ p ∈ P, 0 < h p ∧ h p < 1) →
    let g := fun p : ℕ => h p / (1-h p)
    let w := fun d : Finset ℕ => ∏ p ∈ d, g p
    let G := ∑ d ∈ D, w d
    let F := fun a : Finset ℕ → ℝ =>
      ∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)
    let a := fun d : Finset ℕ =>
      (-1 : ℝ)^d.card / G * (∏ p ∈ d, (1+g p)) *
        (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
    let c := fun f : Finset ℕ =>
      ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e
    (∀ b : Finset ℕ → ℝ, b ∅ = 1 → 1/G ≤ F b) ∧
    a ∅ = 1 ∧ F a = 1/G ∧ (∀ d ∈ D, |a d| ≤ 1) ∧
    (∀ S ∈ P.powerset, |c S| ≤ (3 : ℝ)^S.card ∧
      (∑ f ∈ S.powerset, c f) = (∑ d ∈ D.filter (fun d => d ⊆ S), a d)^2)) := by
  classical
  intro P D h h0D hDP hdown hh
  let g : ℕ → ℝ := fun p => h p / (1 - h p)
  let w : Finset ℕ → ℝ := fun d => ∏ p ∈ d, g p
  let G : ℝ := ∑ d ∈ D, w d
  let F : (Finset ℕ → ℝ) → ℝ := fun a =>
    ∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)
  let a : Finset ℕ → ℝ := fun d =>
    (-1 : ℝ) ^ d.card / G * (∏ p ∈ d, (1 + g p)) *
      (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
  let c : Finset ℕ → ℝ := fun f =>
    ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e
  change (∀ b : Finset ℕ → ℝ, b ∅ = 1 → 1 / G ≤ F b) ∧
    a ∅ = 1 ∧ F a = 1 / G ∧ (∀ d ∈ D, |a d| ≤ 1) ∧
    (∀ S ∈ P.powerset, |c S| ≤ (3 : ℝ) ^ S.card ∧
      (∑ f ∈ S.powerset, c f) = (∑ d ∈ D.filter (fun d => d ⊆ S), a d) ^ 2)
  have hg_pos : ∀ p ∈ P, 0 < g p := by
    intro p hp
    have ⟨h1, h2⟩ := hh p hp
    dsimp only [g]
    exact div_pos h1 (by linarith)
  have hw_pos : ∀ d ∈ P.powerset, 0 < w d := fun d hd =>
    Finset.prod_pos fun p hp => hg_pos p (Finset.mem_powerset.mp hd hp)
  have hw_pos_D : ∀ d ∈ D, 0 < w d := fun d hd => hw_pos d (hDP hd)
  have hG_pos : 0 < G := by
    dsimp only [G]
    have h1 : w ∅ ≤ ∑ d ∈ D, w d :=
      Finset.single_le_sum (fun d hd => le_of_lt (hw_pos_D d hd)) h0D
    have h2 : w ∅ = 1 := by simp [w]
    linarith
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hH_mul_inv : ∀ d ∈ D, ∀ e ∈ D,
      ∏ p ∈ d ∪ e, h p = (∏ p ∈ d, h p) * (∏ p ∈ e, h p) * (∏ p ∈ d ∩ e, (1 + (g p)⁻¹)) := by
    intro d hd e he
    have hprod_inter_ne : ∏ p ∈ d ∩ e, h p ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hpP : p ∈ P := Finset.mem_powerset.mp (hDP hd) (Finset.mem_inter.mp hp).1
      exact ne_of_gt (hh p hpP).1
    have hinv_eq : ∏ p ∈ d ∩ e, (1 + (g p)⁻¹) = (∏ p ∈ d ∩ e, h p)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpP : p ∈ P := Finset.mem_powerset.mp (hDP hd) (Finset.mem_inter.mp hp).1
      have ⟨h1, h2⟩ := hh p hpP
      dsimp only [g]
      have hne1 : h p ≠ 0 := ne_of_gt h1
      have hne2 : 1 - h p ≠ 0 := by linarith
      field_simp
      ring
    rw [hinv_eq]
    have hui := Finset.prod_union_inter (s₁ := d) (s₂ := e) (f := h)
    calc ∏ p ∈ d ∪ e, h p
        = ((∏ p ∈ d ∪ e, h p) * (∏ p ∈ d ∩ e, h p)) * (∏ p ∈ d ∩ e, h p)⁻¹ := by
          rw [mul_inv_cancel_right₀ hprod_inter_ne]
      _ = (∏ p ∈ d, h p) * (∏ p ∈ e, h p) * (∏ p ∈ d ∩ e, h p)⁻¹ := by rw [hui]
  let Y : (Finset ℕ → ℝ) → Finset ℕ → ℝ := fun b k =>
    ∑ d ∈ D.filter (fun d => k ⊆ d), b d * (∏ p ∈ d, h p)
  have hF_diag : ∀ b : Finset ℕ → ℝ, F b = ∑ k ∈ D, (w k)⁻¹ * (Y b k) ^ 2 := by
    intro b
    have hstep1 : F b = ∑ d ∈ D, ∑ e ∈ D,
        ∑ k ∈ D, if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0 := by
      dsimp only [F]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
      rw [hH_mul_inv d hd e he, prod_one_add_eq_sum_powerset]
      have hsub : (d ∩ e).powerset ⊆ D := fun k hk =>
        hdown d hd k ((Finset.mem_powerset.mp hk).trans Finset.inter_subset_left)
      have hfilt : D.filter (fun k => k ⊆ d ∧ k ⊆ e) = (d ∩ e).powerset := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · intro h12; exact ⟨hdown d hd k h12.1, h12⟩
      rw [← Finset.sum_filter, hfilt, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_inv_distrib]
      dsimp only [w]
      ring
    rw [hstep1]
    have hswap : ∑ d ∈ D, ∑ e ∈ D, ∑ k ∈ D,
          (if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0) =
        ∑ k ∈ D, ∑ d ∈ D, ∑ e ∈ D,
          (if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0) := by
      calc ∑ d ∈ D, ∑ e ∈ D, ∑ k ∈ D,
            (if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0)
          = ∑ d ∈ D, ∑ k ∈ D, ∑ e ∈ D,
              (if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0) :=
            Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ k ∈ D, ∑ d ∈ D, ∑ e ∈ D,
              (if k ⊆ d ∧ k ⊆ e then (w k)⁻¹ * (b d * (∏ p ∈ d, h p)) * (b e * (∏ p ∈ e, h p)) else 0) :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Y]
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hkd : k ⊆ d
    · rw [if_pos hkd, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hke : k ⊆ e
      · rw [if_pos ⟨hkd, hke⟩, if_pos hke]; ring
      · simp [hke]
    · simp only [hkd, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hY_mobius : ∀ b : Finset ℕ → ℝ, ∑ k ∈ D, (-1 : ℝ) ^ k.card * Y b k = b ∅ := by
    intro b
    have h1 : ∑ k ∈ D, (-1 : ℝ) ^ k.card * Y b k =
        ∑ k ∈ D, ∑ d ∈ D, if k ⊆ d then (-1 : ℝ) ^ k.card * (b d * (∏ p ∈ d, h p)) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Y]
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ d ∈ D, (∑ k ∈ D, if k ⊆ d then (-1 : ℝ) ^ k.card * (b d * (∏ p ∈ d, h p)) else 0) =
        if d = ∅ then b ∅ else 0 := by
      intro d hd
      have hfilt : D.filter (fun k => k ⊆ d) = d.powerset := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨_, hkd⟩; exact hkd
        · intro hkd; exact ⟨hdown d hd k hkd, hkd⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_neg_one_pow_powerset]
      by_cases hd0 : d = ∅
      · subst hd0; simp
      · simp [hd0]
    rw [Finset.sum_congr rfl h2]
    rw [Finset.sum_ite_eq' D ∅ (fun _ => b ∅), if_pos h0D]
  have hF_sq_id : ∀ b : Finset ℕ → ℝ, b ∅ = 1 →
      F b - 1 / G = ∑ k ∈ D, (w k)⁻¹ * (Y b k - (-1 : ℝ) ^ k.card * w k / G) ^ 2 := by
    intro b hb0
    have hexp : ∑ k ∈ D, (w k)⁻¹ * (Y b k - (-1 : ℝ) ^ k.card * w k / G) ^ 2 =
        (∑ k ∈ D, (w k)⁻¹ * (Y b k) ^ 2) - (2 / G) * (∑ k ∈ D, (-1 : ℝ) ^ k.card * Y b k) +
          (1 / G ^ 2) * (∑ k ∈ D, w k) := by
      have hterm : ∀ k ∈ D, (w k)⁻¹ * (Y b k - (-1 : ℝ) ^ k.card * w k / G) ^ 2 =
          (w k)⁻¹ * (Y b k) ^ 2 - (2 / G) * ((-1 : ℝ) ^ k.card * Y b k) + (1 / G ^ 2) * w k := by
        intro k hk
        have hwk_ne : w k ≠ 0 := ne_of_gt (hw_pos_D k hk)
        have hsign : ((-1 : ℝ) ^ k.card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp
        nlinarith [hsign]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, ← hF_diag b, hY_mobius b, hb0]
    change F b - 1 / G = F b - 2 / G * 1 + 1 / G ^ 2 * G
    field_simp
    ring
  have hmin : ∀ b : Finset ℕ → ℝ, b ∅ = 1 → 1 / G ≤ F b := by
    intro b hb0
    have hnn : 0 ≤ ∑ k ∈ D, (w k)⁻¹ * (Y b k - (-1 : ℝ) ^ k.card * w k / G) ^ 2 :=
      Finset.sum_nonneg fun k hk => mul_nonneg (inv_nonneg.mpr (le_of_lt (hw_pos_D k hk))) (sq_nonneg _)
    linarith [hF_sq_id b hb0]
  have ha0 : a ∅ = 1 := by
    dsimp only [a]
    have hfilt : D.filter (fun b => Disjoint b ∅ ∧ b ∪ ∅ ∈ D) = D := by
      ext b
      simp only [Finset.mem_filter, Finset.disjoint_empty_right, Finset.union_empty, true_and, and_iff_left_iff_imp]
      exact id
    rw [hfilt]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
    change 1 / G * G = 1
    field_simp
  have hYa : ∀ k ∈ D, Y a k = (-1 : ℝ) ^ k.card * w k / G := by
    intro k hk
    have haH : ∀ d ∈ D, a d * (∏ p ∈ d, h p) =
        (-1 : ℝ) ^ d.card / G * ∑ m ∈ D.filter (fun m => d ⊆ m), w m := by
      intro d hd
      have hprod_gh : (∏ p ∈ d, (1 + g p)) * (∏ p ∈ d, h p) = w d := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP : p ∈ P := Finset.mem_powerset.mp (hDP hd) hp
        have ⟨_, h2⟩ := hh p hpP
        have hne : 1 - h p ≠ 0 := by linarith
        dsimp only [g]
        field_simp
        ring
      have hbij : w d * (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b) =
          ∑ m ∈ D.filter (fun m => d ⊆ m), w m := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun b => b ∪ d) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter] at hb ⊢
          exact ⟨hb.2.2, Finset.subset_union_right⟩
        · intro b1 hb1 b2 hb2 hEq
          dsimp only at hEq
          simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
          have h1 : (b1 ∪ d) \ d = b1 := Finset.union_sdiff_cancel_right hb1.2.1
          have h2 : (b2 ∪ d) \ d = b2 := Finset.union_sdiff_cancel_right hb2.2.1
          rw [← h1, ← h2, hEq]
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter] at hm
          refine ⟨m \ d, ?_, Finset.sdiff_union_of_subset hm.2⟩
          simp only [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hdown m hm.1 (m \ d) Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
          rw [Finset.sdiff_union_of_subset hm.2]
          exact hm.1
        · intro b hb
          simp only [Finset.mem_filter] at hb
          dsimp only [w]
          rw [Finset.prod_union hb.2.1, mul_comm]
      dsimp only [a]
      calc (-1 : ℝ) ^ d.card / G * (∏ p ∈ d, (1 + g p)) *
              (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b) * (∏ p ∈ d, h p)
          = (-1 : ℝ) ^ d.card / G * ((∏ p ∈ d, (1 + g p)) * (∏ p ∈ d, h p)) *
              (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b) := by ring
        _ = (-1 : ℝ) ^ d.card / G * (w d * (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)) := by
            rw [hprod_gh]; ring
        _ = (-1 : ℝ) ^ d.card / G * ∑ m ∈ D.filter (fun m => d ⊆ m), w m := by rw [hbij]
    dsimp only [Y]
    have hstep : ∑ d ∈ D.filter (fun d => k ⊆ d), a d * (∏ p ∈ d, h p) =
        ∑ d ∈ D.filter (fun d => k ⊆ d), ∑ m ∈ D,
          if d ⊆ m then (-1 : ℝ) ^ d.card / G * w m else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [haH d (Finset.mem_filter.mp hd).1, Finset.mul_sum, Finset.sum_filter]
    rw [hstep, Finset.sum_comm]
    have hinner : ∀ m ∈ D, (∑ d ∈ D.filter (fun d => k ⊆ d), if d ⊆ m then (-1 : ℝ) ^ d.card / G * w m else 0) =
        if m = k then (-1 : ℝ) ^ k.card / G * w k else 0 := by
      intro m hm
      rw [← Finset.sum_filter]
      by_cases hkm : k ⊆ m
      · have hbij : ∑ d ∈ (D.filter (fun d => k ⊆ d)).filter (fun d => d ⊆ m), (-1 : ℝ) ^ d.card / G * w m =
            ∑ r ∈ (m \ k).powerset, (-1 : ℝ) ^ (k.card + r.card) / G * w m := by
          refine Finset.sum_nbij (fun d => d \ k) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_powerset] at hd ⊢
            exact Finset.sdiff_subset_sdiff hd.2 (le_refl k)
          · intro d1 hd1 d2 hd2 hEq
            dsimp only at hEq
            simp only [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
            rw [← Finset.sdiff_union_of_subset hd1.1.2, ← Finset.sdiff_union_of_subset hd2.1.2, hEq]
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_powerset] at hr
            have hsub_m : r ∪ k ⊆ m := Finset.union_subset (hr.trans Finset.sdiff_subset) hkm
            refine ⟨r ∪ k, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter]
              exact ⟨⟨hdown m hm (r ∪ k) hsub_m, Finset.subset_union_right⟩, hsub_m⟩
            · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hr Finset.sdiff_disjoint)
          · intro d hd
            simp only [Finset.mem_filter] at hd
            have hcard : d.card = k.card + (d \ k).card := by
              rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hd.1.2]
            rw [hcard]
        rw [hbij]
        have hpull : ∑ r ∈ (m \ k).powerset, (-1 : ℝ) ^ (k.card + r.card) / G * w m =
            ((-1 : ℝ) ^ k.card / G * w m) * ∑ r ∈ (m \ k).powerset, (-1 : ℝ) ^ r.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring
        rw [hpull, sum_neg_one_pow_powerset]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne : m \ k ≠ ∅ := by
            intro hemp
            exact hmk (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hkm)
          rw [if_neg hne, if_neg hmk, mul_zero]
      · have hemp : (D.filter (fun d => k ⊆ d)).filter (fun d => d ⊆ m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          simp only [Finset.mem_filter] at hd
          exact hkm (hd.1.2.trans hd.2)
        have hne : m ≠ k := fun h => hkm (h ▸ le_refl k)
        rw [hemp, Finset.sum_empty, if_neg hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D k (fun _ => (-1 : ℝ) ^ k.card / G * w k), if_pos hk]
    ring
  have hFa : F a = 1 / G := by
    have h0 : ∑ k ∈ D, (w k)⁻¹ * (Y a k - (-1 : ℝ) ^ k.card * w k / G) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hYa k hk]
      ring
    linarith [hF_sq_id a ha0, h0]
  have ha_abs : ∀ d ∈ D, |a d| ≤ 1 := by
    intro d hd
    have hprod_nn : 0 ≤ ∏ p ∈ d, (1 + g p) :=
      Finset.prod_nonneg fun p hp => by linarith [hg_pos p (Finset.mem_powerset.mp (hDP hd) hp)]
    have hsum_nn : 0 ≤ ∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b :=
      Finset.sum_nonneg fun b hb => le_of_lt (hw_pos_D b (Finset.mem_filter.mp hb).1)
    have habs_eq : |a d| = (1 / G) * ((∏ p ∈ d, (1 + g p)) *
        (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)) := by
      dsimp only [a]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos hG_pos, abs_of_nonneg hprod_nn, abs_of_nonneg hsum_nn]
      ring
    rw [habs_eq]
    have hle_G : (∏ p ∈ d, (1 + g p)) * (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b) ≤ G := by
      rw [prod_one_add_eq_sum_powerset, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      let B := D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D)
      have hprod_eq : ∑ r ∈ d.powerset, ∑ b ∈ B, (∏ p ∈ r, g p) * w b =
          ∑ x ∈ (d.powerset ×ˢ B).image (fun rb => rb.1 ∪ rb.2), w x := by
        rw [Finset.sum_image]
        · rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun b hb => ?_
          have hdisj : Disjoint r b :=
            Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hr) (Finset.mem_filter.mp hb).2.1.symm
          dsimp only [w]
          rw [Finset.prod_union hdisj]
        · intro x hx y hy hEq
          dsimp only at hEq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, B, Finset.mem_filter] at hx hy
          have h1 : (x.1 ∪ x.2) ∩ d = x.1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx.1,
                Finset.disjoint_iff_inter_eq_empty.mp hx.2.2.1, Finset.union_empty]
          have h2 : (y.1 ∪ y.2) ∩ d = y.1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hy.1,
                Finset.disjoint_iff_inter_eq_empty.mp hy.2.2.1, Finset.union_empty]
          have h3 : (x.1 ∪ x.2) \ d = x.2 := by
            rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hx.1,
                Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hx.2.2.1]
          have h4 : (y.1 ∪ y.2) \ d = y.2 := by
            rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hy.1,
                Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hy.2.2.1]
          ext1
          · rw [← h1, ← h2, hEq]
          · rw [← h3, ← h4, hEq]
      rw [hprod_eq]
      have hsub : (d.powerset ×ˢ B).image (fun rb => rb.1 ∪ rb.2) ⊆ D := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powerset, B, Finset.mem_filter] at hx
        rcases hx with ⟨⟨r, b⟩, ⟨hrd, _, _, hbd⟩, rfl⟩
        exact hdown (b ∪ d) hbd (r ∪ b) (Finset.union_subset (hrd.trans Finset.subset_union_right) Finset.subset_union_left)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => le_of_lt (hw_pos_D x hx))
    have hmul : 1 / G * ((∏ p ∈ d, (1 + g p)) * (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)) ≤ 1 / G * G :=
      mul_le_mul_of_nonneg_left hle_G (by positivity)
    have hG1 : 1 / G * G = 1 := by field_simp
    linarith
  refine ⟨hmin, ha0, hFa, ha_abs, ?_⟩
  intro S hSP
  constructor
  · have h1 : |c S| ≤ ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = S), (1 : ℝ) := by
      dsimp only [c]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [abs_mul]
      have h1d := ha_abs d hd
      have h1e := ha_abs e (Finset.mem_filter.mp he).1
      nlinarith [abs_nonneg (a d), abs_nonneg (a e)]
    have h2 : ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = S), (1 : ℝ) ≤
        ∑ d ∈ S.powerset, ((S.powerset.filter (fun e => d ∪ e = S)).card : ℝ) := by
      have hrewrite : ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = S), (1 : ℝ) =
          ∑ d ∈ D.filter (fun d => d ⊆ S), ((D.filter (fun e => d ∪ e = S)).card : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hdS : d ⊆ S
        · rw [if_pos hdS]; simp
        · rw [if_neg hdS]
          refine Finset.sum_eq_zero fun e he => ?_
          exfalso
          have hEq := (Finset.mem_filter.mp he).2
          exact hdS (hEq ▸ Finset.subset_union_left)
      rw [hrewrite]
      have hsub1 : D.filter (fun d => d ⊆ S) ⊆ S.powerset := fun d hd =>
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hd).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
      refine Finset.sum_le_sum fun d _ => ?_
      have hsub2 : D.filter (fun e => d ∪ e = S) ⊆ S.powerset.filter (fun e => d ∪ e = S) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_powerset] at he ⊢
        exact ⟨he.2 ▸ Finset.subset_union_right, he.2⟩
      exact_mod_cast Finset.card_le_card hsub2
    have h3 : ∑ d ∈ S.powerset, ((S.powerset.filter (fun e => d ∪ e = S)).card : ℝ) ≤ (3 : ℝ) ^ S.card := by
      have hper : ∀ d ∈ S.powerset, ((S.powerset.filter (fun e => d ∪ e = S)).card : ℝ) ≤ (2 : ℝ) ^ d.card := by
        intro d _
        have hsub : S.powerset.filter (fun e => d ∪ e = S) ⊆ d.powerset.image (fun r => (S \ d) ∪ r) := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at he ⊢
          refine ⟨e ∩ d, Finset.inter_subset_right, ?_⟩
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · rintro (⟨hxS, hxd⟩ | ⟨hxe, _⟩)
            · have : x ∈ d ∪ e := he.2.symm ▸ hxS
              exact (Finset.mem_union.mp this).resolve_left hxd
            · exact hxe
          · intro hxe
            by_cases hxd : x ∈ d
            · exact Or.inr ⟨hxe, hxd⟩
            · exact Or.inl ⟨he.1 hxe, hxd⟩
        have hcard : (S.powerset.filter (fun e => d ∪ e = S)).card ≤ 2 ^ d.card :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_powerset]))
        exact_mod_cast hcard
      calc ∑ d ∈ S.powerset, ((S.powerset.filter (fun e => d ∪ e = S)).card : ℝ)
          ≤ ∑ d ∈ S.powerset, (2 : ℝ) ^ d.card := Finset.sum_le_sum hper
        _ = ∏ _p ∈ S, (1 + (2 : ℝ)) := by
            rw [prod_one_add_eq_sum_powerset]
            refine Finset.sum_congr rfl fun d _ => by simp
        _ = (3 : ℝ) ^ S.card := by
            have : (1 + (2 : ℝ)) = 3 := by norm_num
            simp [this]
    linarith
  · dsimp only [c]
    have hstep : ∑ f ∈ S.powerset, ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e =
        ∑ d ∈ D, ∑ e ∈ D, ∑ f ∈ S.powerset, if d ∪ e = f then a d * a e else 0 := by
      have h1 : ∀ f, ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e =
          ∑ d ∈ D, ∑ e ∈ D, if d ∪ e = f then a d * a e else 0 := fun f =>
        Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    rw [hstep]
    have hinner : ∀ d ∈ D, ∀ e ∈ D,
        (∑ f ∈ S.powerset, if d ∪ e = f then a d * a e else 0) =
          if d ⊆ S ∧ e ⊆ S then a d * a e else 0 := by
      intro d _ e _
      rw [Finset.sum_ite_eq S.powerset (d ∪ e) (fun _ => a d * a e)]
      simp only [Finset.mem_powerset, Finset.union_subset_iff]
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hinner d hd e he]
    rw [sq, Finset.sum_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdS : d ⊆ S
    · rw [if_pos hdS, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by by_cases heS : e ⊆ S <;> simp [hdS, heS]
    · simp only [hdS, false_and, ↓reduceIte, Finset.sum_const_zero]

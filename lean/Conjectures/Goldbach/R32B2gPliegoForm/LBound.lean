import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.CaseB
import Conjectures.Goldbach.R32B2gPliegoForm.TriBound

/-!
The restricted conditional expectation `lpexp` of the labelled family, for a nonempty `W`,
bounded by an explicit expression (to be compared with powers of `n` later).

Split according to how the label `t` meets `W`:
* `t ∩ W ≠ ∅`: configuration sums are bounded (`cfg_G_le`) and `t` is pinned (`tri_touch_le`);
* `t ∩ W = ∅`, `t ⊄ E`: the configuration contains `W` (`B1_le`) and `t` meets `E` (`tri_touch_le`);
* `t ∩ W = ∅`, `t ⊆ E`: `B2_q` and `B2_sum`.
-/

namespace PliegoLBound

open Finset Real PliegoProb PliegoDeletion PliegoFn PliegoTriples PliegoCfg PliegoAnalytic
  PliegoReq PliegoTriSum PliegoCaseB

variable {c α : ℝ}

/-- The bound of `tri_touch_le` as a function of the size of `W`. -/
noncomputable def TT (c α : ℝ) (u v n : ℕ) (k : ℝ) : ℝ :=
  k * ((n + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2) +
    2 * (k * ((c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))))) +
    3 * k ^ 2 * (c * (u : ℝ) ^ (-α))

lemma TT_mono (hc0 : 0 ≤ c) (hα1 : α < 1) (u v n : ℕ) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    TT c α u v n k ≤ TT c α u v n k' := by
  unfold TT
  have h1α : 0 < 1 - α := by linarith
  have hB : 0 ≤ c * ((n / 4 : ℕ) : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hV : 0 ≤ c * ((v : ℝ) ^ (1 - α) / (1 - α)) :=
    mul_nonneg hc0 (div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) h1α.le)
  have hU : 0 ≤ c * (u : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hn : (0 : ℝ) ≤ (n + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 := by positivity
  have h2 : k ^ 2 ≤ k' ^ 2 := pow_le_pow_left₀ hk hkk 2
  have e1 := mul_le_mul_of_nonneg_right hkk hn
  have e2 := mul_le_mul_of_nonneg_right hkk (mul_nonneg hB hV)
  have e3 := mul_le_mul_of_nonneg_right h2 hU
  nlinarith

lemma cfgs_disj {g y y' : ℕ} (hne : y ≠ y') : Disjoint (cfgs g y) (cfgs g y') := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  unfold cfgs at hP hP'
  rw [Finset.mem_filter] at hP hP'
  have h1 := hP'.2.2 y hP.2.1
  have h2 := hP.2.2 y' hP'.2.1
  exact hne (le_antisymm h1 h2)

lemma cfgs_sub {g y n : ℕ} (hyn : y ≤ n) :
    cfgs g y ⊆ (Ioc 0 (2 * n)).biUnion (fun m => (prs m).powersetCard (g + 1)) := by
  intro P hP
  unfold cfgs at hP
  rw [Finset.mem_filter, Finset.mem_biUnion] at hP
  obtain ⟨⟨m, hm, hPm⟩, _, _⟩ := hP
  rw [Finset.mem_biUnion]
  refine ⟨m, ?_, hPm⟩
  rw [Finset.mem_range] at hm
  rw [Finset.mem_Ioc]
  refine ⟨?_, by omega⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · exfalso
    rw [h] at hPm
    have h0 : prs 0 = ∅ := by
      ext q; rw [mem_prs]; simp only [Finset.notMem_empty, iff_false]; omega
    rw [h0, Finset.mem_powersetCard, Finset.subset_empty] at hPm
    rw [hPm.1, Finset.card_empty] at hPm
    omega
  · exact h

lemma sum_cfgs_le {g n : ℕ} (Y : Finset ℕ) (hY : ∀ y ∈ Y, y ≤ n) (f : Finset (ℕ × ℕ) → ℝ)
    (hf : ∀ P, 0 ≤ f P) :
    ∑ y ∈ Y, ∑ P ∈ cfgs g y, f P ≤
      ∑ m ∈ Ioc 0 (2 * n), ∑ P ∈ (prs m).powersetCard (g + 1), f P := by
  classical
  rw [← Finset.sum_biUnion (fun y _ y' _ hne => cfgs_disj hne)]
  calc _ ≤ ∑ P ∈ (Ioc 0 (2 * n)).biUnion (fun m => (prs m).powersetCard (g + 1)), f P := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          rw [Finset.mem_biUnion] at hP
          obtain ⟨y, hy, hPy⟩ := hP
          exact cfgs_sub (hY y hy) hPy
        · intro P _ _; exact hf P
    _ ≤ _ := sum_biUnion_le_of_nonneg _ _ _ hf

/-- `(t ∪ E) \ W` splits when `t` meets `W`. -/
lemma prod_split_A (p : ℕ → ℝ) (t E W : Finset ℕ) :
    ∏ x ∈ (t ∪ E) \ W, p x = (∏ x ∈ t \ W, p x) * ∏ x ∈ E \ (W ∪ t), p x := by
  classical
  have e : (t ∪ E) \ W = (t \ W) ∪ (E \ (W ∪ t)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [e, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_sdiff] at hx
  rw [Finset.mem_sdiff, Finset.mem_union] at hx'
  exact hx'.2 (Or.inr hx.1)

/-- `(t ∪ E) \ W` splits when `t` avoids `W`. -/
lemma prod_split_B (p : ℕ → ℝ) (t E W : Finset ℕ) (hdisj : Disjoint t W) :
    ∏ x ∈ (t ∪ E) \ W, p x = (∏ x ∈ E \ W, p x) * ∏ x ∈ t \ E, p x := by
  classical
  have e : (t ∪ E) \ W = (E \ W) ∪ (t \ E) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · by_cases hxE : x ∈ E
        · exact Or.inl ⟨hxE, hxW⟩
        · exact Or.inr ⟨hx, hxE⟩
      · exact Or.inl ⟨hx, hxW⟩
    · rintro (⟨hxE, hxW⟩ | ⟨hxt, _⟩)
      · exact ⟨Or.inr hxE, hxW⟩
      · exact ⟨Or.inl hxt, Finset.disjoint_left.mp hdisj hxt⟩
  rw [e, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_sdiff] at hx hx'
  exact hx'.2 hx.1

/-- The right-hand side of `B2_sum`. -/
noncomputable def B2R (c α : ℝ) (u v n : ℕ) (W : Finset ℕ) : ℝ :=
  (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 *
    ((4 + 3 * W.card) * (SP c α n + W.card + 3) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))) +
      (n + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) *
        (c * ((v : ℝ) ^ (1 - α) / (1 - α))) + 3 * (c * (u : ℝ) ^ (-α) * W.card)))

/-- **Explicit bound for the restricted conditional expectation.** -/
theorem lpexp_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (hα1 : α < 1) (g : ℕ) (hg : 1 ≤ g)
    (hαg : (g : ℝ) * (2 * α - 1) = 1 - α) {u v n : ℕ} (hu : 1 ≤ u) (hv : v < n / 8)
    (W : Finset ℕ) (hWsub : W ⊆ Icc 1 n) (hW : W.Nonempty) (s : ℕ) (hWs : W.card ≤ s)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    lpexp (pw c α) (fam g u v n) W ≤
      3 * KG α g (s + 3) * TT c α u v n s +
        TT c α u v n (2 * g + 2) *
          (KD α ^ (g + 1) * (2 + zeta2 α + 2 * W.card + ((2 * n : ℕ) : ℝ) ^ κ / κ)) +
        KD α ^ (g + 1) * B2R c α u v n W := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  have hv4 : v < n / 4 := by omega
  have hpn : ∀ A : Finset ℕ, 0 ≤ ∏ x ∈ A, p x := fun A => Finset.prod_nonneg (fun x _ => (hp x).1)
  have h0W : 0 ∉ W := fun h => by have := Finset.mem_Icc.mp (hWsub h); omega
  have hWn : ∀ w ∈ W, w ≤ n := fun w hw => (Finset.mem_Icc.mp (hWsub hw)).2
  have htri : ∀ t ∈ tri u v n, t ⊆ Icc 1 n := tri_sub hu hv4
  have hTT0 : ∀ k : ℝ, 0 ≤ k → 0 ≤ TT c α u v n k := by
    intro k hk
    have := TT_mono hc0 hα1 u v n (le_refl 0) hk
    have e : TT c α u v n 0 = 0 := by unfold TT; ring
    linarith
  have hKG0 : 0 ≤ KG α g (s + 3) := by
    have h := cfg_G_le hc0 hc1 hα0 hα1 g hg hαg (y := 1) le_rfl {1} (by simp) (by simp) (s + 3)
      (by simp)
    exact le_trans (Finset.sum_nonneg (fun P _ => hpn _)) h
  have hK0 : 0 ≤ KD α ^ (g + 1) := pow_nonneg (by have := KD_ge_one hα hα1; linarith) _
  -- step 0: expand the family
  let F : Finset ℕ → Finset (ℕ × ℕ) → ℝ := fun t P =>
    if W ⊆ t ∪ elems P ∧ ¬ t ⊆ W then ∏ x ∈ (t ∪ elems P) \ W, p x else 0
  have hstep0 : lpexp p (fam g u v n) W ≤
      ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, F t P := by
    unfold lpexp
    rw [Finset.sum_filter]
    unfold fam
    have hf : ∀ q : Finset ℕ × Finset ℕ,
        0 ≤ (if W ⊆ q.1 ∧ ¬ q.2 ⊆ W then ∏ x ∈ q.1 \ W, p x else 0) := by
      intro q; split_ifs
      · exact hpn _
      · exact le_refl 0
    refine (sum_biUnion_le_of_nonneg _ _ _ hf).trans (Finset.sum_le_sum fun t _ =>
      (sum_biUnion_le_of_nonneg _ _ _ hf).trans (Finset.sum_le_sum fun y _ =>
        Finset.sum_image_le_of_nonneg (fun q _ => hf q)))
  -- the three pieces
  let FA : Finset ℕ → Finset (ℕ × ℕ) → ℝ := fun t P =>
    if (t ∩ W).Nonempty ∧ ¬ t ⊆ W then (∏ x ∈ t \ W, p x) * ∏ x ∈ elems P \ (W ∪ t), p x else 0
  let FB1 : Finset ℕ → Finset (ℕ × ℕ) → ℝ := fun t P =>
    if W ⊆ elems P ∧ (t ∩ elems P).Nonempty ∧ ¬ t ⊆ elems P then
      (∏ x ∈ elems P \ W, p x) * ∏ x ∈ t \ elems P, p x else 0
  let FB2 : Finset ℕ → Finset (ℕ × ℕ) → ℝ := fun t P =>
    if Disjoint t W ∧ W ∪ t ⊆ elems P then ∏ x ∈ elems P \ W, p x else 0
  have hFA0 : ∀ t P, 0 ≤ FA t P := fun t P => by
    simp only [FA]; split_ifs
    · exact mul_nonneg (hpn _) (hpn _)
    · exact le_refl 0
  have hFB10 : ∀ t P, 0 ≤ FB1 t P := fun t P => by
    simp only [FB1]; split_ifs
    · exact mul_nonneg (hpn _) (hpn _)
    · exact le_refl 0
  have hFB20 : ∀ t P, 0 ≤ FB2 t P := fun t P => by
    simp only [FB2]; split_ifs
    · exact hpn _
    · exact le_refl 0
  have hsplit : ∀ t y P, y ∈ t → P ∈ cfgs g y → F t P ≤ FA t P + FB1 t P + FB2 t P := by
    intro t y P hyt hP
    have hyE : y ∈ elems P := by
      unfold cfgs at hP; exact (Finset.mem_filter.mp hP).2.1
    have a0 := hFA0 t P; have b0 := hFB10 t P; have b20 := hFB20 t P
    simp only [F]
    split_ifs with hφ
    · by_cases hA : (t ∩ W).Nonempty
      · have e : FA t P = (∏ x ∈ t \ W, p x) * ∏ x ∈ elems P \ (W ∪ t), p x := by
          simp only [FA]; rw [if_pos ⟨hA, hφ.2⟩]
        rw [prod_split_A]; linarith
      · have hd : Disjoint t W := by
          rw [Finset.disjoint_iff_inter_eq_empty]; exact Finset.not_nonempty_iff_eq_empty.mp hA
        have hWE : W ⊆ elems P := by
          intro w hw
          rcases Finset.mem_union.mp (hφ.1 hw) with h | h
          · exact absurd hw (Finset.disjoint_left.mp hd h)
          · exact h
        by_cases htE : t ⊆ elems P
        · have e : FB2 t P = ∏ x ∈ elems P \ W, p x := by
            simp only [FB2]; rw [if_pos ⟨hd, Finset.union_subset hWE htE⟩]
          rw [Finset.union_eq_right.mpr htE]; linarith
        · have e : FB1 t P = (∏ x ∈ elems P \ W, p x) * ∏ x ∈ t \ elems P, p x := by
            simp only [FB1]
            rw [if_pos ⟨hWE, ⟨y, Finset.mem_inter.mpr ⟨hyt, hyE⟩⟩, htE⟩]
          rw [prod_split_B p t (elems P) W hd]; linarith
    · linarith
  have hstep1 : ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, F t P ≤
      (∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FA t P) +
      (∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB1 t P) +
      (∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB2 t P) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y hy =>
      Finset.sum_le_sum fun P hP => hsplit t y P hy hP
  -- piece A
  have hA : ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FA t P ≤
      3 * KG α g (s + 3) * TT c α u v n s := by
    have hpt : ∀ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FA t P ≤
        3 * KG α g (s + 3) * (if (t ∩ W).Nonempty ∧ ¬ t ⊆ W then ∏ x ∈ t \ W, p x else 0) := by
      intro t ht
      by_cases hc : (t ∩ W).Nonempty ∧ ¬ t ⊆ W
      · rw [if_pos hc]
        have e : ∀ y ∈ t, ∑ P ∈ cfgs g y, FA t P =
            (∏ x ∈ t \ W, p x) * ∑ P ∈ cfgs g y, ∏ x ∈ elems P \ (W ∪ t), p x := by
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro P _
          simp only [FA]; rw [if_pos hc]
        rw [Finset.sum_congr rfl e]
        have hb : ∀ y ∈ t, (∏ x ∈ t \ W, p x) * ∑ P ∈ cfgs g y, ∏ x ∈ elems P \ (W ∪ t), p x ≤
            (∏ x ∈ t \ W, p x) * KG α g (s + 3) := by
          intro y hy
          apply mul_le_mul_of_nonneg_left _ (hpn _)
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (htri t ht hy)).1
          apply cfg_G_le hc0 hc1 hα0 hα1 g hg hαg hy1 (W ∪ t)
          · intro h
            rcases Finset.mem_union.mp h with h | h
            · exact h0W h
            · have := Finset.mem_Icc.mp (htri t ht h); omega
          · exact Finset.mem_union_right _ hy
          · calc (W ∪ t).card ≤ W.card + t.card := Finset.card_union_le _ _
              _ ≤ s + 3 := by rw [tri_card hv4 t ht]; omega
        refine (Finset.sum_le_sum hb).trans ?_
        rw [Finset.sum_const, tri_card hv4 t ht, nsmul_eq_mul]
        push_cast
        nlinarith [hpn (t \ W)]
      · rw [if_neg hc, mul_zero]
        apply le_of_eq
        apply Finset.sum_eq_zero; intro y _
        apply Finset.sum_eq_zero; intro P _
        simp only [FA]; rw [if_neg hc]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have h1 := tri_touch_le hc0 hc1 hα hα1 hu hv4 W
    have h2 : TT c α u v n W.card ≤ TT c α u v n s :=
      TT_mono hc0 hα1 u v n (Nat.cast_nonneg _) (by exact_mod_cast hWs)
    have h3 : ∑ t ∈ (tri u v n).filter (fun t => (t ∩ W).Nonempty ∧ ¬ t ⊆ W), ∏ x ∈ t \ W, p x ≤
        TT c α u v n W.card := h1.trans (le_of_eq (by unfold TT; push_cast; ring))
    have h0 : (0 : ℝ) ≤ 3 * KG α g (s + 3) := by linarith
    exact mul_le_mul_of_nonneg_left (h3.trans h2) h0
  -- piece B1
  have hB1 : ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB1 t P ≤
      TT c α u v n (2 * g + 2) *
        (KD α ^ (g + 1) * (2 + zeta2 α + 2 * W.card + ((2 * n : ℕ) : ℝ) ^ κ / κ)) := by
    have e1 : ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB1 t P ≤
        ∑ t ∈ tri u v n, ∑ y ∈ Icc 1 n, ∑ P ∈ cfgs g y, FB1 t P := by
      apply Finset.sum_le_sum; intro t ht
      apply Finset.sum_le_sum_of_subset_of_nonneg (htri t ht)
      intro y _ _; exact Finset.sum_nonneg (fun P _ => hFB10 t P)
    have e2 : ∑ t ∈ tri u v n, ∑ y ∈ Icc 1 n, ∑ P ∈ cfgs g y, FB1 t P =
        ∑ y ∈ Icc 1 n, ∑ P ∈ cfgs g y, ∑ t ∈ tri u v n, FB1 t P := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
    rw [e2] at e1
    refine e1.trans ?_
    let f : Finset (ℕ × ℕ) → ℝ := fun P =>
      (if W ⊆ elems P then ∏ x ∈ elems P \ W, p x else 0) * TT c α u v n (2 * g + 2)
    have hTTg := hTT0 (2 * g + 2) (by positivity)
    have hf0 : ∀ P, 0 ≤ f P := fun P => by
      simp only [f]; apply mul_nonneg _ hTTg; split_ifs
      · exact hpn _
      · exact le_refl 0
    have hpt : ∀ y ∈ Icc 1 n, ∀ P ∈ cfgs g y, ∑ t ∈ tri u v n, FB1 t P ≤ f P := by
      intro y _ P hP
      simp only [f]
      by_cases hWE : W ⊆ elems P
      · rw [if_pos hWE]
        have e : ∑ t ∈ tri u v n, FB1 t P = (∏ x ∈ elems P \ W, p x) *
            ∑ t ∈ (tri u v n).filter (fun t => (t ∩ elems P).Nonempty ∧ ¬ t ⊆ elems P),
              ∏ x ∈ t \ elems P, p x := by
          rw [Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _
          simp only [FB1]
          by_cases hc : (t ∩ elems P).Nonempty ∧ ¬ t ⊆ elems P
          · rw [if_pos ⟨hWE, hc⟩, if_pos hc]
          · rw [if_neg (fun h => hc ⟨h.2.1, h.2.2⟩), if_neg hc, mul_zero]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (hpn _)
        have h1 := tri_touch_le hc0 hc1 hα hα1 hu hv4 (elems P)
        have h3 : ∑ t ∈ (tri u v n).filter (fun t => (t ∩ elems P).Nonempty ∧ ¬ t ⊆ elems P),
            ∏ x ∈ t \ elems P, p x ≤ TT c α u v n (elems P).card :=
          h1.trans (le_of_eq (by unfold TT; push_cast; ring))
        refine h3.trans (TT_mono hc0 hα1 u v n (Nat.cast_nonneg _) ?_)
        have := card_cfgs_elems_le hP
        exact_mod_cast this
      · rw [if_neg hWE, zero_mul]
        apply le_of_eq
        apply Finset.sum_eq_zero; intro t _
        simp only [FB1]; rw [if_neg (fun h => hWE h.1)]
    refine (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun P hP => hpt y hy P hP).trans ?_
    refine (sum_cfgs_le (Icc 1 n) (fun y hy => (Finset.mem_Icc.mp hy).2) f hf0).trans ?_
    simp only [f]
    simp only [← Finset.sum_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hTTg
    have hB := B1_le hc0 hc1 hα0 hα1 g hαg W hW h0W κ hκ0 hκ1 (2 * n)
    refine le_trans (le_of_eq ?_) hB
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_filter]
  -- piece B2
  have hB2 : ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB2 t P ≤
      KD α ^ (g + 1) * B2R c α u v n W := by
    have hpt : ∀ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, FB2 t P ≤
        ∑ m ∈ Ioc 0 (2 * n), ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
          (fun P => W ∪ t ⊆ elems P), (if Disjoint t W then ∏ x ∈ elems P \ W, p x else 0) := by
      intro t ht
      refine (sum_cfgs_le t (fun y hy => (Finset.mem_Icc.mp (htri t ht hy)).2) (FB2 t)
        (hFB20 t)).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro P _
      simp only [FB2]
      by_cases h1 : Disjoint t W <;> by_cases h2 : W ∪ t ⊆ elems P <;> simp [h1, h2]
    refine (Finset.sum_le_sum hpt).trans ?_
    unfold tri
    rw [Finset.sum_image (fun q hq q' hq' h => tset_inj hv4 hq hq' h)]
    have hq : ∀ q ∈ par u v n, ∑ m ∈ Ioc 0 (2 * n), ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
        (fun P => W ∪ tset n q ⊆ elems P),
          (if Disjoint (tset n q) W then ∏ x ∈ elems P \ W, p x else 0) ≤
        KD α ^ (g + 1) * ((∏ x ∈ tset n q, p x) *
          Sq c α (c * ((n / 8 : ℕ) : ℝ) ^ (-α)) W n q.1 q.2) := by
      intro q hqp
      by_cases hd : Disjoint (tset n q) W
      · simp only [if_pos hd]
        have := B2_q hc0 hc1 hα0 hα1 g hu hv W hqp hd
        rw [← mul_assoc]; exact this
      · simp only [if_neg hd, Finset.sum_const_zero]
        have := Sq_nonneg hc0 hc1 hα (c * ((n / 8 : ℕ) : ℝ) ^ (-α))
          (mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)) W n q.1 q.2
        exact mul_nonneg hK0 (mul_nonneg (hpn _) this)
    refine (Finset.sum_le_sum hq).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact B2_sum hc0 hc1 hα hα1 hu hv W h0W hWn
  linarith

end PliegoLBound

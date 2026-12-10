import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.CfgBound

/-!
The mean of the configuration family is small in `c`:
`Σ_{T ∈ fam.image fst} ∏_T pw c α ≤ c · 3 KG(α, g, 3) · μ_R`.

Scaling: `pw c α = c · pw 1 α`; every member has at least four elements (a configuration
contains at least `g ≥ 2` off-diagonal disjoint pairs), and every triple has exactly three.
-/

namespace PliegoMuF

open Finset PliegoProb PliegoDeletion PliegoFn PliegoTriples PliegoCfg

lemma pw_scale (c α : ℝ) (x : ℕ) : pw c α x = c * pw 1 α x := by
  unfold pw
  split_ifs <;> ring

lemma prod_pw_scale (c α : ℝ) (T : Finset ℕ) :
    ∏ x ∈ T, pw c α x = c ^ T.card * ∏ x ∈ T, pw 1 α x := by
  rw [Finset.prod_congr rfl (fun x _ => pw_scale c α x), Finset.prod_mul_distrib,
    Finset.prod_const]

/-- A configuration has at least four elements when `g ≥ 2`. -/
lemma four_le_card_elems {g y : ℕ} (hg : 2 ≤ g) {P : Finset (ℕ × ℕ)} (hP : P ∈ cfgs g y) :
    4 ≤ (elems P).card := by
  classical
  unfold cfgs at hP
  rw [Finset.mem_filter, Finset.mem_biUnion] at hP
  obtain ⟨⟨m, _, hPm⟩, _, _⟩ := hP
  rw [Finset.mem_powersetCard] at hPm
  obtain ⟨hPsub, hPcard⟩ := hPm
  -- at most one diagonal pair
  have hdiag : (P.filter (fun q => q.1 = q.2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have ha' := mem_prs.mp (hPsub ha.1)
    have hb' := mem_prs.mp (hPsub hb.1)
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at ha hb ha' hb'
    rw [Prod.mk.injEq]
    omega
  set P' := P.filter (fun q => ¬ q.1 = q.2) with hP'
  have hcardP' : g ≤ P'.card := by
    have := Finset.card_filter_add_card_filter_not (s := P) (fun q : ℕ × ℕ => q.1 = q.2)
    have e : P'.card = (P.filter (fun q : ℕ × ℕ => ¬ q.1 = q.2)).card := rfl
    omega
  have hsub : P'.biUnion pset ⊆ elems P := by
    rw [elems_eq]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
  have hcard : (P'.biUnion pset).card = 2 * P'.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => 2)]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro q hq
        rw [hP', Finset.mem_filter] at hq
        unfold pset
        rw [Finset.card_pair hq.2]
    · intro q hq q' hq' hne
      exact prs_disj (hPsub (Finset.filter_subset _ _ hq))
        (hPsub (Finset.filter_subset _ _ hq')) hne
  have := Finset.card_le_card hsub
  omega

theorem muF_le {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (hα1 : α < 1)
    (g : ℕ) (hg : 2 ≤ g) (hαg : (g : ℝ) * (2 * α - 1) = 1 - α) {u v n : ℕ} (hu : 1 ≤ u)
    (hv : v < n / 4) :
    ∑ T ∈ (PliegoFn.fam g u v n).image Prod.fst, ∏ x ∈ T, PliegoTriples.pw c α x ≤
      c * (3 * PliegoCfg.KG α g 3) * PliegoProb.mu (PliegoTriples.pw c α)
        (PliegoTriples.tri u v n) := by
  classical
  have hα : 0 ≤ α := by linarith
  have hp1 : ∀ x, 0 ≤ pw 1 α x ∧ pw 1 α x ≤ 1 := pw_bounds zero_le_one le_rfl hα
  have hpc : ∀ x, 0 ≤ pw c α x ∧ pw c α x ≤ 1 := pw_bounds hc0 hc1 hα
  have hprod_nn : ∀ T : Finset ℕ, 0 ≤ ∏ x ∈ T, pw c α x :=
    fun T => Finset.prod_nonneg (fun x _ => (hpc x).1)
  have hprod1_nn : ∀ T : Finset ℕ, 0 ≤ ∏ x ∈ T, pw 1 α x :=
    fun T => Finset.prod_nonneg (fun x _ => (hp1 x).1)
  set f : Finset ℕ → ℝ := fun T => ∏ x ∈ T, pw c α x with hf
  -- reduce to the parameter sum
  have step1 : ∑ T ∈ (fam g u v n).image Prod.fst, f T ≤ ∑ q ∈ fam g u v n, f q.1 :=
    Finset.sum_image_le_of_nonneg (fun T _ => hprod_nn T)
  have step2 : ∑ q ∈ fam g u v n, f q.1 ≤
      ∑ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, f (t ∪ elems P) := by
    unfold fam
    refine (sum_biUnion_le_of_nonneg _ _ (fun q : Finset ℕ × Finset ℕ => f q.1) (fun q => hprod_nn q.1)).trans ?_
    apply Finset.sum_le_sum
    intro t _
    refine (sum_biUnion_le_of_nonneg _ _ (fun q : Finset ℕ × Finset ℕ => f q.1) (fun q => hprod_nn q.1)).trans ?_
    apply Finset.sum_le_sum
    intro y _
    exact Finset.sum_image_le_of_nonneg (fun q _ => hprod_nn q.1)
  -- pointwise bound
  have hpt : ∀ t ∈ tri u v n, ∀ y ∈ t, ∀ P ∈ cfgs g y,
      f (t ∪ elems P) ≤ c ^ 4 * ((∏ x ∈ t, pw 1 α x) * ∏ x ∈ elems P \ t, pw 1 α x) := by
    intro t _ y _ P hP
    simp only [hf]
    rw [prod_pw_scale]
    have h4 : 4 ≤ (t ∪ elems P).card :=
      (four_le_card_elems hg hP).trans (Finset.card_le_card Finset.subset_union_right)
    have hunion : t ∪ elems P = t ∪ (elems P \ t) := (Finset.union_sdiff_self_eq_union).symm
    rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
    apply mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 (hunion ▸ h4))
    exact mul_nonneg (hprod1_nn _) (hprod1_nn _)
  have hinner : ∀ t ∈ tri u v n, ∑ y ∈ t, ∑ P ∈ cfgs g y, f (t ∪ elems P) ≤
      c ^ 4 * (∏ x ∈ t, pw 1 α x) * (3 * KG α g 3) := by
    intro t ht
    have htsub := tri_sub hu hv t ht
    have htcard := tri_card hv t ht
    have h0t : (0 : ℕ) ∉ t := by
      intro h; have := Finset.mem_Icc.mp (htsub h); omega
    have hy : ∀ y ∈ t, ∑ P ∈ cfgs g y, f (t ∪ elems P) ≤
        c ^ 4 * (∏ x ∈ t, pw 1 α x) * KG α g 3 := by
      intro y hyt
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (htsub hyt)).1
      calc _ ≤ ∑ P ∈ cfgs g y, c ^ 4 * ((∏ x ∈ t, pw 1 α x) * ∏ x ∈ elems P \ t, pw 1 α x) :=
            Finset.sum_le_sum (fun P hP => hpt t ht y hyt P hP)
        _ = c ^ 4 * (∏ x ∈ t, pw 1 α x) * ∑ P ∈ cfgs g y, ∏ x ∈ elems P \ t, pw 1 α x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro P _; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (pow_nonneg hc0 4) (hprod1_nn _))
            exact cfg_G_le zero_le_one le_rfl hα0 hα1 g (by omega) hαg hy1 t h0t hyt 3
              (le_of_eq htcard)
    calc _ ≤ ∑ _y ∈ t, c ^ 4 * (∏ x ∈ t, pw 1 α x) * KG α g 3 := Finset.sum_le_sum hy
      _ = _ := by rw [Finset.sum_const, htcard, nsmul_eq_mul]; push_cast; ring
  have hmu : mu (pw c α) (tri u v n) = c ^ 3 * ∑ t ∈ tri u v n, ∏ x ∈ t, pw 1 α x := by
    unfold mu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [prod_pw_scale, tri_card hv t ht]
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ ∑ t ∈ tri u v n, c ^ 4 * (∏ x ∈ t, pw 1 α x) * (3 * KG α g 3) :=
        Finset.sum_le_sum hinner
    _ = _ := by
        rw [hmu, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring

end PliegoMuF

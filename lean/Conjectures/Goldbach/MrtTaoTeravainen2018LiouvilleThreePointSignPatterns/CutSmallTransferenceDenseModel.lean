import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceDenseModelAux

/-!
# Self-Contained Dense Model Theorem for the 3-Variable Arithmetic Cut Norm

Pure Mathlib proof (zero `Main`, zero `P792`) of `denseModel3_proved : DenseModel3Prop`
(Zhao / Conlon-Fox-Zhao Theorem 5.1 for `r = 3`, definitionally matching
`GreenTao.dense_model 3 (by omega)`).
-/

namespace MrtTt2018

open scoped BigOperators Pointwise Polynomial
open Finset Real

noncomputable section

/-- Dense model theorem statement for `CutSmall3` (definitionally identical to
`GreenTao.dense_model 3 (by omega)`). -/
def DenseModel3Prop : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (N : ℕ) [NeZero N] (ν f : ZMod N → ℝ),
      CutSmall3 N (fun x => ν x - 1) ε' → (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        ∃ f' : ZMod N → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) ∧
          CutSmall3 N (fun x => f x - f' x) ε

private lemma mem_convexHull_ind {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1) :
    v ∈ convexHull ℝ (Set.range fun S : Finset α => fun a => if a ∈ S then (1 : ℝ) else 0) := by
  let nb : (α → ℝ) → Finset α := fun u => Finset.univ.filter fun a => u a ≠ 0 ∧ u a ≠ 1
  have hmain : ∀ n u, (∀ a, 0 ≤ u a ∧ u a ≤ 1) → (nb u).card ≤ n →
      u ∈ convexHull ℝ (Set.range fun S : Finset α => fun a => if a ∈ S then (1 : ℝ) else 0) := by
    intro n; induction n with
    | zero =>
      intro u hu hc
      have he : nb u = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      refine subset_convexHull ℝ _ ⟨Finset.univ.filter fun a => u a = 1, ?_⟩
      ext a; have hn : a ∉ nb u := by rw [he]; simp
      simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hn
      rcases hn with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ m ih =>
      intro u hu hc
      by_cases hne : (nb u).Nonempty
      · rcases hne with ⟨a₀, ha₀⟩
        let u₁ := Function.update u a₀ 1; let u₀ := Function.update u a₀ 0
        have hb1 : ∀ a, 0 ≤ u₁ a ∧ u₁ a ≤ 1 := fun a => by
          by_cases h : a = a₀; subst h; simp [u₁]; simp [u₁, h, hu a]
        have hb0 : ∀ a, 0 ≤ u₀ a ∧ u₀ a ≤ 1 := fun a => by
          by_cases h : a = a₀; subst h; simp [u₀]; simp [u₀, h, hu a]
        have hsub : ∀ {w : α → ℝ}, (w a₀ = 0 ∨ w a₀ = 1) → (∀ a, a ≠ a₀ → w a = u a) →
            (nb w).card ≤ m := fun {w} hw0 hwe => by
          have hs : nb w ⊆ (nb u).erase a₀ := fun a ha => by
            have hne' : a ≠ a₀ := fun h => by
              subst h; rcases (Finset.mem_filter.mp ha).2 with ⟨c1, c2⟩
              rcases hw0 with e | e <;> tauto
            exact Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [hwe a hne'] using (Finset.mem_filter.mp ha).2⟩⟩
          have := Finset.card_erase_of_mem ha₀
          exact (Finset.card_le_card hs).trans (by omega)
        have hcomb : u = u a₀ • u₁ + (1 - u a₀) • u₀ := by
          ext a; by_cases h : a = a₀; subst h; simp [u₁, u₀]; simp [u₁, u₀, h]; ring
        rw [hcomb]
        exact (convex_convexHull ℝ _)
          (ih u₁ hb1 (hsub (Or.inr (by simp [u₁])) fun a h => by simp [u₁, h]))
          (ih u₀ hb0 (hsub (Or.inl (by simp [u₀])) fun a h => by simp [u₀, h]))
          (hu a₀).1 (by linarith [(hu a₀).2]) (by ring)
      · exact ih u hu (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp)
  exact hmain (nb v).card v hv le_rfl

private lemma dmGenConv3_mem_Phi3 {N : ℕ} [NeZero N] (u : Fin 3 → (Fin 3 → ZMod N) → ℝ)
    (hu : ∀ i w, 0 ≤ u i w ∧ u i w ≤ 1) : dmGenConv3 N u ∈ dmPhi3 N := by
  classical
  have hrep : ∀ i : Fin 3, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ)
      (S : ι → Finset (Fin 3 → ZMod N)),
      (∀ a, 0 ≤ w a) ∧ ∑ a : ι, w a = 1 ∧ ∑ a : ι, w a • dmIndFn3 (S a) = u i := fun i => by
    have hm := mem_convexHull_ind (u i) (hu i)
    rw [mem_convexHull_iff_exists_fintype] at hm
    rcases hm with ⟨ι, _, w, z, hw0, hw1, hz, hs⟩
    choose S hS using hz
    have hS' : ∀ a, dmIndFn3 (S a) = z a := hS
    exact ⟨ι, inferInstance, w, S, hw0, hw1, by simpa [hS'] using hs⟩
  choose ι inst w S hw0 hw1 hsum using hrep
  let : ∀ i : Fin 3, Fintype (ι i) := inst
  have hgen : dmGenConv3 N u =
      ∑ p : ∀ i : Fin 3, ι i, (∏ i : Fin 3, w i (p i)) • dmBasicConv3 N (fun i => S i (p i)) := by
    ext x; simp only [dmGenConv3, dmBasicConv3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; congr 1
    have hp : ∀ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, u i (Function.update y i 0) =
        ∑ p : ∀ i : Fin 3, ι i, (∏ i : Fin 3, w i (p i)) *
          ∏ i : Fin 3, dmIndFn3 (S i (p i)) (Function.update y i 0) := fun y _ => by
      have hf : ∀ i : Fin 3, u i (Function.update y i 0) =
          ∑ a : ι i, w i a * dmIndFn3 (S i a) (Function.update y i 0) := fun i => by
        simpa [Finset.sum_apply, smul_eq_mul] using (congrFun (hsum i) (Function.update y i 0)).symm
      simp_rw [hf]; rw [Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    rw [Finset.sum_congr rfl hp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  rw [hgen]
  refine mem_convexHull_of_exists_fintype _ _ (fun _ => Finset.prod_nonneg fun i _ => hw0 i _) ?_
    (fun p => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)) rfl
  have hu' : (Finset.univ : Finset (∀ i : Fin 3, ι i)) = Fintype.piFinset fun _ => Finset.univ := by
    ext p; simp
  rw [hu', ← Finset.prod_univ_sum]; simp [hw1]

private lemma dmCutNorm3_le_of_cutSmall3 {N : ℕ} [NeZero N] {f : ZMod N → ℝ} {ε : ℝ}
    (h : CutSmall3 N f ε) : dmCutNorm3 N f ≤ ε := dmCutNorm3_le_iff.mpr fun A => by
  let u : Fin 3 → (Fin 3 → ZMod N) → ℝ := fun i y => dmIndFn3 (A i) (Function.update y i 0)
  have hu : CutTest3 u := ⟨fun i y => by unfold u dmIndFn3; split_ifs <;> norm_num,
    fun i x y hxy => by
      have : Function.update x i 0 = Function.update y i 0 := by
        ext j; by_cases hj : j = i; subst hj; simp; simp [hj, hxy j hj]
      simp only [u, this]⟩
  rw [dmBasicConv3, dmInnerG_genConv3]
  exact h u hu

private lemma cutSmall3_of_dmCutNorm3_le {N : ℕ} [NeZero N] {f : ZMod N → ℝ} {ε : ℝ}
    (h : dmCutNorm3 N f ≤ ε) : CutSmall3 N f ε := fun u hu => by
  have heq : cutCorr3 N f u = dmInnerG f (dmGenConv3 N u) := by
    rw [dmInnerG_genConv3]; unfold cutCorr3; congr 1
    refine Finset.sum_congr rfl fun y _ => congrArg (f _ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    exact hu.2 i y (Function.update y i 0) fun j hj => by simp [hj]
  rw [heq]
  exact (abs_dmInnerG_le_cutNorm3 (dmPhi3_subset_symPhi3 (dmGenConv3_mem_Phi3 u hu.1))).trans h

private lemma dense_model_small {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 10) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) [NeZero N] (ν f : ZMod N → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ ν x) → dmCutNorm3 N (ν - fun _ => 1) ≤ η →
      ∃ f' : ZMod N → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) ∧ dmCutNorm3 N (f - f') ≤ ε := by
  have hMpos : 0 < 2 / ε := div_pos (by norm_num) hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-(2 / ε)) (2 / ε)
    (fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn (ε / 8) (by linarith)
  let R : ℝ := 1 + ∑ i ∈ P.support, |P.coeff i| * (2 / ε) ^ i
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ i ∈ P.support, |P.coeff i| * (2 / ε) ^ i :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hMpos.le _)
    linarith
  refine ⟨min (ε / (8 * R)) (1 / 2), lt_min (by positivity) (by norm_num), fun N _ ν f hf hν_cut => ?_⟩
  have hν_nn : ∀ x, 0 ≤ ν x := fun x => (hf x).1.trans (hf x).2
  have hexpν : dmExpG ν ≤ 3 / 2 := by
    have h1 := (abs_dmInnerG_le_cutNorm3 (f := ν - fun _ => 1) one_mem_dmSymPhi3).trans hν_cut
    rw [dmInnerG_sub_left, dmInnerG_one_right, dmInnerG_one_right, dmExpG_const] at h1
    linarith [(abs_le.mp h1).2, min_le_right (ε / (8 * R)) (1 / 2)]
  let K₁ : Set (ZMod N → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (1 + ε / 2)
  let K₂ : Set (ZMod N → ℝ) := { h : ZMod N → ℝ | dmCutNorm3 N h ≤ ε / 2 }
  have hK₁_c : Convex ℝ K₁ := convex_pi fun _ _ => convex_Icc _ _
  have hK₁_k : IsCompact K₁ := isCompact_univ_pi fun _ => isCompact_Icc
  have hK₂_c : Convex ℝ K₂ := fun h₁ hh₁ h₂ hh₂ a b ha hb hab => by
    change dmCutNorm3 N (a • h₁ + b • h₂) ≤ ε / 2
    calc _ ≤ dmCutNorm3 N (a • h₁) + dmCutNorm3 N (b • h₂) := dmCutNorm3_add_le _ _
      _ = a * dmCutNorm3 N h₁ + b * dmCutNorm3 N h₂ := by
          rw [dmCutNorm3_smul, dmCutNorm3_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (ε / 2) + b * (ε / 2) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hh₁ ha) (mul_le_mul_of_nonneg_left hh₂ hb)
      _ = ε / 2 := by rw [← add_mul, hab, one_mul]
  have hK₂_cl : IsClosed K₂ := by
    have hEq : K₂ = ⋂ A, { h : ZMod N → ℝ | |dmInnerG h (dmBasicConv3 N A)| ≤ ε / 2 } := by
      ext h; simp only [K₂, Set.mem_ofPred_eq, Set.mem_iInter, dmCutNorm3_le_iff]
    rw [hEq]; exact isClosed_iInter fun A => isClosed_Iic.preimage (dmInnerG_continuous_left _).abs
  have hf_mem : f ∈ K₁ + K₂ := by
    by_contra hnot
    obtain ⟨L, u, hLu, huf⟩ := geometric_hahn_banach_closed_point
      (hK₁_c.add hK₂_c) (hK₂_cl.add_left_of_isCompact hK₁_k) hnot
    obtain ⟨ψ₀, hL⟩ := dmStrongDual_eq_innerG L
    have h01 : (0 : ZMod N → ℝ) ∈ K₁ := fun _ _ => ⟨le_rfl, by change (0 : ℝ) ≤ 1 + ε / 2; linarith⟩
    have h02 : (0 : ZMod N → ℝ) ∈ K₂ := by change dmCutNorm3 N 0 ≤ ε / 2; rw [dmCutNorm3_zero]; linarith
    have hu : 0 < u := by simpa [map_zero] using hLu 0 ⟨0, h01, 0, h02, by simp⟩
    let ψ : ZMod N → ℝ := u⁻¹ • ψ₀
    have hK_le : ∀ z ∈ K₁ + K₂, dmInnerG z ψ ≤ 1 := fun z hz => by
      rw [dmInnerG_smul_right, inv_mul_eq_div]
      exact le_of_lt ((div_lt_one hu).mpr (by simpa [hL z] using hLu z hz))
    have hf_gt : 1 < dmInnerG f ψ := by
      rw [dmInnerG_smul_right, inv_mul_eq_div]
      exact (one_lt_div hu).mpr (by simpa [hL f] using huf)
    let g₀ : ZMod N → ℝ := fun x => if 0 ≤ ψ x then 1 + ε / 2 else 0
    have hexp_pos : dmExpG (fun x => max (ψ x) 0) ≤ 1 / (1 + ε / 2) := by
      have hg0 := hK_le g₀ ⟨g₀, fun x _ => by dsimp [g₀]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
        0, h02, by simp⟩
      have heq : dmInnerG g₀ ψ = (1 + ε / 2) * dmExpG (fun x => max (ψ x) 0) := by
        unfold dmInnerG dmExpG; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun x _ => by
          dsimp [g₀]; split_ifs with h
          · rw [max_eq_left h]
          · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 2)]; linarith
    have hdual : dmDualNorm3 N ψ ≤ 2 / ε := dmDualNorm3_le_of_bipolar hMpos fun h hh => by
      have hsc : (ε / 2) • h ∈ K₂ := by
        change dmCutNorm3 N ((ε / 2) • h) ≤ ε / 2
        rw [dmCutNorm3_smul, abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_left hh (by linarith)).trans_eq (mul_one _)
      have hle := hK_le ((ε / 2) • h) ⟨0, h01, (ε / 2) • h, hsc, by simp⟩
      rw [dmInnerG_smul_left] at hle; rw [le_div_iff₀ hε]; linarith
    have hPn : ∀ x, |P.eval (ψ x) - max (ψ x) 0| < ε / 8 := fun x =>
      hP (ψ x) (abs_le.mp ((abs_le_dmDualNorm3 ψ x).trans hdual))
    have hPdual : dmDualNorm3 N (fun x => P.eval (ψ x)) ≤ R :=
      (dmDualNorm3_poly_le P ψ).trans <| (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dmDualNorm3_mem ψ).1 hdual i) (abs_nonneg _)).trans
        (by dsimp [R]; linarith)
    have hPcorr : |dmInnerG (ν - fun _ => 1) (fun x => P.eval (ψ x))| ≤ ε / 8 :=
      (abs_dmInnerG_le_dualNorm3_mul_cutNorm3 _ _).trans <|
        (mul_le_mul hPdual hν_cut (dmCutNorm3_nonneg _) hRpos.le).trans <|
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hRpos.le).trans_eq (by field_simp [hRpos.ne'])
    have hs1 : dmInnerG f ψ ≤ dmInnerG ν (fun x => max (ψ x) 0) :=
      (dmInnerG_le_right (fun x => (hf x).1) fun x => le_max_left _ _).trans
        (dmInnerG_le_left (fun x => (hf x).2) fun x => le_max_right _ _)
    have hs2 : dmInnerG ν (fun x => max (ψ x) 0) ≤
        dmInnerG ν (fun x => P.eval (ψ x)) + (ε / 8) * dmExpG ν := by
      have h1 := dmInnerG_le_right hν_nn (g₁ := fun x => max (ψ x) 0)
        (g₂ := fun x => P.eval (ψ x) + ε / 8) fun x => by linarith [(abs_lt.mp (hPn x)).1]
      have h2 : dmInnerG ν (fun x => P.eval (ψ x) + ε / 8) =
          dmInnerG ν (fun x => P.eval (ψ x)) + (ε / 8) * dmExpG ν := by
        rw [show (fun x => P.eval (ψ x) + ε / 8) = (fun x => P.eval (ψ x)) + (ε / 8) • fun _ => (1 : ℝ) by ext; simp,
          dmInnerG_add_right, dmInnerG_smul_right, dmInnerG_one_right]
      linarith
    have hs3 : dmInnerG ν (fun x => P.eval (ψ x)) =
        dmExpG (fun x => P.eval (ψ x)) + dmInnerG (ν - fun _ => 1) (fun x => P.eval (ψ x)) := by
      rw [dmInnerG_sub_left, dmInnerG_one_left]; ring
    have hs4 : dmExpG (fun x => P.eval (ψ x)) ≤ dmExpG (fun x => max (ψ x) 0) + ε / 8 := by
      have h1 := dmExpG_le (f := fun x => P.eval (ψ x))
        (g := fun x => max (ψ x) 0 + ε / 8) fun x => by linarith [(abs_lt.mp (hPn x)).2]
      have h2 : dmExpG (fun x => max (ψ x) 0 + ε / 8) = dmExpG (fun x => max (ψ x) 0) + ε / 8 := by
        change dmExpG ((fun x => max (ψ x) 0) + fun _ => ε / 8) = _; rw [dmExpG_add, dmExpG_const]
      linarith
    have hmul : (ε / 8) * dmExpG ν ≤ (ε / 8) * (3 / 2) := mul_le_mul_of_nonneg_left hexpν (by linarith)
    have hle1 : 1 / (1 + ε / 2) + (7 / 16) * ε ≤ 1 := by
      have hd : (0 : ℝ) < 1 + ε / 2 := by linarith
      rw [div_add' _ _ _ hd.ne', div_le_one hd]; nlinarith
    linarith [(abs_le.mp hPcorr).2]
  rcases hf_mem with ⟨g, hg, h, hh, hfeq⟩
  change dmCutNorm3 N h ≤ ε / 2 at hh
  let f' : ZMod N → ℝ := (1 + ε / 2)⁻¹ • g
  have hden : (0 : ℝ) < 1 + ε / 2 := by linarith
  refine ⟨f', fun x => ⟨mul_nonneg (inv_nonneg.mpr hden.le) (hg x (Set.mem_univ x)).1, by
    dsimp [f']; rw [inv_mul_le_iff₀ hden, mul_one]
    exact (hg x (Set.mem_univ x)).2⟩, ?_⟩
  have hdiff : f - f' = h + (g - f') := by ext x; have := congrFun hfeq x; simp at this ⊢; linarith
  have hgf : dmCutNorm3 N (g - f') ≤ ε / 2 := dmCutNorm3_le_iff.mpr fun A => by
    have hpt : ∀ x, 0 ≤ (g - f') x ∧ (g - f') x ≤ ε / 2 := fun x => by
      have hgx := hg x (Set.mem_univ x)
      have he : (g - f') x = ((ε / 2) / (1 + ε / 2)) * g x := by
        simp only [Pi.sub_apply, f', Pi.smul_apply, smul_eq_mul]; field_simp [hden.ne']; ring
      rw [he]
      exact ⟨mul_nonneg (by positivity) hgx.1,
        (mul_le_mul_of_nonneg_left hgx.2 (by positivity)).trans_eq (div_mul_cancel₀ _ hden.ne')⟩
    have h0 : 0 ≤ dmInnerG (g - f') (dmBasicConv3 N A) :=
      div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hpt x).1 (dmBasicConv3_bounds A x).1)
        (Nat.cast_nonneg N)
    rw [abs_of_nonneg h0]
    exact (dmInnerG_le_right (fun x => (hpt x).1) fun x => (dmBasicConv3_bounds A x).2).trans
      (by rw [dmInnerG_one_right]; exact (dmExpG_le fun x => (hpt x).2).trans_eq (dmExpG_const _))
  rw [hdiff]; exact (dmCutNorm3_add_le _ _).trans (by linarith [hh, hgf])

/-- Self-contained Dense Model Theorem for the 3-variable arithmetic cut norm `CutSmall3`. -/
theorem denseModel3_proved : DenseModel3Prop := by
  intro ε hε
  obtain ⟨η, hη, hmain⟩ := dense_model_small
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 10)) (min_le_right _ _)
  refine ⟨η, hη, fun N _ ν f hν hf => ?_⟩
  obtain ⟨f', hf'b, hf'c⟩ := hmain N ν f hf (dmCutNorm3_le_of_cutSmall3 hν)
  exact ⟨f', hf'b, cutSmall3_of_dmCutNorm3_le (hf'c.trans (min_le_left _ _))⟩

end

end MrtTt2018

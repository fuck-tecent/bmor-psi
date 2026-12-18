import Conjectures.BrownianBuriedPoints.ThinSeam.PlanarTD

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Upper box dimension `≤ 1/3` of `A_plan ∩ B_plan` -/

private def qOf (L : ℕ) (σ : Fin L → Bool) : Cant :=
  fun n => if h : n < L then σ ⟨n, h⟩ else alt n

private lemma J_base_three_clusters (L : ℕ) (σ : Fin L → Bool) :
    ∀ (x : Cant) (y : ℝ), (∀ i : Fin L, x i.1 = σ i) → (x, y) ∈ J_base →
      |y - (hVal (qOf L σ) - nextWeight (qOf L σ))| ≤ 3 * ((256 : ℝ)⁻¹) ^ (L + 3) ∨
      y = hVal (qOf L σ) ∨
      |y - (hVal (qOf L σ) + nextWeight (qOf L σ))| ≤ 3 * ((256 : ℝ)⁻¹) ^ (L + 3) := by
  intro x y hxeq hxy
  let q := qOf L σ
  have hq_fin : isFin q := by
    refine (Set.finite_lt_nat L).subset fun n hn => ?_
    by_contra hge
    have : ¬ n < L := hge
    change (if h : n < L then σ ⟨n, h⟩ else alt n) ≠ alt n at hn
    simp [this] at hn
  have hq_alt : ∀ i ≥ L, q i = alt i := fun i hi => by
    dsimp only [q, qOf]; simp [not_lt.mpr hi]
  by_cases hxq : x = q
  · subst hxq
    rcases hxy with hD | hS
    · rcases hD with ⟨hinf, _⟩ | ⟨_, hy | hy⟩
      · exact (hinf hq_fin).elim
      · left; dsimp only at hy; rw [hy, sub_self, abs_zero]; positivity
      · right; right; dsimp only at hy; rw [hy, sub_self, abs_zero]; positivity
    · exact Or.inr (Or.inl hS.2)
  · have hagree : ∀ i < L, x i = q i := fun i hi => by
      dsimp only [q, qOf]; simp [hi, hxeq ⟨i, hi⟩]
    obtain ⟨n₀, hLn₀, _, _, hdist, hnw⟩ := abs_hVal_sub_of_eq_lt_fin hq_fin hq_alt hagree hxq
    have hDp : (x, y) ∈ Dplus_base := hxy.elim (fun h => D_base_sub_Dplus_base h) (fun h => S_base_sub_Dplus_base h)
    have hy_near := Dplus_base_y_near_hVal hDp
    dsimp only at hy_near
    have hpow : ((256 : ℝ)⁻¹) ^ (n₀ + 3) ≤ ((256 : ℝ)⁻¹) ^ (L + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    by_cases hpar : n₀ % 2 = 0
    · right; right
      simp only [hpar, ↓reduceIte, one_mul] at hdist
      have htri : |y - (hVal q + nextWeight q)| ≤ |y - hVal x| + |hVal x - (hVal q + nextWeight q)| := by
        simpa [sub_add_sub_cancel] using abs_add_le (y - hVal x) (hVal x - (hVal q + nextWeight q))
      linarith
    · left
      simp only [hpar, ↓reduceIte] at hdist
      have heq_sub : hVal q + -1 * nextWeight q = hVal q - nextWeight q := by ring
      rw [heq_sub] at hdist
      have htri : |y - (hVal q - nextWeight q)| ≤ |y - hVal x| + |hVal x - (hVal q - nextWeight q)| := by
        simpa [sub_add_sub_cancel] using abs_add_le (y - hVal x) (hVal x - (hVal q - nextWeight q))
      linarith

private abbrev JCell (L : ℕ) := Bool × (Fin L → Bool) × Fin (8 * L + 1) × Fin 3

private def clusterIdx (L : ℕ) (σ : Fin L → Bool) (yBase : ℝ) : Fin 3 :=
  if |yBase - (hVal (qOf L σ) - nextWeight (qOf L σ))| ≤ 3 * ((256 : ℝ)⁻¹) ^ (L + 3) then ⟨0, by omega⟩
  else if yBase = hVal (qOf L σ) then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private def cellOf (L : ℕ) (p : Strip) : JCell L :=
  let isP1 : Bool := decide (1 / 2 ≤ p.2.1)
  let σ : Fin L → Bool := fun i => p.1 i.1
  let cNat : ℕ := ((Finset.univ : Finset (Fin (8 * L))).filter (fun j => cEmb (qSeq j.1) < cEmb p.1)).card
  have hc_lt : cNat < 8 * L + 1 := Nat.lt_succ_of_le (by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (8 * L))) (fun j => cEmb (qSeq j.1) < cEmb p.1)
    simpa using this)
  let yBase := if isP1 then patchUnscale P₁ p.2.1 else patchUnscale P₀ p.2.1
  (isP1, σ, ⟨cNat, hc_lt⟩, clusterIdx L σ yBase)

private lemma clusterIdx_eq_imp_diff_le (L : ℕ) (σ : Fin L → Bool) {x₁ x₂ : Cant} {y₁ y₂ : ℝ}
    (hx₁ : ∀ i : Fin L, x₁ i.1 = σ i) (hx₂ : ∀ i : Fin L, x₂ i.1 = σ i)
    (hJ₁ : (x₁, y₁) ∈ J_base) (hJ₂ : (x₂, y₂) ∈ J_base)
    (hbeq : clusterIdx L σ y₁ = clusterIdx L σ y₂) :
    |y₁ - y₂| ≤ 6 * ((256 : ℝ)⁻¹) ^ (L + 3) := by
  have hc1 := J_base_three_clusters L σ x₁ y₁ hx₁ hJ₁
  have hc2 := J_base_three_clusters L σ x₂ y₂ hx₂ hJ₂
  unfold clusterIdx at hbeq
  by_cases ha1 : |y₁ - (hVal (qOf L σ) - nextWeight (qOf L σ))| ≤ 3 * ((256 : ℝ)⁻¹) ^ (L + 3) <;>
  by_cases ha2 : |y₂ - (hVal (qOf L σ) - nextWeight (qOf L σ))| ≤ 3 * ((256 : ℝ)⁻¹) ^ (L + 3)
  · have htri : |y₁ - y₂| ≤ |y₁ - (hVal (qOf L σ) - nextWeight (qOf L σ))| +
        |y₂ - (hVal (qOf L σ) - nextWeight (qOf L σ))| := by
      have := abs_add_le (y₁ - (hVal (qOf L σ) - nextWeight (qOf L σ)))
        ((hVal (qOf L σ) - nextWeight (qOf L σ)) - y₂)
      rw [sub_add_sub_cancel, abs_sub_comm (hVal (qOf L σ) - nextWeight (qOf L σ)) y₂] at this; exact this
    linarith
  · simp only [ha1, ha2, ↓reduceIte] at hbeq
    split_ifs at hbeq <;> exact absurd (congrArg Fin.val hbeq) (by decide)
  · simp only [ha1, ha2, ↓reduceIte] at hbeq
    split_ifs at hbeq <;> exact absurd (congrArg Fin.val hbeq) (by decide)
  · simp only [ha1, ha2, ↓reduceIte] at hbeq
    by_cases hb1 : y₁ = hVal (qOf L σ) <;> by_cases hb2 : y₂ = hVal (qOf L σ)
    · rw [hb1, hb2, sub_self, abs_zero]; positivity
    · simp only [hb1, hb2, ↓reduceIte] at hbeq; exact absurd (congrArg Fin.val hbeq) (by decide)
    · simp only [hb1, hb2, ↓reduceIte] at hbeq; exact absurd (congrArg Fin.val hbeq) (by decide)
    · have h1r := (hc1.resolve_left ha1).resolve_left hb1
      have h2r := (hc2.resolve_left ha2).resolve_left hb2
      have htri : |y₁ - y₂| ≤ |y₁ - (hVal (qOf L σ) + nextWeight (qOf L σ))| +
          |y₂ - (hVal (qOf L σ) + nextWeight (qOf L σ))| := by
        have := abs_add_le (y₁ - (hVal (qOf L σ) + nextWeight (qOf L σ)))
          ((hVal (qOf L σ) + nextWeight (qOf L σ)) - y₂)
        rw [sub_add_sub_cancel, abs_sub_comm (hVal (qOf L σ) + nextWeight (qOf L σ)) y₂] at this; exact this
      linarith

private lemma cellOf_y_diff_le (L : ℕ) {p₁ p₂ : Strip}
    (hp₁ : p₁ ∈ J01_strip) (hp₂ : p₂ ∈ J01_strip) (hceq : cellOf L p₁ = cellOf L p₂) :
    |p₁.2.1 - p₂.2.1| ≤ 2 * ((256 : ℝ)⁻¹) ^ L := by
  have hP1_eq : decide (1 / 2 ≤ p₁.2.1) = decide (1 / 2 ≤ p₂.2.1) := congrArg Prod.fst hceq
  have hσ_eq : (fun i : Fin L => p₁.1 i.1) = (fun i : Fin L => p₂.1 i.1) := congrArg (fun c => c.2.1) hceq
  have hb_eq : (cellOf L p₁).2.2.2 = (cellOf L p₂).2.2.2 := congrArg (fun c => c.2.2.2) hceq
  have hdrop0 : ∀ x : Cant, patchDrop P₀ x = x := fun x => by ext n; simp [patchDrop, P₀]
  have hdrop1 : ∀ x : Cant, patchDrop P₁ x = x := fun x => by ext n; simp [patchDrop, P₁]
  have hp1_patch : (p₁.2.1 < 1 / 2 ∧ stripVal p₁ ∈ patchJ P₀) ∨ (1 / 2 ≤ p₁.2.1 ∧ stripVal p₁ ∈ patchJ P₁) := by
    rcases hp₁ with h0 | h1
    · left; refine ⟨?_, h0⟩
      have hb := (patchDplus_sub_box P₀ (by rcases h0 with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [stripVal, P₀] at hb; linarith [hb.2]
    · right; refine ⟨?_, h1⟩
      have hb := (patchDplus_sub_box P₁ (by rcases h1 with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [stripVal, P₁] at hb; linarith [hb.1]
  have hp2_patch : (p₂.2.1 < 1 / 2 ∧ stripVal p₂ ∈ patchJ P₀) ∨ (1 / 2 ≤ p₂.2.1 ∧ stripVal p₂ ∈ patchJ P₁) := by
    rcases hp₂ with h0 | h1
    · left; refine ⟨?_, h0⟩
      have hb := (patchDplus_sub_box P₀ (by rcases h0 with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [stripVal, P₀] at hb; linarith [hb.2]
    · right; refine ⟨?_, h1⟩
      have hb := (patchDplus_sub_box P₁ (by rcases h1 with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [stripVal, P₁] at hb; linarith [hb.1]
  have hpow_le : 6 * ((256 : ℝ)⁻¹) ^ (L + 3) ≤ 2 * ((256 : ℝ)⁻¹) ^ L := by
    have : ((256 : ℝ)⁻¹) ^ (L + 3) = ((256 : ℝ)⁻¹) ^ L * ((256 : ℝ)⁻¹) ^ 3 := pow_add _ L 3
    rw [this]; have hpos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ L := by positivity
    nlinarith [show ((256 : ℝ)⁻¹ : ℝ) ^ 3 < 1 / 100 by norm_num]
  rcases hp1_patch with ⟨hlt1, hJ1⟩ | ⟨hge1, hJ1⟩ <;> rcases hp2_patch with ⟨hlt2, hJ2⟩ | ⟨hge2, hJ2⟩
  · have hd1 : decide (1 / 2 ≤ p₁.2.1) = false := decide_eq_false (not_le.mpr hlt1)
    have hd2 : decide (1 / 2 ≤ p₂.2.1) = false := decide_eq_false (not_le.mpr hlt2)
    have hb' : clusterIdx L (fun i => p₁.1 i.1) (patchUnscale P₀ p₁.2.1) =
        clusterIdx L (fun i => p₁.1 i.1) (patchUnscale P₀ p₂.2.1) := by
      dsimp only [cellOf] at hb_eq
      simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hb_eq
      rwa [← hσ_eq] at hb_eq
    have hJ1' : (p₁.1, patchUnscale P₀ p₁.2.1) ∈ J_base := by
      rw [← hdrop0 p₁.1]; rcases hJ1 with h | h; exact Or.inl h.2; exact Or.inr h.2
    have hJ2' : (p₂.1, patchUnscale P₀ p₂.2.1) ∈ J_base := by
      rw [← hdrop0 p₂.1]; rcases hJ2 with h | h; exact Or.inl h.2; exact Or.inr h.2
    have hbase := clusterIdx_eq_imp_diff_le L (fun i => p₁.1 i.1) (fun _ => rfl)
      (fun i => (congrFun hσ_eq i).symm) hJ1' hJ2' hb'
    have hp0_sc : ∀ u : ℝ, patchScale P₀ u = 1 / 5 + (1 / 5 : ℝ) * u := fun u => by
      unfold patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have e1 := (patchScale_unscale P₀ p₁.2.1).symm.trans (hp0_sc _)
    have e2 := (patchScale_unscale P₀ p₂.2.1).symm.trans (hp0_sc _)
    have hsc : |p₁.2.1 - p₂.2.1| = (1 / 5 : ℝ) * |patchUnscale P₀ p₁.2.1 - patchUnscale P₀ p₂.2.1| := by
      conv_lhs => rw [e1, e2]
      rw [show (1 / 5 + (1 / 5 : ℝ) * patchUnscale P₀ p₁.2.1) -
        (1 / 5 + (1 / 5 : ℝ) * patchUnscale P₀ p₂.2.1) =
        (1 / 5 : ℝ) * (patchUnscale P₀ p₁.2.1 - patchUnscale P₀ p₂.2.1) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    have hpow_nn : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ L := by positivity
    rw [hsc]; linarith
  · exfalso
    have hd1 : decide (1 / 2 ≤ p₁.2.1) = false := decide_eq_false (not_le.mpr hlt1)
    have hd2 : decide (1 / 2 ≤ p₂.2.1) = true := decide_eq_true hge2
    rw [hd1, hd2] at hP1_eq; exact Bool.noConfusion hP1_eq
  · exfalso
    have hd1 : decide (1 / 2 ≤ p₁.2.1) = true := decide_eq_true hge1
    have hd2 : decide (1 / 2 ≤ p₂.2.1) = false := decide_eq_false (not_le.mpr hlt2)
    rw [hd1, hd2] at hP1_eq; exact Bool.noConfusion hP1_eq
  · have hd1 : decide (1 / 2 ≤ p₁.2.1) = true := decide_eq_true hge1
    have hd2 : decide (1 / 2 ≤ p₂.2.1) = true := decide_eq_true hge2
    have hb' : clusterIdx L (fun i => p₁.1 i.1) (patchUnscale P₁ p₁.2.1) =
        clusterIdx L (fun i => p₁.1 i.1) (patchUnscale P₁ p₂.2.1) := by
      dsimp only [cellOf] at hb_eq
      simp only [hd1, hd2, ↓reduceIte] at hb_eq
      rwa [← hσ_eq] at hb_eq
    have hJ1' : (p₁.1, patchUnscale P₁ p₁.2.1) ∈ J_base := by
      rw [← hdrop1 p₁.1]; rcases hJ1 with h | h; exact Or.inl h.2; exact Or.inr h.2
    have hJ2' : (p₂.1, patchUnscale P₁ p₂.2.1) ∈ J_base := by
      rw [← hdrop1 p₂.1]; rcases hJ2 with h | h; exact Or.inl h.2; exact Or.inr h.2
    have hbase := clusterIdx_eq_imp_diff_le L (fun i => p₁.1 i.1) (fun _ => rfl)
      (fun i => (congrFun hσ_eq i).symm) hJ1' hJ2' hb'
    have hp1_sc : ∀ u : ℝ, patchScale P₁ u = 4 / 5 - (1 / 5 : ℝ) * u := fun u => by
      unfold patchScale P₁; simp only [↓reduceIte]; ring
    have e1 := (patchScale_unscale P₁ p₁.2.1).symm.trans (hp1_sc _)
    have e2 := (patchScale_unscale P₁ p₂.2.1).symm.trans (hp1_sc _)
    have hsc : |p₁.2.1 - p₂.2.1| = (1 / 5 : ℝ) * |patchUnscale P₁ p₁.2.1 - patchUnscale P₁ p₂.2.1| := by
      conv_lhs => rw [e1, e2]
      rw [show (4 / 5 - (1 / 5 : ℝ) * patchUnscale P₁ p₁.2.1) -
        (4 / 5 - (1 / 5 : ℝ) * patchUnscale P₁ p₂.2.1) =
        -((1 / 5 : ℝ) * (patchUnscale P₁ p₁.2.1 - patchUnscale P₁ p₂.2.1)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    have hpow_nn : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ L := by positivity
    rw [hsc]; linarith

private lemma cellOf_dist_le (L : ℕ) {p₁ p₂ : Strip}
    (hp₁ : p₁ ∈ J01_strip) (hp₂ : p₂ ∈ J01_strip) (hceq : cellOf L p₁ = cellOf L p₂) :
    dist (ΦA p₁) (ΦA p₂) ≤ 25 * ((256 : ℝ)⁻¹) ^ L := by
  let M := 8 * L
  have hσ_eq : (fun i : Fin L => p₁.1 i.1) = (fun i : Fin L => p₂.1 i.1) := congrArg (fun c => c.2.1) hceq
  have hc_eq : ((Finset.univ : Finset (Fin M)).filter (fun j => cEmb (qSeq j.1) < cEmb p₁.1)).card =
      ((Finset.univ : Finset (Fin M)).filter (fun j => cEmb (qSeq j.1) < cEmb p₂.1)).card :=
    congrArg (fun c => c.2.2.1.1) hceq
  have hcEmb_diff : |cEmb p₁.1 - cEmb p₂.1| ≤ ((256 : ℝ)⁻¹) ^ L :=
    abs_cEmb_sub_le_of_eq_lt fun i hi => congrFun hσ_eq ⟨i, hi⟩
  have hfilt_eq : ∀ j < M, (cEmb (qSeq j) < cEmb p₁.1 ↔ cEmb (qSeq j) < cEmb p₂.1) := by
    let S₁ := (Finset.univ : Finset (Fin M)).filter (fun j => cEmb (qSeq j.1) < cEmb p₁.1)
    let S₂ := (Finset.univ : Finset (Fin M)).filter (fun j => cEmb (qSeq j.1) < cEmb p₂.1)
    have hSeq : S₁ = S₂ := by
      rcases le_total (cEmb p₁.1) (cEmb p₂.1) with hle | hle
      · exact Finset.eq_of_subset_of_card_le
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hle⟩)
          (le_of_eq hc_eq.symm)
      · exact (Finset.eq_of_subset_of_card_le
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hle⟩)
          (le_of_eq hc_eq)).symm
    intro j hj
    have h1 := Finset.ext_iff.mp hSeq ⟨j, hj⟩
    simpa [S₁, S₂] using h1
  have hy_diff : |p₁.2.1 - p₂.2.1| ≤ 2 * ((256 : ℝ)⁻¹) ^ L := cellOf_y_diff_le L hp₁ hp₂ hceq
  have hrA_diff : |rA p₁.1 p₁.2.1 - rA p₂.1 p₂.2.1| ≤ 3 * ((256 : ℝ)⁻¹) ^ L := by
    have hbase_diff : |rBase p₁.1 - rBase p₂.1| ≤ ((256 : ℝ)⁻¹) ^ L := by
      unfold rBase
      have : (1 / 2 - (256 : ℝ)⁻¹ * cEmb p₁.1) - (1 / 2 - (256 : ℝ)⁻¹ * cEmb p₂.1) =
          -((256 : ℝ)⁻¹ * (cEmb p₁.1 - cEmb p₂.1)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (256 : ℝ)⁻¹)]
      linarith [show (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ L by positivity]
    have hsh_diff : |shiftA p₁.1 p₁.2.1 - shiftA p₂.1 p₂.2.1| ≤ 2 * ((256 : ℝ)⁻¹) ^ L := by
      let f1 : ℕ → ℝ := fun j => if cEmb (qSeq j) < cEmb p₁.1 then epsW j * etaQ (qSeq j) p₁.2.1 else 0
      let f2 : ℕ → ℝ := fun j => if cEmb (qSeq j) < cEmb p₂.1 then epsW j * etaQ (qSeq j) p₂.2.1 else 0
      have hf1 : Summable f1 := summable_shiftA_term p₁.1 p₁.2.1
      have hf2 : Summable f2 := summable_shiftA_term p₂.1 p₂.2.1
      have hsub : Summable (fun j => |f1 j - f2 j|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => by
          have h1 : |f1 j| ≤ epsW j := by
            dsimp only [f1]; split_ifs
            · rw [abs_of_nonneg (mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _))]
              exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _)
            · rw [abs_zero]; exact le_of_lt (epsW_pos j)
          have h2 : |f2 j| ≤ epsW j := by
            dsimp only [f2]; split_ifs
            · rw [abs_of_nonneg (mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _))]
              exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _)
            · rw [abs_zero]; exact le_of_lt (epsW_pos j)
          linarith [abs_sub (f1 j) (f2 j)]) (summable_epsW.add summable_epsW)
      have hts : |shiftA p₁.1 p₁.2.1 - shiftA p₂.1 p₂.2.1| ≤ ∑' j, |f1 j - f2 j| := by
        change |∑' j, f1 j - ∑' j, f2 j| ≤ _
        rw [← hf1.tsum_sub hf2]
        exact abs_tsum_le hsub
      rw [← hsub.sum_add_tsum_nat_add M] at hts
      have hhead : ∑ j ∈ Finset.range M, |f1 j - f2 j| ≤ ((256 : ℝ)⁻¹) ^ L := by
        have hterm : ∀ j ∈ Finset.range M, |f1 j - f2 j| ≤ epsW j * (2 * |p₁.2.1 - p₂.2.1|) := by
          intro j hj
          have hiff := hfilt_eq j (Finset.mem_range.mp hj)
          dsimp only [f1, f2]
          by_cases h1 : cEmb (qSeq j) < cEmb p₁.1
          · have h2 : cEmb (qSeq j) < cEmb p₂.1 := hiff.mp h1
            simp only [h1, h2, ↓reduceIte]
            rw [← mul_sub, abs_mul, abs_of_pos (epsW_pos j)]
            exact mul_le_mul_of_nonneg_left (abs_etaQ_sub_le _ _ _) (le_of_lt (epsW_pos j))
          · have h2 : ¬ cEmb (qSeq j) < cEmb p₂.1 := fun h => h1 (hiff.mpr h)
            simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
            have := epsW_pos j; positivity
        calc
          ∑ j ∈ Finset.range M, |f1 j - f2 j|
              ≤ ∑ j ∈ Finset.range M, epsW j * (2 * |p₁.2.1 - p₂.2.1|) := Finset.sum_le_sum hterm
          _ = (∑ j ∈ Finset.range M, epsW j) * (2 * |p₁.2.1 - p₂.2.1|) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑' j, epsW j) * (2 * |p₁.2.1 - p₂.2.1|) :=
              mul_le_mul_of_nonneg_right (summable_epsW.sum_le_tsum _ (fun _ _ => le_of_lt (epsW_pos _))) (by positivity)
          _ ≤ ((256 : ℝ)⁻¹) ^ L := by
              rw [tsum_epsW]
              have : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ L := by positivity
              nlinarith
      have htail : ∑' j, |f1 (j + M) - f2 (j + M)| ≤ ((256 : ℝ)⁻¹) ^ L := by
        have hterm : ∀ j, |f1 (j + M) - f2 (j + M)| ≤ epsW (j + M) := by
          intro j
          have h1_nonneg : 0 ≤ f1 (j + M) := by dsimp only [f1]; split_ifs; exact mul_nonneg (le_of_lt (epsW_pos _)) (etaQ_nonneg _ _); exact le_rfl
          have h2_nonneg : 0 ≤ f2 (j + M) := by dsimp only [f2]; split_ifs; exact mul_nonneg (le_of_lt (epsW_pos _)) (etaQ_nonneg _ _); exact le_rfl
          have h1_le : f1 (j + M) ≤ epsW (j + M) := by dsimp only [f1]; split_ifs; exact mul_le_of_le_one_right (le_of_lt (epsW_pos _)) (etaQ_le_one _ _); exact le_of_lt (epsW_pos _)
          have h2_le : f2 (j + M) ≤ epsW (j + M) := by dsimp only [f2]; split_ifs; exact mul_le_of_le_one_right (le_of_lt (epsW_pos _)) (etaQ_le_one _ _); exact le_of_lt (epsW_pos _)
          rw [abs_le]; constructor <;> linarith
        have hs_tail : Summable (fun j => epsW (j + M)) := (summable_nat_add_iff M).mpr summable_epsW
        have hle := ((summable_nat_add_iff M).mpr hsub).tsum_le_tsum hterm hs_tail
        have htail_eps : ∑' j : ℕ, epsW (j + M) = ((2 : ℝ)⁻¹) ^ (M + 9) := by
          rw [← tsum_epsW_tail M]
          exact tsum_congr fun j => by rw [Nat.add_comm]
        rw [htail_eps] at hle
        have hpow_eq : ((2 : ℝ)⁻¹) ^ (M + 9) ≤ ((256 : ℝ)⁻¹) ^ L := by
          have h1 : ((256 : ℝ)⁻¹) ^ L = ((2 : ℝ)⁻¹) ^ (8 * L) := by
            rw [pow_mul]; congr 1; norm_num
          rw [h1]
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp only [M]; omega)
        exact le_trans hle hpow_eq
      linarith
    unfold rA
    have : (rBase p₁.1 - shiftA p₁.1 p₁.2.1) - (rBase p₂.1 - shiftA p₂.1 p₂.2.1) =
        (rBase p₁.1 - rBase p₂.1) - (shiftA p₁.1 p₁.2.1 - shiftA p₂.1 p₂.2.1) := by ring
    rw [this]
    linarith [abs_sub (rBase p₁.1 - rBase p₂.1) (shiftA p₁.1 p₁.2.1 - shiftA p₂.1 p₂.2.1)]
  have hr2_le : |rA p₂.1 p₂.2.1| ≤ 1 := by
    have hb := rA_bounds p₂.1 p₂.2.1
    rw [abs_of_pos (by linarith)]; linarith
  have hdist := polarUp_dist_le (r₁ := rA p₁.1 p₁.2.1) (t₁ := p₁.2.1) (t₂ := p₂.2.1) hr2_le
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpow_pos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ L := by positivity
  have h25 : 2 * |rA p₁.1 p₁.2.1 - rA p₂.1 p₂.2.1| + 2 * Real.pi * |p₁.2.1 - p₂.2.1| ≤
      25 * ((256 : ℝ)⁻¹) ^ L := by nlinarith [abs_nonneg (p₁.2.1 - p₂.2.1), Real.pi_pos]
  exact le_trans hdist h25

lemma box_dim_J_plan :
    ∀ d : ℝ, 1 / 3 < d → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ U : Finset ℂ, (U.card : ℝ) ≤ r ^ (-d) ∧ ∀ z ∈ A_plan ∩ B_plan, ∃ w ∈ U, dist z w < r := by
  intro d hd
  have hdiff_pos : 0 < d - 1 / 4 := by linarith
  let δ : ℝ := min (1 / 2) (((1 / 540 : ℝ)) ^ (1 / (d - 1 / 4)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨δ, hδ_pos, fun r hr0 hrδ => ?_⟩
  have hr_half : r < 1 / 2 := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hr_pow : r ^ (d - 1 / 4) ≤ 1 / 540 := by
    have h1 : r ≤ ((1 / 540 : ℝ)) ^ (1 / (d - 1 / 4)) := le_of_lt (lt_of_lt_of_le hrδ (min_le_right _ _))
    have h2 : r ^ (d - 1 / 4) ≤ (((1 / 540 : ℝ)) ^ (1 / (d - 1 / 4))) ^ (d - 1 / 4) :=
      Real.rpow_le_rpow (le_of_lt hr0) h1 (le_of_lt hdiff_pos)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 540), one_div_mul_cancel (ne_of_gt hdiff_pos),
      Real.rpow_one] at h2
    exact h2
  have hexL : ∃ L : ℕ, 25 * ((256 : ℝ)⁻¹) ^ L < r := by
    obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 25 r hr0
    exact ⟨M + 3, hM M le_rfl⟩
  let L := Nat.find hexL
  have hL_lt : 25 * ((256 : ℝ)⁻¹) ^ L < r := Nat.find_spec hexL
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, pow_zero, mul_one] at hL_lt
    linarith
  have hL_prev : r ≤ 25 * ((256 : ℝ)⁻¹) ^ (L - 1) := not_lt.mp (Nat.find_min hexL (by omega))
  have h256_bound : (256 : ℝ) ^ L ≤ 6400 / r := by
    have hpow_eq : ((256 : ℝ)⁻¹) ^ (L - 1) = 256 * ((256 : ℝ)⁻¹) ^ L := by
      conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_eq] at hL_prev
    have h2 : r ≤ 6400 * ((256 : ℝ)⁻¹) ^ L := by linarith
    rw [inv_pow] at h2
    have hpos256 : (0 : ℝ) < (256 : ℝ) ^ L := by positivity
    rw [le_div_iff₀ hr0]
    have h3 : r * (256 : ℝ) ^ L ≤ 6400 * (((256 : ℝ) ^ L)⁻¹ * (256 : ℝ) ^ L) := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hpos256); linarith
    rwa [inv_mul_cancel₀ (ne_of_gt hpos256), mul_one, mul_comm] at h3
  let nonempCells : Finset (JCell L) :=
    (Finset.univ : Finset (JCell L)).filter (fun c => ∃ p ∈ J01_strip, cellOf L p = c)
  let rep : JCell L → ℂ := fun c =>
    if h : ∃ p ∈ J01_strip, cellOf L p = c then ΦA h.choose else 0
  let U : Finset ℂ := nonempCells.image rep
  refine ⟨U, ?_, ?_⟩
  · have hcard_le : U.card ≤ Fintype.card (JCell L) :=
      le_trans Finset.card_image_le (Finset.card_le_univ nonempCells)
    have hcell_card : Fintype.card (JCell L) = 2 * 2 ^ L * (8 * L + 1) * 3 := by
      simp [JCell, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
      ring
    have h8L : 8 * L + 1 ≤ 9 * 2 ^ L := by
      have h1 : L ≤ 2 ^ L := by
        induction L with
        | zero => norm_num
        | succ n ih =>
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [pow_succ]; omega
      omega
    have hnat_bound : U.card ≤ 54 * 4 ^ L := by
      have h4 : 2 ^ L * 2 ^ L = 4 ^ L := by rw [← mul_pow]; norm_num
      calc
        U.card ≤ 2 * 2 ^ L * (8 * L + 1) * 3 := hcell_card ▸ hcard_le
        _ ≤ 2 * 2 ^ L * (9 * 2 ^ L) * 3 := by
          have := Nat.mul_le_mul_left (2 * 2 ^ L) h8L
          exact Nat.mul_le_mul_right 3 this
        _ = 54 * (2 ^ L * 2 ^ L) := by ring
        _ = 54 * 4 ^ L := by rw [h4]
    have h4L_bound : (4 : ℝ) ^ L ≤ 10 * r ^ (-(1 / 4 : ℝ)) := by
      have hpow4 : ((4 : ℝ) ^ L) ^ (4 : ℕ) = (256 : ℝ) ^ L := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h4_le : ((4 : ℝ) ^ L) ^ (4 : ℕ) ≤ (10 * r ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) := by
        rw [hpow4, mul_pow, ← Real.rpow_natCast (r ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul (le_of_lt hr0)]
        have hexp : -(1 / 4 : ℝ) * (4 : ℕ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
        have h10 : (10 : ℝ) ^ (4 : ℕ) = 10000 := by norm_num
        rw [h10, ← div_eq_mul_inv]
        exact le_trans h256_bound (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hr0))
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4_le
    have hU_real : (U.card : ℝ) ≤ 540 * r ^ (-(1 / 4 : ℝ)) := by
      have h1 : (U.card : ℝ) ≤ 54 * (4 : ℝ) ^ L := by exact_mod_cast hnat_bound
      linarith
    have hfinal : 540 * r ^ (-(1 / 4 : ℝ)) ≤ r ^ (-d) := by
      have hmul := mul_le_mul_of_nonneg_right hr_pow (by positivity : (0 : ℝ) ≤ 540 * r ^ (-d))
      have hlhs : r ^ (d - 1 / 4) * (540 * r ^ (-d)) = 540 * r ^ (-(1 / 4 : ℝ)) := by
        have : r ^ (d - 1 / 4) * r ^ (-d) = r ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hr0]; congr 1; ring
        linarith
      have hrhs : (1 / 540 : ℝ) * (540 * r ^ (-d)) = r ^ (-d) := by ring
      linarith
    exact le_trans hU_real hfinal
  · intro z hzJ
    rw [A_inter_B_plan_eq] at hzJ
    obtain ⟨p, hpJ, rfl⟩ := hzJ
    let c := cellOf L p
    have hex : ∃ q ∈ J01_strip, cellOf L q = c := ⟨p, hpJ, rfl⟩
    have hc_mem : c ∈ nonempCells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    refine ⟨rep c, Finset.mem_image_of_mem rep hc_mem, ?_⟩
    dsimp only [rep]
    simp only [hex, ↓reduceDIte]
    exact lt_of_le_of_lt (cellOf_dist_le L hpJ hex.choose_spec.1 hex.choose_spec.2.symm) hL_lt

/-! ### Part 1 master theorem -/

theorem thin_seam_part1 :
    let sus (S : Set ℂ) := ∀ A : Set (Set ℂ),
      (∀ C ∈ A, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton) →
      (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable
    ∃ A B C : Set ℂ, IsCompact A ∧ IsCompact B ∧ C ⊆ A ∪ B ∧ closure C = A ∪ B ∧
      IsConnected C ∧ IsGδ C ∧ (C \ A).Nonempty ∧ (C \ B).Nonempty ∧
      let J := A ∩ B
      (C ∩ J).Countable ∧ (C ∩ J).Infinite ∧ ¬J.Countable ∧
      IsTotallyDisconnected ((C ∩ A) ∪ J) ∧ IsTotallyDisconnected ((C ∩ B) ∪ J) ∧
      (∀ d : ℝ, 1/3 < d → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        ∃ U : Finset ℂ, (U.card:ℝ) ≤ r^(-d) ∧ ∀ x ∈ J, ∃ z ∈ U, dist x z < r) ∧
      ¬sus (A ∪ B) := by
  refine ⟨A_plan, B_plan, C_plan, isCompact_A_plan, isCompact_B_plan, C_plan_sub_AB,
    closure_C_plan, isConnected_C_plan, isGδ_C_plan, C_diff_A_plan_nonempty,
    C_diff_B_plan_nonempty, C_inter_J_plan_countable, C_inter_J_plan_infinite,
    not_countable_J_plan, isTotallyDisconnected_CA_J_plan, isTotallyDisconnected_CB_J_plan,
    box_dim_J_plan, not_sus_AB_plan⟩

end

end BrownianBuriedPointsThinSeam

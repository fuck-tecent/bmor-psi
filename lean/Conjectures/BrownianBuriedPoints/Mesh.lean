import Mathlib

namespace BrownianBuriedPointsMeshAux

noncomputable section

open Set Filter Topology Metric
open scoped Classical

/-! ### Finite ball covers, profiles, and neighborhoods -/

private lemma exists_fin_ball_cover {S : Set ℂ} (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℕ) (c : Fin M → ℂ), S ⊆ ⋃ t : Fin M, Metric.ball (c t) r := by
  have hcov : S ⊆ ⋃ x ∈ S, Metric.ball x r := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self hr)
  obtain ⟨t, _, ht_fin, ht_cov⟩ :=
    hS.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov
  let ft : Finset ℂ := ht_fin.toFinset
  let e : ft ≃ Fin (Fintype.card ft) := Fintype.equivFin ft
  refine ⟨Fintype.card ft, fun i => (e.symm i).1, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
  refine mem_iUnion.mpr ⟨e ⟨y, ht_fin.mem_toFinset.mpr hy⟩, ?_⟩
  simpa using hxy

private def prof {M : ℕ} (c : Fin M → ℂ) (r : ℝ) (E : Set ℂ) : Finset (Fin M) :=
  Finset.univ.filter (fun t => (E ∩ Metric.ball (c t) r).Nonempty)

private def nbhd {M : ℕ} (c : Fin M → ℂ) (r : ℝ) (p : Finset (Fin M)) : Set ℂ :=
  ⋃ t ∈ p, Metric.closedBall (c t) r

private lemma isClosed_nbhd {M : ℕ} (c : Fin M → ℂ) (r : ℝ) (p : Finset (Fin M)) :
    IsClosed (nbhd c r p) :=
  p.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall

private lemma subset_nbhd_prof {S : Set ℂ} {M : ℕ} {c : Fin M → ℂ} {r : ℝ}
    (hcov : S ⊆ ⋃ t : Fin M, Metric.ball (c t) r) {E : Set ℂ} (hE : E ⊆ S) :
    E ⊆ nbhd c r (prof c r E) := by
  intro x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hcov (hE hx))
  refine mem_biUnion ?_ (Metric.ball_subset_closedBall ht)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨x, hx, ht⟩⟩

private lemma exists_near_of_mem_nbhd {M : ℕ} {c : Fin M → ℂ} {r : ℝ} {E : Set ℂ} {z : ℂ}
    (hz : z ∈ nbhd c r (prof c r E)) :
    ∃ y ∈ E, dist z y < 2 * r := by
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
  obtain ⟨y, hyE, hyt⟩ := (Finset.mem_filter.mp ht).2
  refine ⟨y, hyE, ?_⟩
  have h1 : dist z (c t) ≤ r := Metric.mem_closedBall.mp hzt
  have h2 : dist y (c t) < r := Metric.mem_ball.mp hyt
  calc
    dist z y ≤ dist z (c t) + dist (c t) y := dist_triangle z (c t) y
    _ = dist z (c t) + dist y (c t) := by rw [dist_comm (c t) y]
    _ < r + r := by linarith
    _ = 2 * r := by ring

private lemma disjoint_nbhd_of_sep {M : ℕ} {c : Fin M → ℂ} {r d : ℝ} (hrd : 4 * r ≤ d)
    {E₁ E₂ : Set ℂ} (hsep : ∀ x ∈ E₁, ∀ y ∈ E₂, d ≤ dist x y) :
    Disjoint (nbhd c r (prof c r E₁)) (nbhd c r (prof c r E₂)) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  obtain ⟨x, hx, hzx⟩ := exists_near_of_mem_nbhd hz₁
  obtain ⟨y, hy, hzy⟩ := exists_near_of_mem_nbhd hz₂
  have hxy : dist x y < 4 * r := by
    calc
      dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm x z]
      _ < 2 * r + 2 * r := by linarith
      _ = 4 * r := by ring
  linarith [hsep x hx y hy]

/-! ### Quantitative averaging step to split a dense bucket into two separated profiles -/

private lemma exists_two_big_profiles
    {m M : ℕ} (hm : 1 ≤ m) {C : Fin m → Set ℂ}
    {c : Fin M → ℂ} {r d α : ℝ} (hα : 0 < α) (hrd : 4 * r ≤ d)
    {B : Finset (Fin m)} (hB : α * (m : ℝ) ≤ (B.card : ℝ))
    {k : ℕ} (hk_bound : 2 / α ^ 2 ≤ (2 : ℝ) ^ k)
    (hA : 2 ^ k * (Finset.univ.filter (fun p : Fin m × Fin m =>
      ∃ x ∈ C p.1, ∃ y ∈ C p.2, dist x y < d)).card ≤ m ^ 2) :
    ∃ p₀ p₁ : Finset (Fin M),
      (α / (4 * (2 : ℝ) ^ M)) * (m : ℝ) ≤
        ((B.filter (fun i => prof c r (C i) = p₀)).card : ℝ) ∧
      (α / (4 * (2 : ℝ) ^ M)) * (m : ℝ) ≤
        ((B.filter (fun i => prof c r (C i) = p₁)).card : ℝ) ∧
      Disjoint (nbhd c r p₀) (nbhd c r p₁) := by
  classical
  let P : ℝ := (2 : ℝ) ^ M
  have hP_pos : (0 : ℝ) < P := by positivity
  have hcard_univ : ((Finset.univ : Finset (Finset (Fin M))).card : ℝ) = P := by
    simp [P]
  let thresh : ℝ := (α / (4 * P)) * (m : ℝ)
  let Big : Finset (Finset (Fin M)) :=
    Finset.univ.filter (fun p => thresh ≤ ((B.filter (fun i => prof c r (C i) = p)).card : ℝ))
  let Small : Finset (Finset (Fin M)) :=
    Finset.univ.filter (fun p => ((B.filter (fun i => prof c r (C i) = p)).card : ℝ) < thresh)
  let B_big : Finset (Fin m) := B.filter (fun i => prof c r (C i) ∈ Big)
  let B_small : Finset (Fin m) := B.filter (fun i => prof c r (C i) ∉ Big)
  have hB_split : B_big.card + B_small.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (p := fun i => prof c r (C i) ∈ Big)
  have hB_small_eq :
      B_small.card = ∑ p ∈ Small, (B.filter (fun i => prof c r (C i) = p)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i => prof c r (C i))
      (s := B_small) (t := Small) (fun i hi => by
        have hnot : prof c r (C i) ∉ Big := (Finset.mem_filter.mp hi).2
        have hlt : ((B.filter (fun j => prof c r (C j) = prof c r (C i))).card : ℝ) < thresh := by
          by_contra hge
          push Not at hge
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    ext i
    simp only [B_small, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hiB, _⟩, rfl⟩
      exact ⟨hiB, rfl⟩
    · rintro ⟨hiB, rfl⟩
      refine ⟨⟨hiB, ?_⟩, rfl⟩
      intro hmem
      have hge := (Finset.mem_filter.mp hmem).2
      have hlt := (Finset.mem_filter.mp hp).2
      linarith
  have hB_small_le : (B_small.card : ℝ) ≤ (α / 4) * (m : ℝ) := by
    rw [hB_small_eq, Nat.cast_sum]
    calc
      ∑ p ∈ Small, ((B.filter (fun i => prof c r (C i) = p)).card : ℝ)
          ≤ ∑ _p ∈ Small, thresh := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact le_of_lt (Finset.mem_filter.mp hp).2
      _ = (Small.card : ℝ) * thresh := by simp
      _ ≤ P * thresh := by
            have hSc : (Small.card : ℝ) ≤ P := by
              rw [← hcard_univ]
              exact_mod_cast Finset.card_le_univ Small
            have hth : 0 ≤ thresh := by positivity
            exact mul_le_mul_of_nonneg_right hSc hth
      _ = (α / 4) * (m : ℝ) := by
            dsimp [thresh]
            field_simp [hP_pos.ne']
  have hB_big_ge : (3 / 4 : ℝ) * α * (m : ℝ) ≤ (B_big.card : ℝ) := by
    have hsplitR : (B_big.card : ℝ) + (B_small.card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast hB_split
    linarith
  let A : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => ∃ x ∈ C p.1, ∃ y ∈ C p.2, dist x y < d)
  have hA_real : (A.card : ℝ) ≤ (1 / 2 : ℝ) * α ^ 2 * (m : ℝ) ^ 2 := by
    have hA_r : (2 : ℝ) ^ k * (A.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hA
    have h1 : (2 / α ^ 2) * (A.card : ℝ) ≤ (m : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hk_bound (Nat.cast_nonneg _)) hA_r
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    nlinarith [div_mul_cancel₀ (2 : ℝ) hα2.ne']
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hB_sq : (A.card : ℝ) < ((B_big ×ˢ B_big).card : ℝ) := by
    have hprod : ((B_big ×ˢ B_big).card : ℝ) = (B_big.card : ℝ) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, sq]
    rw [hprod]
    have hsq_ge : ((3 / 4 : ℝ) * α * (m : ℝ)) ^ 2 ≤ (B_big.card : ℝ) ^ 2 := by
      nlinarith [hB_big_ge, mul_nonneg (by positivity : (0 : ℝ) ≤ (3 / 4) * α) hm_pos.le]
    have hpos_am : 0 < α ^ 2 * (m : ℝ) ^ 2 := by positivity
    nlinarith
  have hcard_lt : A.card < (B_big ×ˢ B_big).card := by exact_mod_cast hB_sq
  have hnot_sub : ¬ (B_big ×ˢ B_big ⊆ A) := fun hsub =>
    not_le_of_gt hcard_lt (Finset.card_le_card hsub)
  obtain ⟨q, hq_prod, hq_notA⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_product.mp hq_prod
  have hsep : ∀ x ∈ C q.1, ∀ y ∈ C q.2, d ≤ dist x y := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    exact hq_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨x, hx, y, hy, hlt⟩⟩)
  refine ⟨prof c r (C q.1), prof c r (C q.2), ?_, ?_, disjoint_nbhd_of_sep hrd hsep⟩
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).2).2
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).2).2

/-! ### Elementary infinite pigeonhole and numeric helpers -/

private lemma exists_infinite_fiber_of_finite {β : Type*} [Finite β]
    {T : Set ℕ} (hT : T.Infinite) (f : ℕ → β) :
    ∃ b : β, (T ∩ f ⁻¹' {b}).Infinite := by
  by_contra h
  push Not at h
  have hfin : (⋃ b : β, (T ∩ f ⁻¹' {b})).Finite := Set.finite_iUnion h
  have hsub : T ⊆ ⋃ b : β, (T ∩ f ⁻¹' {b}) := fun n hn =>
    mem_iUnion.mpr ⟨f n, hn, rfl⟩
  exact hT (hfin.subset hsub)

private lemma infinite_inter_Ici {T : Set ℕ} (hT : T.Infinite) (k : ℕ) :
    (T ∩ Set.Ici k).Infinite := by
  intro hfin
  have hfin1 : (T ∩ Set.Iio k).Finite := (Set.finite_lt_nat k).subset Set.inter_subset_right
  have hsub : T ⊆ (T ∩ Set.Iio k) ∪ (T ∩ Set.Ici k) := by
    intro n hn
    by_cases hnk : n < k
    · exact Or.inl ⟨hn, hnk⟩
    · exact Or.inr ⟨hn, le_of_not_gt hnk⟩
  exact hT ((hfin1.union hfin).subset hsub)

private lemma exists_pow_two_ge (x : ℝ) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ x ≤ (2 : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨max k₀ n, le_max_left _ _, ?_⟩
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (max k₀ n) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right k₀ n)
  linarith

/-! ### Recursive construction of the binary Cantor tree of profiles -/

private structure StepData (S : Set ℂ) (δ : ℕ → ℝ) where
  k : ℕ
  hk_pos : 1 ≤ k
  M : ℕ
  c : Fin M → ℂ
  hcov : S ⊆ ⋃ t : Fin M, Metric.ball (c t) (δ k / 4)
  choice : List Bool → Finset (Fin M)

private structure LevelData (S : Set ℂ) (δ : ℕ → ℝ)
    (m : ℕ → ℕ) (C : ∀ N, Fin (m N) → Set ℂ) (j : ℕ) where
  T : Set ℕ
  hT_inf : T.Infinite
  hT_pos : ∀ N ∈ T, 1 ≤ N
  α : ℝ
  hα_pos : 0 < α
  steps : List (StepData S δ)
  hsteps_len : steps.length = j
  hsteps_k : ∀ (l : ℕ) (hl : l < j), l ≤ (steps[l]'(by omega)).k
  hsteps_disj : ∀ (l : ℕ) (hl : l < j) (w : List Bool), w.length = l →
    let s := steps[l]'(by omega)
    Disjoint (nbhd s.c (δ s.k / 4) (s.choice (w ++ [false])))
             (nbhd s.c (δ s.k / 4) (s.choice (w ++ [true])))
  B : List Bool → (N : ℕ) → Finset (Fin (m N))
  hB_card : ∀ N ∈ T, ∀ w : List Bool, w.length = j → α * (m N : ℝ) ≤ ((B w N).card : ℝ)
  hB_prof : ∀ N ∈ T, ∀ w : List Bool, w.length = j → ∀ i ∈ B w N,
    ∀ (l : ℕ) (hl : l < j),
      let s := steps[l]'(by omega)
      prof s.c (δ s.k / 4) (C N i) = s.choice (w.take (l + 1))

private def levelZero {S : Set ℂ} {δ : ℕ → ℝ}
    {m : ℕ → ℕ} {C : ∀ N, Fin (m N) → Set ℂ} :
    LevelData S δ m C 0 where
  T := Set.Ici 1
  hT_inf := Set.Ici_infinite 1
  hT_pos := fun _ hN => hN
  α := 1
  hα_pos := zero_lt_one
  steps := []
  hsteps_len := rfl
  hsteps_k := fun _ hl => (Nat.not_lt_zero _ hl).elim
  hsteps_disj := fun _ hl => (Nat.not_lt_zero _ hl).elim
  B := fun _ _ => Finset.univ
  hB_card := fun _ _ _ _ => by simp
  hB_prof := fun _ _ _ _ _ _ _ hl => (Nat.not_lt_zero _ hl).elim

private def levelNext {S : Set ℂ} (hS : IsCompact S)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k)
    {m : ℕ → ℕ} (hm_ge : ∀ N, 1 ≤ N → N ≤ m N)
    {C : ∀ N, Fin (m N) → Set ℂ}
    (hA_bound : ∀ N, 1 ≤ N → ∀ k, 1 ≤ k → k ≤ N →
      2 ^ k * (Finset.univ.filter (fun p : Fin (m N) × Fin (m N) =>
        ∃ x ∈ C N p.1, ∃ y ∈ C N p.2, dist x y < δ k)).card ≤ (m N) ^ 2)
    {j : ℕ} (d : LevelData S δ m C j) :
    LevelData S δ m C (j + 1) := by
  classical
  have hk_ex := exists_pow_two_ge (2 / d.α ^ 2) (max 1 j)
  let k : ℕ := hk_ex.choose
  have hk_ge : max 1 j ≤ k := hk_ex.choose_spec.1
  have hk_pow : 2 / d.α ^ 2 ≤ (2 : ℝ) ^ k := hk_ex.choose_spec.2
  have hk_pos : 1 ≤ k := le_trans (le_max_left 1 j) hk_ge
  have hk_j : j ≤ k := le_trans (le_max_right 1 j) hk_ge
  have hr_pos : 0 < δ k / 4 := by linarith [hδ_pos k]
  have hcov_ex := exists_fin_ball_cover hS hr_pos
  let M : ℕ := hcov_ex.choose
  let c : Fin M → ℂ := hcov_ex.choose_spec.choose
  have hcov : S ⊆ ⋃ t : Fin M, Metric.ball (c t) (δ k / 4) := hcov_ex.choose_spec.choose_spec
  let α' : ℝ := d.α / (4 * (2 : ℝ) ^ M)
  have hα'_pos : 0 < α' := by
    have h1 := d.hα_pos
    positivity
  let T' : Set ℕ := d.T ∩ Set.Ici k
  have hT'_inf : T'.Infinite := infinite_inter_Ici d.hT_inf k
  -- For each N ∈ T' and w : Fin j → Bool, pick two big disjoint profiles
  have hpick : ∀ N : ℕ, N ∈ T' → ∀ v : Fin j → Bool,
      ∃ p : Finset (Fin M) × Finset (Fin M),
        α' * (m N : ℝ) ≤
          (((d.B (List.ofFn v) N).filter (fun i => prof c (δ k / 4) (C N i) = p.1)).card : ℝ) ∧
        α' * (m N : ℝ) ≤
          (((d.B (List.ofFn v) N).filter (fun i => prof c (δ k / 4) (C N i) = p.2)).card : ℝ) ∧
        Disjoint (nbhd c (δ k / 4) p.1) (nbhd c (δ k / 4) p.2) := by
    intro N hN v
    have hNT : N ∈ d.T := hN.1
    have hNk : k ≤ N := hN.2
    have hN1 : 1 ≤ N := d.hT_pos N hNT
    have hm1 : 1 ≤ m N := le_trans hN1 (hm_ge N hN1)
    have hBcard : d.α * (m N : ℝ) ≤ ((d.B (List.ofFn v) N).card : ℝ) :=
      d.hB_card N hNT (List.ofFn v) (List.length_ofFn)
    obtain ⟨p₀, p₁, hp₀, hp₁, hdisj⟩ :=
      exists_two_big_profiles hm1 d.hα_pos (by linarith : 4 * (δ k / 4) ≤ δ k)
        hBcard hk_pow (hA_bound N hN1 k hk_pos hNk)
    exact ⟨(p₀, p₁), hp₀, hp₁, hdisj⟩
  let Φ : ℕ → (Fin j → Bool) → Finset (Fin M) × Finset (Fin M) := fun N v =>
    if hN : N ∈ T' then (hpick N hN v).choose else (∅, ∅)
  have hfib_ex := exists_infinite_fiber_of_finite hT'_inf Φ
  let φ : (Fin j → Bool) → Finset (Fin M) × Finset (Fin M) := hfib_ex.choose
  let T_next : Set ℕ := T' ∩ Φ ⁻¹' {φ}
  have hT_next_inf : T_next.Infinite := hfib_ex.choose_spec
  have hφ_spec : ∀ N ∈ T_next, ∀ v : Fin j → Bool,
      α' * (m N : ℝ) ≤
        (((d.B (List.ofFn v) N).filter (fun i => prof c (δ k / 4) (C N i) = (φ v).1)).card : ℝ) ∧
      α' * (m N : ℝ) ≤
        (((d.B (List.ofFn v) N).filter (fun i => prof c (δ k / 4) (C N i) = (φ v).2)).card : ℝ) ∧
      Disjoint (nbhd c (δ k / 4) (φ v).1) (nbhd c (δ k / 4) (φ v).2) := by
    intro N hN v
    have hNT' : N ∈ T' := hN.1
    have hEq : Φ N = φ := hN.2
    have hval : (hpick N hNT' v).choose = φ v := by
      have := congrFun hEq v
      simpa [Φ, hNT'] using this
    rw [← hval]
    exact (hpick N hNT' v).choose_spec
  let choice_fn : List Bool → Finset (Fin M) := fun w =>
    if hw : w.length = j + 1 then
      let v : Fin j → Bool := fun idx => w[idx.1]'(by omega)
      if w[j]'(by omega) = false then (φ v).1 else (φ v).2
    else ∅
  let s_new : StepData S δ :=
    { k := k
      hk_pos := hk_pos
      M := M
      c := c
      hcov := hcov
      choice := choice_fn }
  refine
    { T := T_next
      hT_inf := hT_next_inf
      hT_pos := fun N hN => d.hT_pos N hN.1.1
      α := α'
      hα_pos := hα'_pos
      steps := d.steps ++ [s_new]
      hsteps_len := by simp [d.hsteps_len]
      hsteps_k := ?_
      hsteps_disj := ?_
      B := fun w N =>
        (d.B (w.take j) N).filter (fun i => prof c (δ k / 4) (C N i) = choice_fn w)
      hB_card := ?_
      hB_prof := ?_ }
  · intro l hl
    by_cases hlj : l < j
    · have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]; omega) =
          d.steps[l]'(by rw [d.hsteps_len]; exact hlj) :=
        List.getElem_append_left (by rw [d.hsteps_len]; exact hlj)
      rw [hget]
      exact d.hsteps_k l hlj
    · have hle : l = j := by omega
      subst hle
      have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]) = s_new := by
        simp [d.hsteps_len]
      rw [hget]
      exact hk_j
  · intro l hl w hw
    by_cases hlj : l < j
    · have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]; omega) =
          d.steps[l]'(by rw [d.hsteps_len]; exact hlj) :=
        List.getElem_append_left (by rw [d.hsteps_len]; exact hlj)
      dsimp only
      rw [hget]
      exact d.hsteps_disj l hlj w hw
    · have hle : l = j := by omega
      subst hle
      have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]) = s_new := by
        simp [d.hsteps_len]
      dsimp only
      rw [hget]
      obtain ⟨N₀, hN₀⟩ := hT_next_inf.nonempty
      let v : Fin l → Bool := fun idx => w[idx.1]'(by omega)
      have hlenF : (w ++ [false]).length = l + 1 := by simp [hw]
      have hlenT : (w ++ [true]).length = l + 1 := by simp [hw]
      have hchF : s_new.choice (w ++ [false]) = (φ v).1 := by
        dsimp only [s_new, choice_fn]
        simp only [hlenF, ↓reduceDIte]
        have hlast : (w ++ [false])[l]'(by omega) = false := by simp [hw]
        have hv : (fun idx : Fin l => (w ++ [false])[idx.1]'(by omega)) = v := by
          ext idx
          exact List.getElem_append_left (by omega)
        rw [hlast, hv]
        simp
      have hchT : s_new.choice (w ++ [true]) = (φ v).2 := by
        dsimp only [s_new, choice_fn]
        simp only [hlenT, ↓reduceDIte]
        have hlast : (w ++ [true])[l]'(by omega) = true := by simp [hw]
        have hv : (fun idx : Fin l => (w ++ [true])[idx.1]'(by omega)) = v := by
          ext idx
          exact List.getElem_append_left (by omega)
        rw [hlast, hv]
        simp
      rw [hchF, hchT]
      exact (hφ_spec N₀ hN₀ v).2.2
  · intro N hN w hw
    let v : Fin j → Bool := fun idx => w[idx.1]'(by omega)
    have htake : w.take j = List.ofFn v := by
      apply List.ext_getElem
      · simp [hw]
      · intro idx h1 h2
        simp [v]
    rw [htake]
    have hch : choice_fn w = if w[j]'(by omega) = false then (φ v).1 else (φ v).2 := by
      dsimp only [choice_fn]
      simp only [hw, ↓reduceDIte]
      rfl
    rw [hch]
    split_ifs
    · exact (hφ_spec N hN v).1
    · exact (hφ_spec N hN v).2.1
  · intro N hN w hw i hi l hl
    obtain ⟨hi_prev, hi_curr⟩ := Finset.mem_filter.mp hi
    by_cases hlj : l < j
    · have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]; omega) =
          d.steps[l]'(by rw [d.hsteps_len]; exact hlj) :=
        List.getElem_append_left (by rw [d.hsteps_len]; exact hlj)
      dsimp only
      rw [hget]
      have hlen_take : (w.take j).length = j := by simp [hw]
      have htake_take : (w.take j).take (l + 1) = w.take (l + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← htake_take]
      exact d.hB_prof N hN.1.1 (w.take j) hlen_take i hi_prev l hlj
    · have hle : l = j := by omega
      subst hle
      have hget : (d.steps ++ [s_new])[l]'(by simp [d.hsteps_len]) = s_new := by
        simp [d.hsteps_len]
      dsimp only
      rw [hget]
      have htake_all : w.take (l + 1) = w := List.take_of_length_le (by omega)
      rw [htake_all]
      exact hi_curr

/-! ### Initial segment helper for infinite binary sequences -/

private def pref (ω : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => ω i)

private lemma pref_length (ω : ℕ → Bool) (n : ℕ) : (pref ω n).length = n := by
  simp [pref]

private lemma pref_take (ω : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (pref ω n).take m = pref ω m := by
  apply List.ext_getElem
  · simp [pref, hmn]
  · intro i h1 h2
    simp [pref]

private lemma pref_succ (ω : ℕ → Bool) (n : ℕ) :
    pref ω (n + 1) = pref ω n ++ [ω n] := by
  apply List.ext_getElem
  · simp [pref]
  · intro i h1 h2
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simp [pref]; exact hin)]
      simp only [pref, List.getElem_ofFn]
    · have hie : i = n := by
        simp [pref] at h1
        omega
      subst hie
      rw [List.getElem_append_right (by simp [pref])]
      simp only [pref, List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]

/-! ### Uncountability of `ℕ → Bool` (direct Cantor diagonalization) -/

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  have := h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hnn : f n n = g n := congrFun hn n
  dsimp only [g] at hnn
  cases hval : f n n <;> simp [hval] at hnn

/-! ### Main proof -/

theorem mesh_main :
    let sus (S : Set ℂ) := ∀ A : Set (Set ℂ),
      (∀ C ∈ A, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton) →
      (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable
    ∀ S : Set ℂ, IsCompact S → ∀ a b u v : ℝ, a < b → u < v →
    let cross (C : Set ℂ) := IsCompact C ∧ IsConnected C ∧ C ⊆ S ∧
      (∀ z ∈ C, z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc u v) ∧
      (∃ z ∈ C, z.re = a) ∧ (∃ z ∈ C, z.re = b)
    ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Antitone δ → Filter.Tendsto δ Filter.atTop (nhds 0) →
    (∀ N : ℕ, 1 ≤ N → ∃ m : ℕ, N ≤ m ∧ ∃ C : Fin m → Set ℂ,
      (∀ i, cross (C i)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
      let A := Finset.univ.filter (fun p : Fin m × Fin m =>
        ∃ x ∈ C p.1, ∃ y ∈ C p.2, dist x y < δ k)
      2 ^ k * A.card ≤ m ^ 2) → ¬sus S := by
  classical
  intro sus S hS a b u v hab huv cross δ hδ_pos hδ_anti hδ_tend hN hsus
  -- Extract canonical witness families for every N ≥ 1 (dummy for N = 0)
  let m : ℕ → ℕ := fun N => if h : 1 ≤ N then (hN N h).choose else 0
  have hm_ge : ∀ N, 1 ≤ N → N ≤ m N := fun N h => by
    dsimp only [m]
    simp only [h, ↓reduceDIte]
    exact (hN N h).choose_spec.1
  let C : ∀ N, Fin (m N) → Set ℂ := fun N =>
    if h : 1 ≤ N then
      fun i => (hN N h).choose_spec.2.choose (Fin.cast (by simp [m, h]) i)
    else fun i => Fin.elim0 (Fin.cast (by simp [m, h]) i)
  have hC_cross : ∀ N, 1 ≤ N → ∀ i, cross (C N i) := by
    intro N h i
    dsimp only [C]
    simp only [h, ↓reduceDIte]
    exact (hN N h).choose_spec.2.choose_spec.1 _
  have hA_bound : ∀ N, 1 ≤ N → ∀ k, 1 ≤ k → k ≤ N →
      2 ^ k * (Finset.univ.filter (fun p : Fin (m N) × Fin (m N) =>
        ∃ x ∈ C N p.1, ∃ y ∈ C N p.2, dist x y < δ k)).card ≤ (m N) ^ 2 := by
    intro N h k hk1 hkN
    have hraw := (hN N h).choose_spec.2.choose_spec.2.2 k hk1 hkN
    have hm_eq : m N = (hN N h).choose := by simp [m, h]
    let e : Fin (m N) ≃ Fin (hN N h).choose := finCongr hm_eq
    have hcard_eq :
        (Finset.univ.filter (fun p : Fin (m N) × Fin (m N) =>
          ∃ x ∈ C N p.1, ∃ y ∈ C N p.2, dist x y < δ k)).card =
        (Finset.univ.filter (fun p : Fin (hN N h).choose × Fin (hN N h).choose =>
          ∃ x ∈ (hN N h).choose_spec.2.choose p.1,
          ∃ y ∈ (hN N h).choose_spec.2.choose p.2, dist x y < δ k)).card := by
      refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hp).2
        refine ⟨x, ?_, y, ?_, hxy⟩
        · simpa [C, h, e] using hx
        · simpa [C, h, e] using hy
      · intro p₁ _ p₂ _ hp
        exact Prod.ext (e.injective (congrArg Prod.fst hp)) (e.injective (congrArg Prod.snd hp))
      · intro q hq
        refine ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hq).2
        refine ⟨x, ?_, y, ?_, hxy⟩
        · simpa [C, h, e] using hx
        · simpa [C, h, e] using hy
    rw [hcard_eq, hm_eq]
    exact hraw
  -- Build the infinite sequence of LevelData
  let state : (j : ℕ) → LevelData S δ m C j :=
    Nat.rec levelZero (fun _ d => levelNext hS hδ_pos hm_ge hA_bound d)
  -- Show that step l is independent of level n > l
  have hsteps_stable : ∀ (n l : ℕ) (hl : l < n),
      (state n).steps[l]'(by rw [(state n).hsteps_len]; exact hl) =
      (state (l + 1)).steps[l]'(by rw [(state (l + 1)).hsteps_len]; omega) := by
    intro n
    induction n with
    | zero => intro l hl; exact (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro l hl
      by_cases hln : l < n
      · have happend : (state (n + 1)).steps[l]'(by rw [(state (n + 1)).hsteps_len]; exact hl) =
            (state n).steps[l]'(by rw [(state n).hsteps_len]; exact hln) := by
          change ((state n).steps ++ [_])[l]'(by simp [(state n).hsteps_len]; omega) = _
          exact List.getElem_append_left (by rw [(state n).hsteps_len]; exact hln)
        rw [happend]
        exact ih l hln
      · have hle : l = n := by omega
        subst hle
        rfl
  let stepSeq : ℕ → StepData S δ := fun l =>
    (state (l + 1)).steps[l]'(by rw [(state (l + 1)).hsteps_len]; omega)
  have hstep_k : ∀ l : ℕ, l ≤ (stepSeq l).k := fun l =>
    (state (l + 1)).hsteps_k l (Nat.lt_succ_self l)
  have hstep_disj : ∀ (l : ℕ) (w : List Bool), w.length = l →
      Disjoint
        (nbhd (stepSeq l).c (δ (stepSeq l).k / 4) ((stepSeq l).choice (w ++ [false])))
        (nbhd (stepSeq l).c (δ (stepSeq l).k / 4) ((stepSeq l).choice (w ++ [true]))) := fun l w hw =>
    (state (l + 1)).hsteps_disj l (Nat.lt_succ_self l) w hw
  -- Define F_n(ω) and limit set L(ω)
  let F : (ℕ → Bool) → ℕ → Set ℂ := fun ω n =>
    S ∩ ⋂ (l : ℕ) (_ : l < n),
      nbhd (stepSeq l).c (δ (stepSeq l).k / 4) ((stepSeq l).choice (pref ω (l + 1)))
  let L : (ℕ → Bool) → Set ℂ := fun ω =>
    S ∩ ⋂ (l : ℕ),
      nbhd (stepSeq l).c (δ (stepSeq l).k / 4) ((stepSeq l).choice (pref ω (l + 1)))
  have hL_eq_iInter : ∀ ω, L ω = ⋂ n : ℕ, F ω n := by
    intro ω
    ext z
    simp only [L, F, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hzS, hz⟩ n
      exact ⟨hzS, fun l _ => hz l⟩
    · intro hz
      exact ⟨(hz 0).1, fun l => (hz (l + 1)).2 l (Nat.lt_succ_self l)⟩
  have hF_anti : ∀ ω, Antitone (F ω) := by
    intro ω n₁ n₂ hle z hz
    refine ⟨hz.1, mem_iInter₂.mpr fun l hl => ?_⟩
    exact mem_iInter₂.mp hz.2 l (lt_of_lt_of_le hl hle)
  have hF_closed : ∀ ω n, IsClosed (F ω n) := by
    intro ω n
    refine hS.isClosed.inter (isClosed_iInter fun l => isClosed_iInter fun _ => ?_)
    exact isClosed_nbhd _ _ _
  have hF_compact : ∀ ω n, IsCompact (F ω n) := fun ω n =>
    hS.of_isClosed_subset (hF_closed ω n) Set.inter_subset_left
  -- For every ω and n, there exists a crossing continuum matching all profiles < n
  have hexists_approx : ∀ (ω : ℕ → Bool) (n : ℕ),
      ∃ E : Set ℂ, cross E ∧
        ∀ l < n, prof (stepSeq l).c (δ (stepSeq l).k / 4) E =
          (stepSeq l).choice (pref ω (l + 1)) := by
    intro ω n
    obtain ⟨N, hNT⟩ := (state n).hT_inf.nonempty
    have hN1 : 1 ≤ N := (state n).hT_pos N hNT
    have hm1 : 1 ≤ m N := le_trans hN1 (hm_ge N hN1)
    have hcard_ge := (state n).hB_card N hNT (pref ω n) (pref_length ω n)
    have hpos_card : (0 : ℝ) < (((state n).B (pref ω n) N).card : ℝ) := by
      have hm_pos : (0 : ℝ) < (m N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
      have hα_pos := (state n).hα_pos
      nlinarith
    have hnonempty : ((state n).B (pref ω n) N).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos_card)
    obtain ⟨i, hi⟩ := hnonempty
    refine ⟨C N i, hC_cross N hN1 i, fun l hl => ?_⟩
    have hprof := (state n).hB_prof N hNT (pref ω n) (pref_length ω n) i hi l hl
    have hst := hsteps_stable n l hl
    dsimp only at hprof
    rw [hst] at hprof
    rw [pref_take ω (by omega)] at hprof
    exact hprof
  have happrox_sub_F : ∀ (ω : ℕ → Bool) (n : ℕ) (E : Set ℂ),
      cross E →
      (∀ l < n, prof (stepSeq l).c (δ (stepSeq l).k / 4) E =
        (stepSeq l).choice (pref ω (l + 1))) →
      E ⊆ F ω n := by
    intro ω n E hE hprof
    refine Set.subset_inter hE.2.2.1 (Set.subset_iInter₂ fun l hl => ?_)
    rw [← hprof l hl]
    exact subset_nbhd_prof (stepSeq l).hcov hE.2.2.1
  -- Properties of L ω
  have hL_props : ∀ ω : ℕ → Bool,
      L ω ⊆ S ∧ IsCompact (L ω) ∧ IsConnected (L ω) ∧ ¬(L ω).Subsingleton := by
    intro ω
    have hL_sub : L ω ⊆ S := Set.inter_subset_left
    have hL_closed : IsClosed (L ω) :=
      hS.isClosed.inter (isClosed_iInter fun l => isClosed_nbhd _ _ _)
    have hL_comp : IsCompact (L ω) := hS.of_isClosed_subset hL_closed hL_sub
    -- Nonempty intersections with {z | z.re = a} and {z | z.re = b}
    have hhit_re : ∀ x : ℝ, (∀ n, (F ω n ∩ {z : ℂ | z.re = x}).Nonempty) →
        (L ω ∩ {z : ℂ | z.re = x}).Nonempty := by
      intro x hne
      have heq : L ω ∩ {z : ℂ | z.re = x} = ⋂ n : ℕ, (F ω n ∩ {z : ℂ | z.re = x}) := by
        rw [hL_eq_iInter, Set.iInter_inter]
      rw [heq]
      have hclx : IsClosed {z : ℂ | z.re = x} :=
        isClosed_eq Complex.continuous_re continuous_const
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => F ω n ∩ {z : ℂ | z.re = x}) ?_ hne
        ((hF_compact ω 0).inter_right hclx) (fun n => (hF_closed ω n).inter hclx)
      intro n
      exact Set.inter_subset_inter_left _ (hF_anti ω (Nat.le_succ n))
    have hhit_a : (L ω ∩ {z : ℂ | z.re = a}).Nonempty := by
      refine hhit_re a fun n => ?_
      obtain ⟨E, hE, hprof⟩ := hexists_approx ω n
      obtain ⟨z, hzE, hza⟩ := hE.2.2.2.2.1
      exact ⟨z, happrox_sub_F ω n E hE hprof hzE, hza⟩
    have hhit_b : (L ω ∩ {z : ℂ | z.re = b}).Nonempty := by
      refine hhit_re b fun n => ?_
      obtain ⟨E, hE, hprof⟩ := hexists_approx ω n
      obtain ⟨z, hzE, hzb⟩ := hE.2.2.2.2.2
      exact ⟨z, happrox_sub_F ω n E hE hprof hzE, hzb⟩
    obtain ⟨za, hzaL, hza_re⟩ := hhit_a
    obtain ⟨zb, hzbL, hzb_re⟩ := hhit_b
    have hL_nonempty : (L ω).Nonempty := ⟨za, hzaL⟩
    have hL_notsub : ¬(L ω).Subsingleton := by
      intro hsub
      have hEq : za = zb := hsub hzaL hzbL
      have hre : za.re = zb.re := congrArg Complex.re hEq
      have ha : za.re = a := hza_re
      have hb : zb.re = b := hzb_re
      linarith
    -- Connectedness of L ω
    have hL_preconn : IsPreconnected (L ω) := by
      intro U V hU hV hLUV hLU hLV
      by_contra hUV_empty
      rw [Set.not_nonempty_iff_eq_empty] at hUV_empty
      let K₁ : Set ℂ := L ω ∩ Vᶜ
      let K₂ : Set ℂ := L ω ∩ Uᶜ
      have hK₁_cl : IsClosed K₁ := hL_closed.inter hV.isClosed_compl
      have hK₂_cl : IsClosed K₂ := hL_closed.inter hU.isClosed_compl
      have hK_disj : Disjoint K₁ K₂ := by
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
        rcases hLUV hz₁.1 with hzU | hzV
        · exact hz₂.2 hzU
        · exact hz₁.2 hzV
      obtain ⟨U', V', hU'_op, hV'_op, hK₁U', hK₂V', hUV'_disj⟩ :=
        normal_separation hK₁_cl hK₂_cl hK_disj
      have hL_sub_UV' : L ω ⊆ U' ∪ V' := by
        intro z hz
        by_cases hzV : z ∈ V
        · have hznotU : z ∉ U := fun hzU => by
            have : z ∈ L ω ∩ (U ∩ V) := ⟨hz, hzU, hzV⟩
            rw [hUV_empty] at this
            exact this
          exact Or.inr (hK₂V' ⟨hz, hznotU⟩)
        · exact Or.inl (hK₁U' ⟨hz, hzV⟩)
      -- By compactness of F ω n, some F ω n₀ ⊆ U' ∪ V'
      have hexists_n₀ : ∃ n₀ : ℕ, F ω n₀ ⊆ U' ∪ V' := by
        by_contra hall
        push Not at hall
        have hne : ∀ n, (F ω n ∩ (U' ∪ V')ᶜ).Nonempty := by
          intro n
          obtain ⟨z, hzF, hznot⟩ := Set.not_subset.mp (hall n)
          exact ⟨z, hzF, hznot⟩
        have hcl_compl : IsClosed (U' ∪ V')ᶜ := (hU'_op.union hV'_op).isClosed_compl
        have hne_inter :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
            (fun n => F ω n ∩ (U' ∪ V')ᶜ)
            (fun n => Set.inter_subset_inter_left _ (hF_anti ω (Nat.le_succ n)))
            hne ((hF_compact ω 0).inter_right hcl_compl)
            (fun n => (hF_closed ω n).inter hcl_compl)
        obtain ⟨z, hz⟩ := hne_inter
        have hzL : z ∈ L ω := by
          rw [hL_eq_iInter]
          exact mem_iInter.mpr fun n => (mem_iInter.mp hz n).1
        exact (mem_iInter.mp hz 0).2 (hL_sub_UV' hzL)
      obtain ⟨n₀, hn₀⟩ := hexists_n₀
      -- Pick z₁ ∈ L ω ∩ U' and z₂ ∈ L ω ∩ V'
      obtain ⟨z₁, hz₁L, hz₁U⟩ := hLU
      have hz₁notV : z₁ ∉ V := fun hz₁V => by
        have : z₁ ∈ L ω ∩ (U ∩ V) := ⟨hz₁L, hz₁U, hz₁V⟩
        rw [hUV_empty] at this
        exact this
      have hz₁U' : z₁ ∈ U' := hK₁U' ⟨hz₁L, hz₁notV⟩
      obtain ⟨z₂, hz₂L, hz₂V⟩ := hLV
      have hz₂notU : z₂ ∉ U := fun hz₂U => by
        have : z₂ ∈ L ω ∩ (U ∩ V) := ⟨hz₂L, hz₂U, hz₂V⟩
        rw [hUV_empty] at this
        exact this
      have hz₂V' : z₂ ∈ V' := hK₂V' ⟨hz₂L, hz₂notU⟩
      obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hU'_op z₁ hz₁U'
      obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hV'_op z₂ hz₂V'
      let ε := min ε₁ ε₂
      have hε : 0 < ε := lt_min hε₁ hε₂
      -- Choose l ≥ n₀ with δ (stepSeq l).k / 2 < ε
      have hev := (Metric.tendsto_atTop.mp hδ_tend) (2 * ε) (by linarith)
      obtain ⟨Nδ, hNδ⟩ := hev
      let l : ℕ := max n₀ Nδ
      have hδl_lt : 2 * (δ (stepSeq l).k / 4) < ε := by
        have h1 : δ (stepSeq l).k ≤ δ l := hδ_anti (hstep_k l)
        have h2 : δ l < 2 * ε := by
          have hd := hNδ l (le_max_right n₀ Nδ)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos l)] at hd
          exact hd
        linarith
      -- Take approximating continuum E at level l + 1
      obtain ⟨E, hE, hprof⟩ := hexists_approx ω (l + 1)
      have hE_sub : E ⊆ U' ∪ V' := by
        have h1 : E ⊆ F ω (l + 1) := happrox_sub_F ω (l + 1) E hE hprof
        have h2 : F ω (l + 1) ⊆ F ω n₀ := hF_anti ω (by omega)
        exact h1.trans (h2.trans hn₀)
      have hz₁_nbhd : z₁ ∈ nbhd (stepSeq l).c (δ (stepSeq l).k / 4)
          (prof (stepSeq l).c (δ (stepSeq l).k / 4) E) := by
        rw [hprof l (Nat.lt_succ_self l)]
        exact mem_iInter.mp hz₁L.2 l
      obtain ⟨y₁, hy₁E, hy₁_dist⟩ := exists_near_of_mem_nbhd hz₁_nbhd
      have hy₁U' : y₁ ∈ U' := hball₁ (by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le (lt_trans hy₁_dist hδl_lt) (min_le_left _ _))
      have hz₂_nbhd : z₂ ∈ nbhd (stepSeq l).c (δ (stepSeq l).k / 4)
          (prof (stepSeq l).c (δ (stepSeq l).k / 4) E) := by
        rw [hprof l (Nat.lt_succ_self l)]
        exact mem_iInter.mp hz₂L.2 l
      obtain ⟨y₂, hy₂E, hy₂_dist⟩ := exists_near_of_mem_nbhd hz₂_nbhd
      have hy₂V' : y₂ ∈ V' := hball₂ (by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le (lt_trans hy₂_dist hδl_lt) (min_le_right _ _))
      obtain ⟨y, _, hyU', hyV'⟩ := hE.2.1.2 U' V' hU'_op hV'_op hE_sub ⟨y₁, hy₁E, hy₁U'⟩ ⟨y₂, hy₂E, hy₂V'⟩
      exact Set.disjoint_left.mp hUV'_disj hyU' hyV'
    exact ⟨hL_sub, hL_comp, ⟨hL_nonempty, hL_preconn⟩, hL_notsub⟩
  -- Pairwise disjointness for distinct ω₁ ≠ ω₂
  have hL_disj : ∀ ω₁ ω₂ : ℕ → Bool, ω₁ ≠ ω₂ → Disjoint (L ω₁) (L ω₂) := by
    intro ω₁ ω₂ hne
    have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by
      by_contra h
      push Not at h
      exact hne (funext h)
    let l : ℕ := Nat.find hex
    have hl_ne : ω₁ l ≠ ω₂ l := Nat.find_spec hex
    have hl_eq : ∀ i < l, ω₁ i = ω₂ i := fun i hi =>
      not_not.mp (Nat.find_min hex hi)
    have hpref_eq : pref ω₁ l = pref ω₂ l := by
      apply List.ext_getElem
      · simp [pref]
      · intro i h1 h2
        simp only [pref, List.getElem_ofFn]
        exact hl_eq i (by simp [pref] at h1; exact h1)
    have hdisj_l := hstep_disj l (pref ω₁ l) (pref_length ω₁ l)
    have hsub₁ : L ω₁ ⊆ nbhd (stepSeq l).c (δ (stepSeq l).k / 4)
        ((stepSeq l).choice (pref ω₁ l ++ [ω₁ l])) := by
      intro z hz
      have h := mem_iInter.mp hz.2 l
      rwa [pref_succ] at h
    have hsub₂ : L ω₂ ⊆ nbhd (stepSeq l).c (δ (stepSeq l).k / 4)
        ((stepSeq l).choice (pref ω₁ l ++ [ω₂ l])) := by
      intro z hz
      have h := mem_iInter.mp hz.2 l
      rw [pref_succ, ← hpref_eq] at h
      exact h
    cases h1 : ω₁ l <;> cases h2 : ω₂ l
    · exact (hl_ne (h1.trans h2.symm)).elim
    · rw [h1] at hsub₁
      rw [h2] at hsub₂
      exact hdisj_l.mono hsub₁ hsub₂
    · rw [h1] at hsub₁
      rw [h2] at hsub₂
      exact hdisj_l.symm.mono hsub₁ hsub₂
    · exact (hl_ne (h1.trans h2.symm)).elim
  -- L is injective because each L ω is nonempty and distinct ones are disjoint
  have hL_inj : Function.Injective L := by
    intro ω₁ ω₂ hEq
    by_contra hne
    have hdisj := hL_disj ω₁ ω₂ hne
    rw [hEq] at hdisj
    obtain ⟨z, hz⟩ := (hL_props ω₂).2.2.1.1
    exact Set.disjoint_left.mp hdisj hz hz
  -- Contradict sus S
  have hrange_count : (Set.range L).Countable := by
    refine hsus (Set.range L) ?_ ?_
    · rintro _ ⟨ω, rfl⟩
      exact hL_props ω
    · rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ hne
      exact hL_disj ω₁ ω₂ (fun h => hne (congrArg L h))
  have : Countable (Set.range L) := hrange_count.to_subtype
  have hcount_bool : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun ω => (⟨L ω, ⟨ω, rfl⟩⟩ : Set.range L))
      (fun ω₁ ω₂ h => hL_inj (congrArg Subtype.val h))
  exact not_countable_nat_bool hcount_bool

end

end BrownianBuriedPointsMeshAux

theorem Conjectures.BrownianBuriedPoints.Mesh : (by
  classical
  exact
    let sus (S : Set ℂ) := ∀ A : Set (Set ℂ), (∀ C ∈ A, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton) → (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable
    ∀ S : Set ℂ, IsCompact S → ∀ a b u v : ℝ, a < b → u < v →
    let cross (C : Set ℂ) := IsCompact C ∧ IsConnected C ∧ C ⊆ S ∧
    (∀ z ∈ C, z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc u v) ∧ (∃ z ∈ C, z.re = a) ∧ (∃ z ∈ C, z.re = b)
    ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Antitone δ → Filter.Tendsto δ Filter.atTop (nhds 0) →
    (∀ N : ℕ, 1 ≤ N → ∃ m : ℕ, N ≤ m ∧ ∃ C : Fin m → Set ℂ,
    (∀ i, cross (C i)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
    let A := Finset.univ.filter (fun p : Fin m × Fin m => ∃ x ∈ C p.1, ∃ y ∈ C p.2, dist x y < δ k)
    2^k * A.card ≤ m^2) → ¬sus S) :=
  BrownianBuriedPointsMeshAux.mesh_main

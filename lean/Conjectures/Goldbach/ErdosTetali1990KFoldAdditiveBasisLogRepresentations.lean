import Mathlib
import Conjectures.Goldbach.ErdosTetali1990KFoldAdditiveBasisLogRepresentations.Prob

namespace ErdosTetali1990Aux

open scoped BigOperators
open Filter ErdosTetali1990Prob

/-!
Number-theoretic estimates, deterministic covering induction, and main assembly
for Erdős–Tetali (1990): for every `k ≥ 2`, there exists `A ⊆ ℕ` with
`c₁ log n ≤ r_{A,k}(n) ≤ c₂ log n` for all `n ≥ N₀`.
-/

/-- Inclusion probability `p k K x` for `x ∈ ℕ`. -/
noncomputable def weightP (k : ℕ) (K : ℝ) (x : ℕ) : ℝ :=
  if x < 2 then 0
  else min (1 / 2)
    (K * (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
      (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))))

lemma weightP_bounds {k : ℕ} {K : ℝ} (hK : 0 ≤ K) (x : ℕ) :
    0 ≤ weightP k K x ∧ weightP k K x ≤ 1 := by
  unfold weightP
  split_ifs with hx
  · exact ⟨le_rfl, by norm_num⟩
  · have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (not_lt.mp hx)
    have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    constructor
    · exact le_min (by norm_num) (by positivity)
    · exact (min_le_left _ _).trans (by norm_num)

lemma weightP_zero (k : ℕ) (K : ℝ) : weightP k K 0 = 0 := by
  simp [weightP]

lemma weightP_one (k : ℕ) (K : ℝ) : weightP k K 1 = 0 := by
  simp [weightP]

lemma weightP_le_formula {k : ℕ} {K : ℝ} (x : ℕ) (hx : 2 ≤ x) :
    weightP k K x ≤ K * (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
      (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
  unfold weightP
  rw [if_neg (not_lt.mpr hx)]
  exact min_le_right _ _

/-- Elementary integral bound: `∑_{x=2}^m x^(-(k-1)/k) ≤ k * m^(1/k)`. -/
lemma sum_rpow_neg_le {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 2 ≤ m) :
    (∑ x ∈ Finset.Icc 2 m, (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))) ≤
      (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let α : ℝ := -(((k : ℝ) - 1) / (k : ℝ))
  have hα_neg : α ≤ 0 := by
    dsimp only [α]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) hk_pos.le
    linarith
  have hα_ne : α ≠ -1 := by
    dsimp only [α]
    have : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    have hinv : 0 < 1 / (k : ℝ) := by positivity
    linarith
  have hα_gt : -1 < α := by
    dsimp only [α]
    have : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    have hinv : 0 < 1 / (k : ℝ) := by positivity
    linarith
  have hstep : ∀ x ∈ Finset.Icc 2 m,
      (x : ℝ) ^ α ≤ ∫ t in ((x - 1 : ℕ) : ℝ)..(x : ℝ), t ^ α := by
    intro x hx
    have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
    have hle : ((x - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.sub_le x 1
    have hpos_lo : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - 1)
    have hint : IntervalIntegrable (fun t : ℝ => t ^ α) MeasureTheory.volume
        ((x - 1 : ℕ) : ℝ) (x : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
        Or.inl (ne_of_gt (lt_of_lt_of_le hpos_lo ht.1))
    calc
      (x : ℝ) ^ α = ∫ _t in ((x - 1 : ℕ) : ℝ)..(x : ℝ), (x : ℝ) ^ α := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdiff : (x : ℝ) - ((x - 1 : ℕ) : ℝ) = 1 := by
          have : (x : ℝ) = ((x - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : x = x - 1 + 1)
          linarith
        rw [hdiff, one_mul]
      _ ≤ ∫ t in ((x - 1 : ℕ) : ℝ)..(x : ℝ), t ^ α := by
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht => ?_
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos_lo ht.1) ht.2 hα_neg
  have hsum_int : ∀ N : ℕ, 1 ≤ N →
      (∑ x ∈ Finset.Icc 2 N, ∫ t in ((x - 1 : ℕ) : ℝ)..(x : ℝ), t ^ α) =
        ∫ t in (1 : ℝ)..(N : ℝ), t ^ α := by
    intro N hN
    induction N with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · have hd0 : d = 0 := by omega
        subst hd0; simp
      · have hd : 1 ≤ d := by omega
        have hIcc : Finset.Icc 2 (d + 1) = insert (d + 1) (Finset.Icc 2 d) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : d + 1 ∉ Finset.Icc 2 d := by simp
        rw [hIcc, Finset.sum_insert hnot, ih hd, add_comm]
        have hsub : ((d + 1 - 1 : ℕ) : ℝ) = (d : ℝ) := by norm_num
        rw [hsub]
        have hint1 : IntervalIntegrable (fun t : ℝ => t ^ α) MeasureTheory.volume (1 : ℝ) (d : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by exact_mod_cast hd)]
          exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
            Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
        have hint2 : IntervalIntegrable (fun t : ℝ => t ^ α) MeasureTheory.volume (d : ℝ) ((d + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
          rw [Set.uIcc_of_le hle]
          exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
            Or.inl (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ)) ht.1))
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  calc
    (∑ x ∈ Finset.Icc 2 m, (x : ℝ) ^ α)
        ≤ ∑ x ∈ Finset.Icc 2 m, ∫ t in ((x - 1 : ℕ) : ℝ)..(x : ℝ), t ^ α :=
      Finset.sum_le_sum hstep
    _ = ∫ t in (1 : ℝ)..(m : ℝ), t ^ α := hsum_int m (by omega)
    _ = ((m : ℝ) ^ (α + 1) - (1 : ℝ) ^ (α + 1)) / (α + 1) := by
      exact integral_rpow (Or.inl hα_gt)
    _ ≤ (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hα1 : α + 1 = (1 : ℝ) / (k : ℝ) := by dsimp only [α]; field_simp [hk_pos.ne']; ring
      rw [hα1, Real.one_rpow, div_div_eq_mul_div, div_one]
      have hm_nn : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
      nlinarith

lemma sum_weightP_le {k : ℕ} (hk : 2 ≤ k) {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 2 ≤ m) :
    (∑ x : Fin (m + 1), weightP k K x.val) ≤
      K * (k : ℝ) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  calc
    (∑ x : Fin (m + 1), weightP k K x.val)
        = ∑ x ∈ Finset.range (m + 1), weightP k K x := by
          rw [Fin.sum_univ_eq_sum_range (fun x => weightP k K x) (m + 1)]
    _ = ∑ x ∈ Finset.Icc 2 m, weightP k K x := by
          symm
          refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp hx).2; omega)) fun x hx hnot => ?_
          have hlt : x < 2 := by
            have h1 := Finset.mem_range.mp hx
            simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
            omega
          unfold weightP; rw [if_pos hlt]
    _ ≤ ∑ x ∈ Finset.Icc 2 m,
          (K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) *
            (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
          have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
          have hle1 := weightP_le_formula (k := k) (K := K) x hx2
          have hlog_le : Real.log (x : ℝ) ≤ Real.log (m : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxm)
          have hrpow_le : (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
              (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
              hlog_le (by positivity)
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le hK)
            (Real.rpow_nonneg (Nat.cast_nonneg x) (-(((k : ℝ) - 1) / (k : ℝ))))
          exact hle1.trans hmul
    _ = (K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) *
          ∑ x ∈ Finset.Icc 2 m, (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
          rw [Finset.mul_sum]
    _ ≤ (K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) *
          ((k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le hk hm) (by positivity)
    _ = K * (k : ℝ) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring

/-! ### Tuple families and representation counts -/

/-- Ordered `j`-tuples in `Fin (m + 1)` summing to `m` whose entries are all `true` in `ω`. -/
def repCount (j m : ℕ) (ω : Fin (m + 1) → Bool) : ℕ :=
  (Finset.univ.filter (fun f : Fin j → Fin (m + 1) =>
    (∀ i, ω (f i) = true) ∧ (∑ i : Fin j, (f i).val) = m)).card

/-- Set of nonempty support sets `image f univ` of `j`-tuples summing to `m` with all entries `≥ 2`. -/
def supportFamily (j m : ℕ) : Finset (Finset (Fin (m + 1))) :=
  (Finset.univ.filter (fun f : Fin j → Fin (m + 1) =>
    (∀ i, 2 ≤ (f i).val) ∧ (∑ i : Fin j, (f i).val) = m)).image
      (fun f => Finset.univ.image f)

lemma supportFamily_nonempty {j m : ℕ} (hj : 1 ≤ j) :
    ∀ S ∈ supportFamily j m, S.Nonempty := by
  intro S hS
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨f ⟨0, hj⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩

/-- Deterministic covering bound: if `ω 0 = false`, `ω 1 = false`, there are no `t` pairwise disjoint
    sets in `supportFamily j m` contained in `ω`, and `repCount (j - 1) m' ≤ B` for all `m' ≤ m`,
    then `repCount j m ω ≤ j * (j * t) * B`. -/
lemma repCount_le_of_not_disjoint {j m t B : ℕ} (hj : 2 ≤ j) (ω : Fin (m + 1) → Bool)
    (h0 : ω ⟨0, Nat.zero_lt_succ m⟩ = false)
    (h1 : ∀ h : 1 < m + 1, ω ⟨1, h⟩ = false)
    (hnd : ¬ hasDisjointSets (supportFamily j m) t ω)
    (hsub : ∀ (m' : ℕ) (hm' : m' ≤ m),
      repCount (j - 1) m' (fun i => ω (Fin.castLE (Nat.succ_le_succ hm') i)) ≤ B) :
    repCount j m ω ≤ j * (j * t) * B := by
  classical
  -- Pick a maximal pairwise disjoint collection in `supportFamily j m` present in `ω`
  let sizes : Finset ℕ := (Finset.range (t + 1)).filter (fun s => hasDisjointSets (supportFamily j m) s ω)
  have h0_mem : 0 ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ t),
      ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩⟩
  let s := sizes.max' ⟨0, h0_mem⟩
  have hs_mem : s ∈ sizes := Finset.max'_mem sizes ⟨0, h0_mem⟩
  have hs_has : hasDisjointSets (supportFamily j m) s ω := (Finset.mem_filter.mp hs_mem).2
  have hs_lt : s < t := by
    have hle : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hs_has) hnd
  obtain ⟨F, hF_mem, hF_true, hF_disj⟩ := hs_has
  let U : Finset (Fin (m + 1)) := Finset.univ.biUnion F
  have hU_card : U.card ≤ j * t := by
    have hF_sz : ∀ a : Fin s, (F a).card ≤ j := by
      intro a
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (hF_mem a)
      rw [← hf]
      exact (Finset.card_image_le).trans (by simp)
    calc
      U.card ≤ ∑ a : Fin s, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin s, j := Finset.sum_le_sum fun a _ => hF_sz a
      _ = s * j := by simp
      _ ≤ t * j := Nat.mul_le_mul_right j hs_lt.le
      _ = j * t := Nat.mul_comm _ _
  -- Every valid j-tuple f for ω must have some coordinate i with f i ∈ U
  let Tset := Finset.univ.filter (fun f : Fin j → Fin (m + 1) =>
    (∀ i, ω (f i) = true) ∧ (∑ i : Fin j, (f i).val) = m)
  have hhit : ∀ f ∈ Tset, ∃ c : Fin j, f c ∈ U := by
    intro f hf
    have ⟨hf_true, hf_sum⟩ := (Finset.mem_filter.mp hf).2
    have hf_ge2 : ∀ i : Fin j, 2 ≤ (f i).val := by
      intro i
      by_contra hlt
      have hle1 : (f i).val = 0 ∨ (f i).val = 1 := by omega
      rcases hle1 with h0' | h1'
      · have heq : f i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0'
        have := hf_true i; rw [heq, h0] at this; exact Bool.false_ne_true this
      · have hm1 : 1 < m + 1 := by have := (f i).isLt; omega
        have heq : f i = ⟨1, hm1⟩ := Fin.ext h1'
        have := hf_true i; rw [heq, h1 hm1] at this; exact Bool.false_ne_true this
    have hS_mem : Finset.univ.image f ∈ supportFamily j m :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ge2, hf_sum⟩)
    by_contra hno
    push Not at hno
    have hdisj_all : ∀ a : Fin s, Disjoint (F a) (Finset.univ.image f) := by
      intro a
      rw [Finset.disjoint_right]
      intro x hx hxa
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact hno c (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hxa⟩)
    have hs1_has : hasDisjointSets (supportFamily j m) (s + 1) ω := by
      refine ⟨Fin.snoc (α := fun _ => Finset (Fin (m + 1))) F (Finset.univ.image f), ?_, ?_, ?_⟩
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa using hS_mem
        · intro b; simpa using hF_mem b
      · intro a x hx; refine Fin.lastCases ?_ ?_ a x hx
        · intro x hx
          simp only [Fin.snoc_last] at hx
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
          exact hf_true c
        · intro b x hx
          simp only [Fin.snoc_castSucc] at hx
          exact hF_true b x hx
      · intro a b
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases (fun h => absurd rfl h) ?_ b
          intro b' _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_all b').symm
        · intro a'
          refine Fin.lastCases ?_ ?_ b
          · intro _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact hdisj_all a'
          · intro b' hab'
            simp only [Fin.snoc_castSucc]
            exact hF_disj a' b' (fun h => hab' (congrArg Fin.castSucc h))
    have hs1_mem : s + 1 ∈ sizes :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs1_has⟩
    have hle_max : s + 1 ≤ s := Finset.le_max' sizes _ hs1_mem
    omega
  -- Count Tset by (c ∈ Fin j, x ∈ U)
  have hfiber : ∀ (c : Fin j) (x : Fin (m + 1)),
      (Tset.filter (fun f => f c = x)).card ≤ B := by
    intro c x
    let m' := m - x.val
    have hm' : m' ≤ m := Nat.sub_le m x.val
    let Target := Finset.univ.filter (fun g : Fin (j - 1) → Fin (m' + 1) =>
      (∀ i, ω (Fin.castLE (Nat.succ_le_succ hm') (g i)) = true) ∧
      (∑ i : Fin (j - 1), (g i).val) = m')
    -- Map f ∈ Tset with f c = x injectively into Target by dropping coordinate c
    let drop : Fin (j - 1) → Fin j := fun i =>
      if h : i.val < c.val then ⟨i.val, by have := i.isLt; omega⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩
    have hdrop_ne : ∀ i : Fin (j - 1), drop i ≠ c := by
      intro i; dsimp only [drop]; split_ifs with h <;> intro heq
      · have hv : i.val = c.val := congrArg Fin.val heq
        omega
      · have hv : i.val + 1 = c.val := congrArg Fin.val heq
        omega
    have hdrop_inj : Function.Injective drop := by
      intro i₁ i₂ h
      dsimp only [drop] at h
      split_ifs at h with h1 h2
      · have hv : i₁.val = i₂.val := congrArg (Fin.val : Fin j → ℕ) h; exact Fin.ext hv
      · have hv : i₁.val = i₂.val + 1 := congrArg Fin.val h; omega
      · have hv : i₁.val + 1 = i₂.val := congrArg Fin.val h; omega
      · have hv : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)
    have hdrop_sum : ∀ f : Fin j → ℕ,
        (∑ i : Fin (j - 1), f (drop i)) + f c = ∑ i : Fin j, f i := by
      intro f
      have hdisj : Disjoint (Finset.univ.image drop) {c} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨i, _, hi⟩; exact hdrop_ne i hi
      have hunion : Finset.univ.image drop ∪ {c} = Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        by_cases hac : a = c
        · exact Or.inr hac
        · left
          by_cases hlt : a.val < c.val
          · refine ⟨⟨a.val, by have := c.isLt; omega⟩, ?_⟩
            dsimp only [drop]; rw [dif_pos hlt]
          · have hgt : c.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hac (Fin.ext h.symm))
            refine ⟨⟨a.val - 1, by have := a.isLt; omega⟩, ?_⟩
            dsimp only [drop]
            have hnot : ¬ a.val - 1 < c.val := by omega
            simp only [hnot, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega)
      calc
        (∑ i : Fin (j - 1), f (drop i)) + f c
            = (∑ a ∈ Finset.univ.image drop, f a) + ∑ a ∈ ({c} : Finset (Fin j)), f a := by
              rw [Finset.sum_image (fun _ _ _ _ h => hdrop_inj h), Finset.sum_singleton]
        _ = ∑ a ∈ Finset.univ.image drop ∪ {c}, f a := (Finset.sum_union hdisj).symm
        _ = ∑ a : Fin j, f a := by rw [hunion]
    have hcard_le : (Tset.filter (fun f => f c = x)).card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn
        (fun f =>
          if hmem : f ∈ Tset.filter (fun f => f c = x) then
            fun i => ⟨(f (drop i)).val, by
              have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
              have hfc := (Finset.mem_filter.mp hmem).2
              have hds := hdrop_sum (fun a => (f a).val)
              rw [hsum, hfc] at hds
              have hle : (f (drop i)).val ≤ ∑ a : Fin (j - 1), (f (drop a)).val :=
                Finset.single_le_sum (f := fun a : Fin (j - 1) => (f (drop a)).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              dsimp only [m']; omega⟩
          else fun _ => ⟨0, Nat.zero_lt_succ m'⟩) ?_ ?_
      · intro f hf
        have hf' : f ∈ Tset.filter (fun f => f c = x) := hf
        have hT := (Finset.mem_filter.mp hf').1
        have hfc := (Finset.mem_filter.mp hf').2
        have ⟨hf_true, hf_sum⟩ := (Finset.mem_filter.mp hT).2
        dsimp only
        simp only [hf', ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          have hcast : Fin.castLE (Nat.succ_le_succ hm')
              (⟨(f (drop i)).val, by
                have hds := hdrop_sum (fun a => (f a).val)
                rw [hf_sum, hfc] at hds
                have hle : (f (drop i)).val ≤ ∑ a : Fin (j - 1), (f (drop a)).val :=
                  Finset.single_le_sum (f := fun a : Fin (j - 1) => (f (drop a)).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                dsimp only [m']; omega⟩ : Fin (m' + 1)) = f (drop i) := Fin.ext rfl
          rw [hcast]
          exact hf_true (drop i)
        · have hds := hdrop_sum (fun a => (f a).val)
          rw [hf_sum, hfc] at hds
          dsimp only [m']; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        have hf₁' : f₁ ∈ Tset.filter (fun f => f c = x) := hf₁
        have hf₂' : f₂ ∈ Tset.filter (fun f => f c = x) := hf₂
        have hfc₁ := (Finset.mem_filter.mp hf₁').2
        have hfc₂ := (Finset.mem_filter.mp hf₂').2
        ext a
        by_cases hac : a = c
        · rw [hac, hfc₁, hfc₂]
        · have hmem : a ∈ Finset.univ.image drop := by
            have h1 : a ∈ Finset.univ.image drop ∪ {c} := by
              have hunion : Finset.univ.image drop ∪ {c} = Finset.univ := by
                ext b; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
                  Finset.mem_singleton, iff_true]
                by_cases hbc : b = c
                · exact Or.inr hbc
                · left
                  by_cases hlt : b.val < c.val
                  · refine ⟨⟨b.val, by have := c.isLt; omega⟩, ?_⟩
                    dsimp only [drop]; simp only [hlt, ↓reduceDIte]
                  · have hgt : c.val < b.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hbc (Fin.ext h.symm))
                    refine ⟨⟨b.val - 1, by have := b.isLt; omega⟩, ?_⟩
                    dsimp only [drop]
                    have hnot : ¬ b.val - 1 < c.val := by omega
                    simp only [hnot, ↓reduceDIte]
                    exact Fin.ext (by dsimp only; omega)
              rw [hunion]; exact Finset.mem_univ a
            rcases Finset.mem_union.mp h1 with h | h
            · exact h
            · exact absurd (Finset.mem_singleton.mp h) hac
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          have hi := congrArg Fin.val (congrFun heq i)
          simp only [hf₁', hf₂', ↓reduceDIte] at hi
          exact hi
    exact hcard_le.trans (hsub m' hm')
  have hcover : Tset ⊆ (Finset.univ ×ˢ U).biUnion (fun cx => Tset.filter (fun f => f cx.1 = cx.2)) := by
    intro f hf
    obtain ⟨c, hc⟩ := hhit f hf
    exact Finset.mem_biUnion.mpr ⟨(c, f c), Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩,
      Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  calc
    repCount j m ω = Tset.card := rfl
    _ ≤ ((Finset.univ ×ˢ U).biUnion (fun cx => Tset.filter (fun f => f cx.1 = cx.2))).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ cx ∈ Finset.univ ×ˢ U, (Tset.filter (fun f => f cx.1 = cx.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _cx ∈ Finset.univ ×ˢ U, B := Finset.sum_le_sum fun cx _ => hfiber cx.1 cx.2
    _ = (Finset.univ ×ˢ U).card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ = j * U.card * B := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ j * (j * t) * B := by
      have := Nat.mul_le_mul_left j hU_card
      exact Nat.mul_le_mul_right B this

/-! ### Expectation upper bound on `supportFamily j m` -/

lemma supportFamily_mu_le {k j m : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {K : ℝ} (hK : 1 ≤ K) (hm : 4 * k ≤ m) :
    (∑ S ∈ supportFamily j m, ∏ x ∈ S, weightP k K x.val) ≤
      ((j + 1 : ℝ) ^ (j + 1) * (2 * (k : ℝ)) ^ k * K ^ k) *
        (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) *
        (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    have h8 : Real.exp 1 ≤ (m : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 8 ≤ m)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) h8
  -- For each S ∈ supportFamily j m, S is nonempty, has size s + 1 with 0 ≤ s ≤ j - 1,
  -- and max' S ≥ m / j.
  -- Split supportFamily j m by s = S.card - 1 ∈ Fin j.
  let part (s : Fin j) : Finset (Finset (Fin (m + 1))) :=
    (supportFamily j m).filter (fun S => S.card = s.val + 1)
  have hpart_union : supportFamily j m = Finset.univ.biUnion part := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    constructor
    · intro hS
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
      have hpos : 0 < (Finset.univ.image f).card :=
        Finset.card_pos.mpr ⟨f ⟨0, hj1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hle : (Finset.univ.image f).card ≤ j := (Finset.card_image_le).trans (by simp)
      refine ⟨⟨(Finset.univ.image f).card - 1, by omega⟩, hS, ?_⟩
      change (Finset.univ.image f).card = (Finset.univ.image f).card - 1 + 1
      omega
    · rintro ⟨_, hS, _⟩; exact hS
  -- Bound each part s:
  -- Every S ∈ part s has x0 = S.max' with x0 ≥ m / j, and R = S.erase x0 has card s.
  -- Moreover, there is a multiplicity tuple α : Fin (s + 1) → Fin (j + 1) with α 0 ≥ 1
  -- and an ordering r : Fin s → Fin (m + 1) of R such that
  -- α 0 * x0 + ∑ a, α (a + 1) * r a = m, so x0 is uniquely determined by (α, r)!
  have hpart_le : ∀ s : Fin j,
      (∑ S ∈ part s, ∏ x ∈ S, weightP k K x.val) ≤
        ((j + 1 : ℝ) ^ (s.val + 1) * (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K) *
          (Real.log (m : ℝ)) ^ (((s.val : ℝ) + 1) / (k : ℝ)) *
          (m : ℝ) ^ (-(((k : ℝ) - ((s.val : ℝ) + 1)) / (k : ℝ))) := by
    intro s
    let idx := (Fin (s.val + 1) → Fin (j + 1)) × (Fin s.val → Fin (m + 1))
    let decodeX0 : idx → ℕ := fun p =>
      if (p.1 0).val = 0 then 0
      else (m - ∑ a : Fin s.val, (p.1 a.succ).val * (p.2 a).val) / (p.1 0).val
    have hsurj : ∀ S ∈ part s, ∃ p : idx,
        m / j ≤ decodeX0 p ∧ decodeX0 p ≤ m ∧
        (∏ x ∈ S, weightP k K x.val) =
          weightP k K (decodeX0 p) * ∏ a : Fin s.val, weightP k K (p.2 a).val ∧
        (∀ x : Fin (m + 1), x ∈ S ↔ x.val = decodeX0 p ∨ x ∈ Finset.univ.image p.2) := by
      intro S hS
      have hS_fam : S ∈ supportFamily j m := (Finset.mem_filter.mp hS).1
      have hS_card : S.card = s.val + 1 := (Finset.mem_filter.mp hS).2
      obtain ⟨f, hf_mem, hSf⟩ := Finset.mem_image.mp hS_fam
      have ⟨hf_ge2, hf_sum⟩ := (Finset.mem_filter.mp hf_mem).2
      have hS_ne : S.Nonempty := supportFamily_nonempty hj1 S hS_fam
      let x0 : Fin (m + 1) := S.max' hS_ne
      have hx0_mem : x0 ∈ S := Finset.max'_mem S hS_ne
      have hx0_ge : m / j ≤ x0.val := by
        have hsum_le : m ≤ j * x0.val := by
          calc
            m = ∑ i : Fin j, (f i).val := hf_sum.symm
            _ ≤ ∑ _i : Fin j, x0.val := Finset.sum_le_sum fun i _ =>
              Finset.le_max' S (f i) (hSf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
            _ = j * x0.val := by simp
        exact Nat.div_le_of_le_mul hsum_le
      let R : Finset (Fin (m + 1)) := S.erase x0
      have hR_card : R.card = s.val := by rw [Finset.card_erase_of_mem hx0_mem, hS_card]; omega
      let eR : Fin s.val ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
      let r : Fin s.val → Fin (m + 1) := fun a => (eR a).1
      have hr_inj : Function.Injective r := fun a₁ a₂ h => eR.injective (Subtype.ext h)
      have hr_img : Finset.univ.image r = R := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, r]
        constructor
        · rintro ⟨a, rfl⟩; exact (eR a).2
        · intro hx; exact ⟨eR.symm ⟨x, hx⟩, by simp⟩
      let mult (x : Fin (m + 1)) : ℕ := (Finset.univ.filter (fun i : Fin j => f i = x)).card
      have hmult_le : ∀ x, mult x < j + 1 := fun x =>
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
      let α : Fin (s.val + 1) → Fin (j + 1) :=
        Fin.cons ⟨mult x0, hmult_le x0⟩ (fun a => ⟨mult (r a), hmult_le (r a)⟩)
      have hα0_pos : 0 < (α 0).val := by
        change 0 < mult x0
        dsimp only [mult]
        rw [Finset.card_pos]
        have hx0_img : x0 ∈ Finset.univ.image f := hSf.symm ▸ hx0_mem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0_img
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hsum_mult : (α 0).val * x0.val + ∑ a : Fin s.val, (α a.succ).val * (r a).val = m := by
        have hfib : (∑ i : Fin j, (f i).val) = ∑ x ∈ S, mult x * x.val := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S)
            (fun i _ => hSf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin j => f i = x), (f i).val =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin j => f i = x), x.val :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [hconst, Finset.sum_const, smul_eq_mul]
        calc
          (α 0).val * x0.val + ∑ a : Fin s.val, (α a.succ).val * (r a).val
              = mult x0 * x0.val + ∑ x ∈ R, mult x * x.val := by
                congr 1
                rw [← hr_img, Finset.sum_image (fun _ _ _ _ h => hr_inj h)]
                rfl
          _ = ∑ x ∈ S, mult x * x.val := by
                dsimp only [R]
                exact Finset.add_sum_erase S (fun x => mult x * x.val) hx0_mem
          _ = ∑ i : Fin j, (f i).val := hfib.symm
          _ = m := hf_sum
      have hdec : decodeX0 (α, r) = x0.val := by
        dsimp only [decodeX0]
        rw [if_neg (ne_of_gt hα0_pos)]
        have hsub : m - ∑ a : Fin s.val, (α a.succ).val * (r a).val = (α 0).val * x0.val := by omega
        rw [hsub, Nat.mul_div_cancel_left _ hα0_pos]
      refine ⟨(α, r), hdec ▸ hx0_ge, hdec ▸ Nat.lt_succ_iff.mp x0.isLt, ?_, ?_⟩
      · rw [hdec, ← Finset.insert_erase hx0_mem, Finset.prod_insert (Finset.notMem_erase x0 S)]
        congr 1
        change ∏ x ∈ R, weightP k K x.val = _
        rw [← hr_img, Finset.prod_image (fun _ _ _ _ h => hr_inj h)]
      · intro x
        rw [hdec, hr_img, ← Finset.insert_erase hx0_mem, Finset.mem_insert]
        constructor
        · rintro (rfl | hxR); exact Or.inl rfl; exact Or.inr hxR
        · rintro (hval | hxR); exact Or.inl (Fin.ext hval); exact Or.inr hxR
    let witness : Finset (Fin (m + 1)) → idx := fun S =>
      if h : S ∈ part s then Classical.choose (hsurj S h)
      else (fun _ => 0, fun _ => ⟨0, Nat.zero_lt_succ m⟩)
    have hwit_inj : Set.InjOn witness (part s : Set (Finset (Fin (m + 1)))) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have hS₁' : S₁ ∈ part s := hS₁
      have hS₂' : S₂ ∈ part s := hS₂
      have h1 := Classical.choose_spec (hsurj S₁ hS₁')
      have h2 := Classical.choose_spec (hsurj S₂ hS₂')
      have hE : Classical.choose (hsurj S₁ hS₁') = Classical.choose (hsurj S₂ hS₂') := by
        dsimp only [witness] at hEq
        rw [dif_pos hS₁', dif_pos hS₂'] at hEq
        exact hEq
      ext x
      rw [h1.2.2.2 x, h2.2.2.2 x, hE]
    have hmax_wt : ∀ x : ℕ, m / j ≤ x → x ≤ m →
        weightP k K x ≤ (2 * (k : ℝ) * K) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
      intro x hx hxm
      have hx2 : 2 ≤ x := by
        have hdiv : 2 ≤ m / j := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < j)]
          have : 2 * j ≤ 2 * k := Nat.mul_le_mul_left 2 hjk
          omega
        omega
      have hle := weightP_le_formula (k := k) (K := K) x hx2
      have hlog_le : (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
          (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxm))
          (by positivity)
      have hmj_pos : (0 : ℝ) < (m : ℝ) / (2 * (k : ℝ)) := by positivity
      have hx_ge_real : (m : ℝ) / (2 * (k : ℝ)) ≤ (x : ℝ) := by
        have h1 : m ≤ j * x + j := by
          have := Nat.div_add_mod m j
          have hmod : m % j < j := Nat.mod_lt m (by omega)
          have hmul : j * (m / j) ≤ j * x := Nat.mul_le_mul_left j hx
          omega
        have h2 : (m : ℝ) ≤ (j : ℝ) * (x : ℝ) + (j : ℝ) := by exact_mod_cast h1
        have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hα_nonpos : -(((k : ℝ) - 1) / (k : ℝ)) ≤ 0 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) hk_pos.le
        linarith
      have hrpow_x : (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
          ((m : ℝ) / (2 * (k : ℝ))) ^ (-(((k : ℝ) - 1) / (k : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hmj_pos hx_ge_real hα_nonpos
      have hdiv_rpow : ((m : ℝ) / (2 * (k : ℝ))) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
          (2 * (k : ℝ)) * (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
        rw [Real.div_rpow hm_pos.le (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)), div_inv_eq_mul]
        have h2k_le : (2 * (k : ℝ)) ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (2 * (k : ℝ)) ^ (1 : ℝ) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [div_le_one hk_pos]; linarith
        rw [Real.rpow_one] at h2k_le
        have hm_nn : 0 ≤ (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := Real.rpow_nonneg hm_pos.le _
        nlinarith
      have hstep1 : K * (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (x : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
          K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
            ((2 * (k : ℝ)) * (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))) := by
        have hKnn : 0 ≤ K := by linarith
        have h1 : K * (Real.log (x : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
            K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hKnn
        exact mul_le_mul h1 (hrpow_x.trans hdiv_rpow)
          (Real.rpow_nonneg (Nat.cast_nonneg x) _) (by positivity)
      linarith [hle.trans hstep1]
    let M0 : ℝ := (2 * (k : ℝ) * K) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
      (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
    have hsum_img : (∑ S ∈ part s, ∏ x ∈ S, weightP k K x.val) ≤
        ∑ p ∈ (part s).image witness, M0 * ∏ a : Fin s.val, weightP k K (p.2 a).val := by
      rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => hwit_inj hS₁ hS₂ h)]
      refine Finset.sum_le_sum fun S hS => ?_
      have hspec := Classical.choose_spec (hsurj S hS)
      have hw : witness S = Classical.choose (hsurj S hS) := by simp [witness, hS]
      rw [hw]
      calc
        ∏ x ∈ S, weightP k K x.val
            = weightP k K (decodeX0 (Classical.choose (hsurj S hS))) *
                ∏ a : Fin s.val, weightP k K ((Classical.choose (hsurj S hS)).2 a).val := hspec.2.2.1
        _ ≤ M0 * ∏ a : Fin s.val, weightP k K ((Classical.choose (hsurj S hS)).2 a).val :=
            mul_le_mul_of_nonneg_right (hmax_wt _ hspec.1 hspec.2.1)
              (Finset.prod_nonneg fun a _ => (weightP_bounds (by linarith) _).1)
    have hsum_all : (∑ p : idx, M0 * ∏ a : Fin s.val, weightP k K (p.2 a).val) =
        M0 * ((j + 1 : ℝ) ^ (s.val + 1) * (∑ x : Fin (m + 1), weightP k K x.val) ^ s.val) := by
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [idx]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      congr 1
      rw [← Fintype.prod_sum (fun (_a : Fin s.val) (x : Fin (m + 1)) => weightP k K x.val)]
      simp
    have hsub_le : (∑ p ∈ (part s).image witness, M0 * ∏ a : Fin s.val, weightP k K (p.2 a).val) ≤
        ∑ p : idx, M0 * ∏ a : Fin s.val, weightP k K (p.2 a).val :=
      Finset.sum_le_univ_sum_of_nonneg fun p =>
        mul_nonneg hM0_nn (Finset.prod_nonneg fun a _ => (weightP_bounds (by linarith) _).1)
    have hpow_le : (∑ x : Fin (m + 1), weightP k K x.val) ^ s.val ≤
        (K * (k : ℝ) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ s.val :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => (weightP_bounds (by linarith) _).1)
        (sum_weightP_le hk (by linarith) hm2) s.val
    have hchain : (∑ S ∈ part s, ∏ x ∈ S, weightP k K x.val) ≤
        M0 * ((j + 1 : ℝ) ^ (s.val + 1) *
          (K * (k : ℝ) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
            (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ s.val) := by
      have h1 := (hsum_img.trans hsub_le).trans (le_of_eq hsum_all)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hM0_nn)
    refine hchain.trans (le_of_eq ?_)
    dsimp only [M0]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) s.val,
      ← Real.rpow_mul hlogm_nn,
      ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) s.val,
      ← Real.rpow_mul hm_pos.le]
    have hlog_exp : (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
        (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ)) =
        (Real.log (m : ℝ)) ^ (((s.val : ℝ) + 1) / (k : ℝ)) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hlogm_ge1)]
      congr 1; ring
    have hm_exp : (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) *
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ)) =
        (m : ℝ) ^ (-(((k : ℝ) - ((s.val : ℝ) + 1)) / (k : ℝ))) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; ring
    calc
      2 * (k : ℝ) * K * (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) *
          ((j + 1 : ℝ) ^ (s.val + 1) * ((K * (k : ℝ)) ^ s.val *
            (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ)) *
            (m : ℝ) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ))))
          = ((j + 1 : ℝ) ^ (s.val + 1) * (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K) *
            ((Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
              (Real.log (m : ℝ)) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ))) *
            ((m : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) *
              (m : ℝ) ^ ((1 : ℝ) / (k : ℝ) * (s.val : ℝ))) := by ring
      _ = _ := by rw [hlog_exp, hm_exp]
  have hpart_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin j)) part := by
    intro s₁ _ s₂ _ hne
    change Disjoint (part s₁) (part s₂)
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    exact hne (Fin.ext (by omega))
  -- Sum over all s : Fin j and bound each term by the worst-case s = j - 1
  calc
    (∑ S ∈ supportFamily j m, ∏ x ∈ S, weightP k K x.val)
        = ∑ s : Fin j, ∑ S ∈ part s, ∏ x ∈ S, weightP k K x.val := by
          rw [hpart_union, Finset.sum_biUnion hpart_disj]
    _ ≤ ∑ s : Fin j,
          ((j + 1 : ℝ) ^ (s.val + 1) * (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K) *
            (Real.log (m : ℝ)) ^ (((s.val : ℝ) + 1) / (k : ℝ)) *
            (m : ℝ) ^ (-(((k : ℝ) - ((s.val : ℝ) + 1)) / (k : ℝ))) :=
          Finset.sum_le_sum fun s _ => hpart_le s
    _ ≤ ∑ _s : Fin j,
          ((j + 1 : ℝ) ^ j * (2 * (k : ℝ)) ^ k * K ^ k) *
            (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) *
            (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hsj : s.val + 1 ≤ j := s.isLt
          have hsj_r : (s.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hsj
          have h1 : (j + 1 : ℝ) ^ (s.val + 1) ≤ (j + 1 : ℝ) ^ j :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hsj
          have h2 : (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K ≤ (2 * (k : ℝ)) ^ k * K ^ k := by
            rw [mul_pow]
            have hK_le : K ^ s.val * K ≤ K ^ k := by
              rw [← pow_succ]
              exact pow_le_pow_right₀ hK (by omega)
            have hk_le : (2 * (k : ℝ)) * (k : ℝ) ^ s.val ≤ (2 * (k : ℝ)) ^ k := by
              have hle1 : (k : ℝ) ^ s.val ≤ (2 * (k : ℝ)) ^ s.val :=
                pow_le_pow_left₀ hk_pos.le (by linarith) s.val
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have hle2 : (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ s.val ≤ (2 * (k : ℝ)) ^ k := by
                rw [← pow_succ']
                exact pow_le_pow_right₀ (by linarith) (by omega)
              nlinarith
            have hKnn : 0 ≤ K ^ s.val * K := by positivity
            have hknn : 0 ≤ (2 * (k : ℝ)) * (k : ℝ) ^ s.val := by positivity
            calc
              (2 * (k : ℝ)) * (K ^ s.val * (k : ℝ) ^ s.val) * K
                  = ((2 * (k : ℝ)) * (k : ℝ) ^ s.val) * (K ^ s.val * K) := by ring
              _ ≤ (2 * (k : ℝ)) ^ k * K ^ k := mul_le_mul hk_le hK_le hKnn (by positivity)
          have hlog_mono : (Real.log (m : ℝ)) ^ (((s.val : ℝ) + 1) / (k : ℝ)) ≤
              (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogm_ge1 (div_le_div_of_nonneg_right hsj_r hk_pos.le)
          have hm_mono : (m : ℝ) ^ (-(((k : ℝ) - ((s.val : ℝ) + 1)) / (k : ℝ))) ≤
              (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_
            have hdiv : ((k : ℝ) - (j : ℝ)) / (k : ℝ) ≤ ((k : ℝ) - ((s.val : ℝ) + 1)) / (k : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hk_pos.le
            linarith
          have hcoeff : (j + 1 : ℝ) ^ (s.val + 1) * (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K ≤
              (j + 1 : ℝ) ^ j * (2 * (k : ℝ)) ^ k * K ^ k := by
            have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
            linarith [show (j + 1 : ℝ) ^ (s.val + 1) * ((2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K) =
              (j + 1 : ℝ) ^ (s.val + 1) * (2 * (k : ℝ)) * (K * (k : ℝ)) ^ s.val * K by ring,
              show (j + 1 : ℝ) ^ j * ((2 * (k : ℝ)) ^ k * K ^ k) =
              (j + 1 : ℝ) ^ j * (2 * (k : ℝ)) ^ k * K ^ k by ring]
          exact mul_le_mul (mul_le_mul hcoeff hlog_mono (by positivity) (by positivity))
            hm_mono (by positivity) (by positivity)
    _ = (j : ℝ) * (((j + 1 : ℝ) ^ j * (2 * (k : ℝ)) ^ k * K ^ k) *
          (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((j + 1 : ℝ) ^ (j + 1) * (2 * (k : ℝ)) ^ k * K ^ k) *
          (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) *
          (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
          have hj_le : (j : ℝ) * (j + 1 : ℝ) ^ j ≤ (j + 1 : ℝ) ^ (j + 1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hnn : 0 ≤ (2 * (k : ℝ)) ^ k * K ^ k *
              (Real.log (m : ℝ)) ^ ((j : ℝ) / (k : ℝ)) *
              (m : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hj_le hnn
          linarith

/-! ### Balanced k-subset family for Janson's lower tail -/

/-- Unordered `k`-element subsets of `Fin (n + 1)` summing to `n` with all elements `≥ n / (4 * k)`. -/
def balancedFamily (k n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
    S.card = k ∧ (∑ x ∈ S, x.val) = n ∧ ∀ x ∈ S, n / (4 * k) ≤ x.val)

/-- Lower bound on `(balancedFamily k n).card`: at least `(n / (6 * k))^(k - 1) / k!`. -/
lemma balancedFamily_card_ge {k n : ℕ} (hk : 2 ≤ k) (hn : 40 * k ^ 2 ≤ n) :
    ((n : ℝ) / (6 * (k : ℝ))) ^ (k - 1) / (Nat.factorial k : ℝ) ≤
      ((balancedFamily k n).card : ℝ) := by
  classical
  -- Consider injective (k-1)-tuples into I = [n/(4k), n/(2k)]
  let lo := n / (4 * k) + 1
  let hi := n / (2 * k)
  let I : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun x : Fin (n + 1) => lo ≤ x.val ∧ x.val ≤ hi)
  have hI_card : n / (5 * k) ≤ I.card := by
    have hbij : (Finset.Icc lo hi).card ≤ I.card := by
      refine Finset.card_le_card_of_injOn (fun x =>
        if hx : x ∈ Finset.Icc lo hi then
          ⟨x, by
            have h1 := (Finset.mem_Icc.mp hx).2
            have h2 : hi ≤ n := Nat.div_le_self n (2 * k)
            omega⟩
        else ⟨0, Nat.zero_lt_succ n⟩) ?_ ?_
      · intro x hx
        have hx' : x ∈ Finset.Icc lo hi := hx
        dsimp only
        simp only [hx', ↓reduceDIte]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hx'⟩)
      · intro x₁ hx₁ x₂ hx₂ h
        have hx₁' : x₁ ∈ Finset.Icc lo hi := hx₁
        have hx₂' : x₂ ∈ Finset.Icc lo hi := hx₂
        have hv := congrArg Fin.val h
        simp only [hx₁', hx₂', ↓reduceDIte] at hv
        exact hv
    have hIcc : (Finset.Icc lo hi).card = hi + 1 - lo := Nat.card_Icc lo hi
    have hdiv : n / (5 * k) ≤ hi + 1 - lo := by
      dsimp only [lo, hi]
      have h1 : 4 * k * (n / (4 * k)) ≤ n := Nat.mul_div_le n (4 * k)
      have h2 : n < 2 * k * (n / (2 * k)) + 2 * k := by
        have := Nat.div_add_mod n (2 * k)
        have hmod := Nat.mod_lt n (by omega : 0 < 2 * k)
        omega
      have h3 : 5 * k * (n / (5 * k)) ≤ n := Nat.mul_div_le n (5 * k)
      have h4 : n < 4 * k * (n / (4 * k)) + 4 * k := by
        have := Nat.div_add_mod n (4 * k)
        have hmod := Nat.mod_lt n (by omega : 0 < 4 * k)
        omega
      have hsum : n / (5 * k) + (n / (4 * k) + 1) ≤ n / (2 * k) + 1 := by
        have h20 : 20 * k * (n / (5 * k) + n / (4 * k)) ≤ 20 * k * (n / (2 * k)) := by nlinarith
        have h20pos : 0 < 20 * k := by omega
        exact Nat.le_of_mul_le_mul_left (by nlinarith) h20pos
      omega
    exact hdiv.trans (hIcc ▸ hbij)
  -- Each (k-1)-element subset R of I determines a unique S = insert (n - ∑ R) R ∈ balancedFamily k n
  let subI : Finset (Finset (Fin (n + 1))) := I.powersetCard (k - 1)
  have hmap_card : subI.card ≤ (balancedFamily k n).card := by
    refine Finset.card_le_card_of_injOn
      (fun R =>
        if hR : R ∈ subI then
          insert ⟨n - ∑ x ∈ R, x.val, by omega⟩ R
        else ∅) ?_ ?_
    · intro R hR
      have hR' : R ∈ subI := hR
      dsimp only
      simp only [hR', ↓reduceDIte]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have ⟨hRI, hRcard⟩ := Finset.mem_powersetCard.mp hR'
      have hsum_le : ∑ x ∈ R, x.val ≤ (k - 1) * hi := by
        calc
          ∑ x ∈ R, x.val ≤ ∑ _x ∈ R, hi := Finset.sum_le_sum fun x hx =>
            (Finset.mem_filter.mp (hRI hx)).2.2
          _ = (k - 1) * hi := by rw [Finset.sum_const, smul_eq_mul, hRcard]
      have hhi_le : (k - 1) * hi + hi < n := by
        have h1 : 2 * k * hi ≤ n := Nat.mul_div_le n (2 * k)
        have h4 : (k - 1) * hi + hi = k * hi := by
          cases k with
          | zero => omega
          | succ d => simp [Nat.succ_mul]
        nlinarith
      let xk : Fin (n + 1) := ⟨n - ∑ x ∈ R, x.val, by omega⟩
      have hxk_gt : hi < xk.val := by dsimp only [xk]; omega
      have hxk_not : xk ∉ R := fun hmem => by
        have hle := (Finset.mem_filter.mp (hRI hmem)).2.2
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxk_not, hRcard]; omega
      · rw [Finset.sum_insert hxk_not]; dsimp only [xk]
        have hle_n : ∑ x ∈ R, x.val ≤ n :=
          le_trans hsum_le (le_trans (Nat.le_add_right _ hi) (Nat.le_of_lt hhi_le))
        exact Nat.sub_add_cancel hle_n
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxR
        · have hdiv : n / (4 * k) ≤ hi := Nat.div_le_div_left (by omega) (by omega)
          omega
        · have hlo := (Finset.mem_filter.mp (hRI hxR)).2.1
          dsimp only [lo] at hlo; omega
    · intro R₁ hR₁ R₂ hR₂ hEq
      have hR₁' : R₁ ∈ subI := hR₁
      have hR₂' : R₂ ∈ subI := hR₂
      dsimp only at hEq
      rw [dif_pos hR₁', dif_pos hR₂'] at hEq
      have ⟨hR₁I, hR₁card⟩ := Finset.mem_powersetCard.mp hR₁'
      have ⟨hR₂I, hR₂card⟩ := Finset.mem_powersetCard.mp hR₂'
      have hsum_gt : ∀ R ∈ subI, hi < n - ∑ x ∈ R, x.val := by
        intro R hR
        have ⟨hRI, hRcard⟩ := Finset.mem_powersetCard.mp hR
        have hsum_le : ∑ x ∈ R, x.val ≤ (k - 1) * hi := by
          calc
            ∑ x ∈ R, x.val ≤ ∑ _x ∈ R, hi := Finset.sum_le_sum fun x hx =>
              (Finset.mem_filter.mp (hRI hx)).2.2
            _ = (k - 1) * hi := by rw [Finset.sum_const, smul_eq_mul, hRcard]
        have h1 : 2 * k * hi ≤ n := Nat.mul_div_le n (2 * k)
        have h4 : (k - 1) * hi + hi = k * hi := by
          cases k with
          | zero => omega
          | succ d => simp [Nat.succ_mul]
        have hkhi_lt : k * hi < n := by nlinarith
        omega
      ext x
      have h1 : x ∈ R₁ ↔ x ∈ insert ⟨n - ∑ y ∈ R₁, y.val, by omega⟩ R₁ ∧ x.val ≤ hi := by
        constructor
        · intro hx; exact ⟨Finset.mem_insert_of_mem hx, (Finset.mem_filter.mp (hR₁I hx)).2.2⟩
        · rintro ⟨hx, hle⟩
          rcases Finset.mem_insert.mp hx with rfl | hxR
          · exact absurd hle (not_le.mpr (hsum_gt R₁ hR₁'))
          · exact hxR
      have h2 : x ∈ R₂ ↔ x ∈ insert ⟨n - ∑ y ∈ R₂, y.val, by omega⟩ R₂ ∧ x.val ≤ hi := by
        constructor
        · intro hx; exact ⟨Finset.mem_insert_of_mem hx, (Finset.mem_filter.mp (hR₂I hx)).2.2⟩
        · rintro ⟨hx, hle⟩
          rcases Finset.mem_insert.mp hx with rfl | hxR
          · exact absurd hle (not_le.mpr (hsum_gt R₂ hR₂'))
          · exact hxR
      rw [h1, h2, hEq]
  -- Bound subI.card = Nat.choose I.card (k - 1) ≥ (n / (6k))^(k - 1) / k!
  have hchoose : ((n : ℝ) / (6 * (k : ℝ))) ^ (k - 1) / (Nat.factorial k : ℝ) ≤ (subI.card : ℝ) := by
    have hsub_eq : subI.card = Nat.choose I.card (k - 1) := Finset.card_powersetCard _ _
    rw [hsub_eq]
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hfac_pos]
    have hdesc : ∀ a b : ℕ, (a - b) ^ b ≤ Nat.descFactorial a b := by
      intro a b
      induction b with
      | zero => simp
      | succ d ih =>
        rw [Nat.descFactorial_succ, pow_succ]
        have h1 : (a - (d + 1)) ^ d ≤ (a - d) ^ d := Nat.pow_le_pow_left (by omega) d
        have h2 : a - (d + 1) ≤ a - d := by omega
        calc
          (a - (d + 1)) ^ d * (a - (d + 1))
              ≤ (a - d) ^ d * (a - d) := Nat.mul_le_mul h1 h2
          _ ≤ Nat.descFactorial a d * (a - d) := Nat.mul_le_mul_right _ ih
          _ = (a - d) * Nat.descFactorial a d := Nat.mul_comm _ _
    have hch_eq : Nat.choose I.card (k - 1) * Nat.factorial (k - 1) = Nat.descFactorial I.card (k - 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hfac_le : Nat.factorial (k - 1) ≤ Nat.factorial k := Nat.factorial_le (by omega)
    have hnat_le : (I.card - (k - 1)) ^ (k - 1) ≤ Nat.choose I.card (k - 1) * Nat.factorial k := by
      calc
        (I.card - (k - 1)) ^ (k - 1) ≤ Nat.descFactorial I.card (k - 1) := hdesc I.card (k - 1)
        _ = Nat.choose I.card (k - 1) * Nat.factorial (k - 1) := hch_eq.symm
        _ ≤ Nat.choose I.card (k - 1) * Nat.factorial k := Nat.mul_le_mul_left _ hfac_le
    have hbase : (n : ℝ) / (6 * (k : ℝ)) ≤ ((I.card - (k - 1) : ℕ) : ℝ) := by
      have h1 : n < 5 * k * (n / (5 * k)) + 5 * k := by
        have := Nat.div_add_mod n (5 * k)
        have hmod := Nat.mod_lt n (by omega : 0 < 5 * k)
        omega
      have h1r : (n : ℝ) ≤ 5 * (k : ℝ) * ((n / (5 * k) : ℕ) : ℝ) + 5 * (k : ℝ) := by
        exact_mod_cast h1.le
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hIc : k ≤ I.card := by
        have hdiv : 2 * k ≤ n / (5 * k) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5 * k)]
          nlinarith
        omega
      have hsub_r : ((I.card - (k - 1) : ℕ) : ℝ) = (I.card : ℝ) - ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : k - 1 ≤ I.card)
      have hI_r : ((n / (5 * k) : ℕ) : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_card
      have hk1_r : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
      have hn_r : 40 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_iff₀ (by positivity)]
      have hstep : 5 * (k : ℝ) * ((n / (5 * k) : ℕ) : ℝ) ≤ 5 * (k : ℝ) * (I.card : ℝ) :=
        mul_le_mul_of_nonneg_left hI_r (by positivity)
      have hstep2 : 6 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 6 * (k : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk1_r (by positivity)
      have hstep3 : 6 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) + 5 * (k : ℝ) ≤ (k : ℝ) * (I.card : ℝ) := by
        have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2k : 8 * (k : ℝ) ≤ (I.card : ℝ) := by
          have : 8 * k ≤ n / (5 * k) := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < 5 * k)]; nlinarith
          have : 8 * k ≤ I.card := this.trans hI_card
          exact_mod_cast this
        rw [hk1_eq]; nlinarith
      nlinarith
    calc
      ((n : ℝ) / (6 * (k : ℝ))) ^ (k - 1)
          ≤ ((I.card - (k - 1) : ℕ) : ℝ) ^ (k - 1) := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (Nat.choose I.card (k - 1) : ℝ) * (Nat.factorial k : ℝ) := by exact_mod_cast hnat_le
  exact hchoose.trans (by exact_mod_cast hmap_card)

/-- Upper bound on the Janson correlation sum `Δ` for `balancedFamily k n`. -/
lemma balancedFamily_delta_le {k n : ℕ} (hk : 2 ≤ k) {K : ℝ} (hK : 1 ≤ K) (hn : 40 * k ^ 2 ≤ n) :
    (∑ S ∈ balancedFamily k n,
        ∑ T ∈ (balancedFamily k n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, weightP k K i.val) ≤
      ((k : ℝ) * (8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
        (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by nlinarith : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h8 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 8 ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h8
  -- Pointwise upper bound on weightP k K x for x ∈ [n/(4k), n]
  let Pmax : ℝ := (8 * (k : ℝ) * K) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
    (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))
  have hPmax_nn : 0 ≤ Pmax := by dsimp only [Pmax]; positivity
  have hwt_le : ∀ x : Fin (n + 1), n / (4 * k) ≤ x.val → weightP k K x.val ≤ Pmax := by
    intro x hx
    have hx2 : 2 ≤ x.val := by
      have hdiv : 2 ≤ n / (4 * k) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)]; nlinarith
      omega
    have hxm : x.val ≤ n := Nat.lt_succ_iff.mp x.isLt
    have hle := weightP_le_formula (k := k) (K := K) x.val hx2
    have hlog_le : (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x.val)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < x.val)) (by exact_mod_cast hxm))
        (by positivity)
    have h8k_pos : (0 : ℝ) < (n : ℝ) / (8 * (k : ℝ)) := by positivity
    have hx_ge : (n : ℝ) / (8 * (k : ℝ)) ≤ (x.val : ℝ) := by
      have h1 : n < 4 * k * (n / (4 * k)) + 4 * k := by
        have := Nat.div_add_mod n (4 * k)
        have hmod := Nat.mod_lt n (by omega : 0 < 4 * k)
        omega
      have h1r : (n : ℝ) ≤ 4 * (k : ℝ) * (x.val : ℝ) + 4 * (k : ℝ) := by
        have h2 : n ≤ 4 * k * x.val + 4 * k := by
          have := Nat.mul_le_mul_left (4 * k) hx; omega
        exact_mod_cast h2
      have hx1 : (1 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.val)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hα_nonpos : -(((k : ℝ) - 1) / (k : ℝ)) ≤ 0 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) hk_pos.le
      linarith
    have hrpow_x : (x.val : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
        ((n : ℝ) / (8 * (k : ℝ))) ^ (-(((k : ℝ) - 1) / (k : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos h8k_pos hx_ge hα_nonpos
    have hdiv_rpow : ((n : ℝ) / (8 * (k : ℝ))) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
        (8 * (k : ℝ)) * (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
      rw [Real.div_rpow hn_pos.le (by positivity),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ)), div_inv_eq_mul]
      have h8k_le : (8 * (k : ℝ)) ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (8 * (k : ℝ)) ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [div_le_one hk_pos]; linarith
      rw [Real.rpow_one] at h8k_le
      nlinarith [Real.rpow_nonneg hn_pos.le (-(((k : ℝ) - 1) / (k : ℝ)))]
    have hstep : K * (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
        (x.val : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤ Pmax := by
      dsimp only [Pmax]
      have h1 : K * (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
          K * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith)
      have h2 := mul_le_mul h1 (hrpow_x.trans hdiv_rpow)
        (Real.rpow_nonneg (Nat.cast_nonneg x.val) _) (by positivity)
      linarith
    exact hle.trans hstep
  -- Pair set indexed by intersection size r ∈ Icc 1 (k - 1)
  let Pairs := (balancedFamily k n ×ˢ balancedFamily k n).filter
    (fun ST => ST.2 ≠ ST.1 ∧ ¬ Disjoint ST.1 ST.2)
  have hsum_pairs : (∑ S ∈ balancedFamily k n,
      ∑ T ∈ (balancedFamily k n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
        ∏ i ∈ S ∪ T, weightP k K i.val) =
      ∑ ST ∈ Pairs, ∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_filter]
  rw [hsum_pairs]
  -- Partition Pairs by r = (ST.1 ∩ ST.2).card ∈ Icc 1 (k - 1)
  let PairsR (r : ℕ) := Pairs.filter (fun ST => (ST.1 ∩ ST.2).card = r)
  have hPairs_union : Pairs = (Finset.Icc 1 (k - 1)).biUnion PairsR := by
    ext ST
    simp only [Finset.mem_biUnion, Finset.mem_Icc, PairsR, Finset.mem_filter]
    constructor
    · intro hST
      have hST_mem := (Finset.mem_filter.mp hST).1
      have ⟨hne, hnd⟩ := (Finset.mem_filter.mp hST).2
      have hS := (Finset.mem_filter.mp (Finset.mem_product.mp hST_mem).1).2
      have hT := (Finset.mem_filter.mp (Finset.mem_product.mp hST_mem).2).2
      have hpos : 1 ≤ (ST.1 ∩ ST.2).card := by
        rw [Nat.succ_le_iff, Finset.card_pos, Finset.nonempty_iff_ne_empty]
        intro h0; exact hnd (Finset.disjoint_iff_inter_eq_empty.mpr h0)
      have hlt : (ST.1 ∩ ST.2).card < k := by
        have hle : (ST.1 ∩ ST.2).card ≤ ST.1.card := Finset.card_le_card Finset.inter_subset_left
        rw [hS.1] at hle
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso; apply hne
          have h1 : ST.1 ∩ ST.2 = ST.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, hS.1])
          have h2 : ST.1 ∩ ST.2 = ST.2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, hT.1])
          rw [← h2, h1]
      exact ⟨(ST.1 ∩ ST.2).card, ⟨hpos, by omega⟩, hST, rfl⟩
    · rintro ⟨_, _, hST, _⟩; exact hST
  -- Count PairsR r ≤ (n + 1)^(2k - r - 2)
  have hPairsR_card : ∀ r ∈ Finset.Icc 1 (k - 1), (PairsR r).card ≤ (n + 1) ^ (2 * k - r - 2) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    -- Map each (S, T) ∈ PairsR r injectively to
    -- (R_ord : Fin r → Fin (n+1), S_ord : Fin (k - r - 1) → Fin (n+1), T_ord : Fin (k - r - 1) → Fin (n+1))
    let Code := (Fin r → Fin (n + 1)) × (Fin (k - r - 1) → Fin (n + 1)) × (Fin (k - r - 1) → Fin (n + 1))
    have hcode_card : Fintype.card Code = (n + 1) ^ (2 * k - r - 2) := by
      dsimp only [Code]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hsurj_code : ∀ ST ∈ PairsR r, ∃ c : Code,
        (∀ x : Fin (n + 1), x ∈ ST.1 ↔
          x ∈ Finset.univ.image c.1 ∨ x ∈ Finset.univ.image c.2.1 ∨
          x.val = n - (∑ i : Fin r, (c.1 i).val) - (∑ i : Fin (k - r - 1), (c.2.1 i).val)) ∧
        (∀ x : Fin (n + 1), x ∈ ST.2 ↔
          x ∈ Finset.univ.image c.1 ∨ x ∈ Finset.univ.image c.2.2 ∨
          x.val = n - (∑ i : Fin r, (c.1 i).val) - (∑ i : Fin (k - r - 1), (c.2.2 i).val)) := by
      intro ST hST
      have hST_P := (Finset.mem_filter.mp hST).1
      have hR_card : (ST.1 ∩ ST.2).card = r := (Finset.mem_filter.mp hST).2
      have hST_prod := (Finset.mem_filter.mp hST_P).1
      have hS := (Finset.mem_filter.mp (Finset.mem_product.mp hST_prod).1).2
      have hT := (Finset.mem_filter.mp (Finset.mem_product.mp hST_prod).2).2
      let R := ST.1 ∩ ST.2
      let Sdiff := ST.1 \ R
      let Tdiff := ST.2 \ R
      have hSdiff_card : Sdiff.card = k - r := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hS.1, hR_card]
      have hTdiff_card : Tdiff.card = k - r := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT.1, hR_card]
      have hSdiff_ne : Sdiff.Nonempty := Finset.card_pos.mp (by omega)
      have hTdiff_ne : Tdiff.Nonempty := Finset.card_pos.mp (by omega)
      let s0 := Sdiff.max' hSdiff_ne
      let t0 := Tdiff.max' hTdiff_ne
      have hs0 : s0 ∈ Sdiff := Finset.max'_mem Sdiff hSdiff_ne
      have ht0 : t0 ∈ Tdiff := Finset.max'_mem Tdiff hTdiff_ne
      let Srem := Sdiff.erase s0
      let Trem := Tdiff.erase t0
      have hSrem_card : Srem.card = k - r - 1 := by rw [Finset.card_erase_of_mem hs0, hSdiff_card]
      have hTrem_card : Trem.card = k - r - 1 := by rw [Finset.card_erase_of_mem ht0, hTdiff_card]
      let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
      let eS : Fin (k - r - 1) ≃ Srem := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSrem_card])).symm
      let eT : Fin (k - r - 1) ≃ Trem := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTrem_card])).symm
      let c1 : Fin r → Fin (n + 1) := fun i => (eR i).1
      let c2 : Fin (k - r - 1) → Fin (n + 1) := fun i => (eS i).1
      let c3 : Fin (k - r - 1) → Fin (n + 1) := fun i => (eT i).1
      have hc1_img : Finset.univ.image c1 = R := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, c1]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eR i).2, fun hx => ⟨eR.symm ⟨x, hx⟩, by simp⟩⟩
      have hc2_img : Finset.univ.image c2 = Srem := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, c2]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS i).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
      have hc3_img : Finset.univ.image c3 = Trem := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, c3]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eT i).2, fun hx => ⟨eT.symm ⟨x, hx⟩, by simp⟩⟩
      have hc1_inj : Function.Injective c1 := fun a b h => eR.injective (Subtype.ext h)
      have hc2_inj : Function.Injective c2 := fun a b h => eS.injective (Subtype.ext h)
      have hc3_inj : Function.Injective c3 := fun a b h => eT.injective (Subtype.ext h)
      have hS_sum : (∑ i : Fin r, (c1 i).val) + (∑ i : Fin (k - r - 1), (c2 i).val) + s0.val = n := by
        rw [← Finset.sum_image (fun _ _ _ _ h => hc1_inj h), hc1_img,
          ← Finset.sum_image (fun _ _ _ _ h => hc2_inj h), hc2_img]
        have h1 : (∑ x ∈ Srem, x.val) + s0.val = ∑ x ∈ Sdiff, x.val := by
          rw [add_comm, ← Finset.sum_insert (Finset.notMem_erase s0 Sdiff), Finset.insert_erase hs0]
        rw [add_assoc, h1, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_left]
        exact hS.2.1
      have hT_sum : (∑ i : Fin r, (c1 i).val) + (∑ i : Fin (k - r - 1), (c3 i).val) + t0.val = n := by
        rw [← Finset.sum_image (fun _ _ _ _ h => hc1_inj h), hc1_img,
          ← Finset.sum_image (fun _ _ _ _ h => hc3_inj h), hc3_img]
        have h1 : (∑ x ∈ Trem, x.val) + t0.val = ∑ x ∈ Tdiff, x.val := by
          rw [add_comm, ← Finset.sum_insert (Finset.notMem_erase t0 Tdiff), Finset.insert_erase ht0]
        rw [add_assoc, h1, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_right]
        exact hT.2.1
      refine ⟨(c1, c2, c3), ?_, ?_⟩
      · intro x
        have hs0_eq : n - (∑ i : Fin r, (c1 i).val) - (∑ i : Fin (k - r - 1), (c2 i).val) = s0.val := by omega
        rw [hc1_img, hc2_img, hs0_eq]
        have hST1 : ST.1 = R ∪ insert s0 Srem := by
          rw [Finset.insert_erase hs0, Finset.union_sdiff_of_subset Finset.inter_subset_left]
        conv_lhs => rw [hST1]
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h); exact Or.inl h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl h)
        · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl (Fin.ext h))
      · intro x
        have ht0_eq : n - (∑ i : Fin r, (c1 i).val) - (∑ i : Fin (k - r - 1), (c3 i).val) = t0.val := by omega
        rw [hc1_img, hc3_img, ht0_eq]
        have hST2 : ST.2 = R ∪ insert t0 Trem := by
          rw [Finset.insert_erase ht0, Finset.union_sdiff_of_subset Finset.inter_subset_right]
        conv_lhs => rw [hST2]
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h); exact Or.inl h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl h)
        · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl (Fin.ext h))
    let encode : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) → Code := fun ST =>
      if h : ST ∈ PairsR r then Classical.choose (hsurj_code ST h)
      else (fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ => ⟨0, Nat.zero_lt_succ n⟩)
    have henc_inj : Set.InjOn encode (PairsR r : Set _) := by
      intro ST₁ h1 ST₂ h2 hEq
      have h1' : ST₁ ∈ PairsR r := h1
      have h2' : ST₂ ∈ PairsR r := h2
      have hs1 := Classical.choose_spec (hsurj_code ST₁ h1')
      have hs2 := Classical.choose_spec (hsurj_code ST₂ h2')
      have hE : Classical.choose (hsurj_code ST₁ h1') = Classical.choose (hsurj_code ST₂ h2') := by
        dsimp only [encode] at hEq
        rw [dif_pos h1', dif_pos h2'] at hEq
        exact hEq
      ext x
      · rw [hs1.1 x, hs2.1 x, hE]
      · rw [hs1.2 x, hs2.2 x, hE]
    have hle : (PairsR r).card ≤ Fintype.card Code :=
      Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) henc_inj
    exact hle.trans (le_of_eq hcode_card)
  have hPairsR_disj : Set.PairwiseDisjoint (Finset.Icc 1 (k - 1) : Set ℕ) PairsR := by
    intro r₁ _ r₂ _ hne
    change Disjoint (PairsR r₁) (PairsR r₂)
    rw [Finset.disjoint_left]
    intro ST h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    exact hne (c1.symm.trans c2)
  -- Sum over r ∈ Icc 1 (k - 1)
  calc
    (∑ ST ∈ Pairs, ∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val)
        = ∑ r ∈ Finset.Icc 1 (k - 1), ∑ ST ∈ PairsR r, ∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val := by
          rw [hPairs_union, Finset.sum_biUnion hPairsR_disj]
    _ ≤ ∑ r ∈ Finset.Icc 1 (k - 1), ((n + 1 : ℝ) ^ (2 * k - r - 2) * Pmax ^ (2 * k - r)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hterm : ∀ ST ∈ PairsR r, (∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val) ≤ Pmax ^ (2 * k - r) := by
            intro ST hST
            have hST_P := (Finset.mem_filter.mp hST).1
            have hR_card := (Finset.mem_filter.mp hST).2
            have hST_prod := (Finset.mem_filter.mp hST_P).1
            have hS := (Finset.mem_filter.mp (Finset.mem_product.mp hST_prod).1).2
            have hT := (Finset.mem_filter.mp (Finset.mem_product.mp hST_prod).2).2
            have hunion_card : (ST.1 ∪ ST.2).card = 2 * k - r := by
              have := Finset.card_union_add_card_inter ST.1 ST.2
              rw [hS.1, hT.1, hR_card] at this
              omega
            calc
              ∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val
                  ≤ ∏ _i ∈ ST.1 ∪ ST.2, Pmax := by
                    refine Finset.prod_le_prod₀ (fun i _ => (weightP_bounds (by linarith) _).1) fun i hi => ?_
                    rcases Finset.mem_union.mp hi with h1 | h2
                    · exact hwt_le i (hS.2.2 i h1)
                    · exact hwt_le i (hT.2.2 i h2)
              _ = Pmax ^ (2 * k - r) := by rw [Finset.prod_const, hunion_card]
          calc
            ∑ ST ∈ PairsR r, ∏ i ∈ ST.1 ∪ ST.2, weightP k K i.val
                ≤ ∑ _ST ∈ PairsR r, Pmax ^ (2 * k - r) := Finset.sum_le_sum hterm
            _ = ((PairsR r).card : ℝ) * Pmax ^ (2 * k - r) := by simp
            _ ≤ (n + 1 : ℝ) ^ (2 * k - r - 2) * Pmax ^ (2 * k - r) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hPmax_nn _)
                exact_mod_cast hPairsR_card r hr
    _ ≤ ∑ _r ∈ Finset.Icc 1 (k - 1),
          ((8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
            (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
          have h2kr_le : 2 * k - r ≤ 2 * k := by omega
          have h2kr2_le : 2 * k - r - 2 ≤ 2 * k := by omega
          have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ n)
            linarith
          have hn1_pow : (n + 1 : ℝ) ^ (2 * k - r - 2) ≤ (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k - r - 2) := by
            calc
              (n + 1 : ℝ) ^ (2 * k - r - 2) ≤ (2 * (n : ℝ)) ^ (2 * k - r - 2) :=
                pow_le_pow_left₀ (by positivity) hn1_le _
              _ = (2 : ℝ) ^ (2 * k - r - 2) * (n : ℝ) ^ (2 * k - r - 2) := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k - r - 2) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h2kr2_le) (by positivity)
          have hPmax_pow : Pmax ^ (2 * k - r) ≤
              (8 * (k : ℝ) * K) ^ (2 * k) * (Real.log (n : ℝ)) ^ 2 *
                (n : ℝ) ^ (-(((2 * k - r : ℕ) : ℝ) * ((k : ℝ) - 1) / (k : ℝ))) := by
            dsimp only [Pmax]
            rw [mul_pow, mul_pow,
              ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) (2 * k - r),
              ← Real.rpow_mul (by linarith),
              ← Real.rpow_natCast ((n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))) (2 * k - r),
              ← Real.rpow_mul hn_pos.le]
            have h1 : (8 * (k : ℝ) * K) ^ (2 * k - r) ≤ (8 * (k : ℝ) * K) ^ (2 * k) :=
              pow_le_pow_right₀ (by nlinarith) h2kr_le
            have h2 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ) * ((2 * k - r : ℕ) : ℝ)) ≤
                (Real.log (n : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2]
              refine Real.rpow_le_rpow_of_exponent_le hlogn_ge1 ?_
              have hle : ((2 * k - r : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2kr_le
              have : (1 : ℝ) / (k : ℝ) * ((2 * k - r : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) * (2 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
              have hsimp : (1 : ℝ) / (k : ℝ) * (2 * (k : ℝ)) = 2 := by field_simp [hk_pos.ne']
              rw [Nat.cast_ofNat]
              exact this.trans (le_of_eq hsimp)
            have hexp : -(((k : ℝ) - 1) / (k : ℝ)) * ((2 * k - r : ℕ) : ℝ) =
                -(((2 * k - r : ℕ) : ℝ) * ((k : ℝ) - 1) / (k : ℝ)) := by ring
            rw [hexp]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
              (Real.rpow_nonneg hn_pos.le _)
          have hn_comb : (n : ℝ) ^ (2 * k - r - 2) *
              (n : ℝ) ^ (-(((2 * k - r : ℕ) : ℝ) * ((k : ℝ) - 1) / (k : ℝ))) ≤
              (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
            rw [← Real.rpow_natCast (n : ℝ) (2 * k - r - 2), ← Real.rpow_add hn_pos]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by nlinarith : 1 ≤ n)) ?_
            have hcast1 : ((2 * k - r : ℕ) : ℝ) = 2 * (k : ℝ) - (r : ℝ) := by
              rw [Nat.cast_sub (by omega : r ≤ 2 * k)]; push_cast; rfl
            have hcast2 : ((2 * k - r - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - (r : ℝ) - 2 := by
              have h1 : 2 ≤ 2 * k - r := by omega
              rw [Nat.cast_sub h1, hcast1]; norm_num
            rw [hcast1, hcast2]
            have hcalc : (2 * (k : ℝ) - (r : ℝ) - 2) + -((2 * (k : ℝ) - (r : ℝ)) * ((k : ℝ) - 1) / (k : ℝ)) =
                -((r : ℝ) / (k : ℝ)) := by
              field_simp [hk_pos.ne']; ring
            rw [hcalc]
            have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have : (1 : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
              div_le_div_of_nonneg_right hr1_r hk_pos.le
            linarith
          have hmul := mul_le_mul hn1_pow hPmax_pow (pow_nonneg hPmax_nn _) (by positivity)
          refine hmul.trans ?_
          calc
            (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k - r - 2) *
                ((8 * (k : ℝ) * K) ^ (2 * k) * (Real.log (n : ℝ)) ^ 2 *
                  (n : ℝ) ^ (-(((2 * k - r : ℕ) : ℝ) * ((k : ℝ) - 1) / (k : ℝ))))
                = ((8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) * (Real.log (n : ℝ)) ^ 2 *
                  ((n : ℝ) ^ (2 * k - r - 2) *
                    (n : ℝ) ^ (-(((2 * k - r : ℕ) : ℝ) * ((k : ℝ) - 1) / (k : ℝ)))) := by ring
            _ ≤ ((8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) * (Real.log (n : ℝ)) ^ 2 *
                  (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hn_comb (by positivity)
    _ = ((Finset.Icc 1 (k - 1)).card : ℝ) *
          (((8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
            (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) * (8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
          (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
          have hcard : ((Finset.Icc 1 (k - 1)).card : ℝ) ≤ (k : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : k - 1 + 1 - 1 ≤ k)
          have hmul := mul_le_mul_of_nonneg_right hcard (by positivity :
            0 ≤ ((8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
              (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))))
          linarith

/-! ### Elementary Stirling lower bound `t! ≥ (t / e)^t` -/

lemma factorial_ge_div_exp_pow (t : ℕ) :
    ((t : ℝ) / Real.exp 1) ^ t ≤ (Nat.factorial t : ℝ) := by
  have h1 : ((t : ℝ) ^ t / (Nat.factorial t : ℝ)) ≤ Real.exp (t : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
    have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
    exact (Finset.single_le_sum (f := fun i => (t : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hfac_pos] at h1
  linarith [mul_comm (Real.exp (t : ℝ)) (Nat.factorial t : ℝ)]

/-! ### Telescoping bound `∑_{n=N₀}^M 1/n^2 ≤ 1 / (N₀ - 1)` -/

lemma sum_inv_sq_le {N₀ M : ℕ} (hN₀ : 2 ≤ N₀) (hM : N₀ ≤ M) :
    (∑ n ∈ Finset.Icc N₀ M, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) := by
  have hstep : ∀ n ∈ Finset.Icc N₀ M,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans hN₀ (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
      linarith
    have hsub : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      field_simp [hnpos.ne', hn1pos.ne']; linarith
    rw [hsub]
    refine one_div_le_one_div_of_le (mul_pos hn1pos hnpos) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hnpos.le
  have htele : ∀ d : ℕ,
      (∑ n ∈ Finset.Icc N₀ (N₀ + d), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) =
        1 / ((N₀ - 1 : ℕ) : ℝ) - 1 / ((N₀ + d : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc N₀ (N₀ + (d + 1)) = insert (N₀ + (d + 1)) (Finset.Icc N₀ (N₀ + d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N₀ + (d + 1) ∉ Finset.Icc N₀ (N₀ + d) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hsub : N₀ + (d + 1) - 1 = N₀ + d := by omega
      rw [hsub]; ring
  have hM_eq : M = N₀ + (M - N₀) := by omega
  calc
    (∑ n ∈ Finset.Icc N₀ M, (1 : ℝ) / (n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc N₀ M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hstep
    _ = 1 / ((N₀ - 1 : ℕ) : ℝ) - 1 / ((N₀ + (M - N₀) : ℕ) : ℝ) := by
          conv_lhs => rw [hM_eq]
          exact htele (M - N₀)
    _ ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) := by
          have : 0 ≤ 1 / ((N₀ + (M - N₀) : ℕ) : ℝ) := by positivity
          linarith

/-! ### Main Erdős–Tetali (1990) assembly -/

set_option maxHeartbeats 1600000 in
lemma main_erdos_tetali (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let r : ℝ := (repCount k n (fun i => by classical exact decide (i.val ∈ A)) : ℝ)
        c₁ * Real.log (n : ℝ) ≤ r ∧ r ≤ c₂ * Real.log (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- Choose K large enough that balancedFamily μ ≥ 100 * log n
  let K : ℝ := 200 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ)
  have hK_ge1 : 1 ≤ K := by
    have hfac : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    dsimp only [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  let p : ℕ → ℝ := weightP k K
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := weightP_bounds (by linarith)
  -- Constants for upper bounds
  let C_top : ℝ := ((k + 1 : ℝ) ^ (k + 1) * (2 * (k : ℝ)) ^ k * K ^ k)
  have hC_top_ge1 : 1 ≤ C_top := by
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ k := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ K ^ k := one_le_pow₀ hK_ge1
    dsimp only [C_top]
    have h12 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ (k + 1) * (2 * (k : ℝ)) ^ k := by nlinarith
    nlinarith
  let C_Δ : ℝ := (k : ℝ) * (8 * (k : ℝ) * K) ^ (2 * k) * (2 : ℝ) ^ (2 * k)
  -- Choose threshold N₀ using asymptotic dominance of powers over logs
  have hlim1 : Tendsto (fun t : ℝ => Real.log t / t ^ (((k : ℝ) - 1) / (2 * (k : ℝ)))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by
      have : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      positivity)).tendsto_div_nhds_zero
  have hlim2 : Tendsto (fun t : ℝ => (Real.log t) ^ 2 / t ^ ((1 : ℝ) / (k : ℝ))) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))).tendsto_div_nhds_zero
    have hsq := h.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / (2 * (k : ℝ)))) 2, ← Real.rpow_mul ht.le]
    congr 2; ring
  have hlim3 : Tendsto (fun t : ℝ => Real.log t / t ^ ((1 : ℝ) / (4 * (k : ℝ)))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (4 * (k : ℝ)))).tendsto_div_nhds_zero
  -- Eventual conditions for large n
  have hev_p : ∀ᶠ t : ℝ in atTop,
      K * (Real.log t) ^ ((1 : ℝ) / (k : ℝ)) * t ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤ 1 / 2 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      hlim1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * K)))] with t ht1 ht2
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht1
    have hlog_ge1 : 1 ≤ Real.log t := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) ht1.le
    have hlog_rpow : (Real.log t) ^ ((1 : ℝ) / (k : ℝ)) ≤ Real.log t := by
      conv_rhs => rw [← Real.rpow_one (Real.log t)]
      refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
      rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
    have hpow_le : t ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤ t ^ (-(((k : ℝ) - 1) / (2 * (k : ℝ)))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) ?_
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have hpos : 0 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by positivity
      have h2 : ((k : ℝ) - 1) / (k : ℝ) = 2 * (((k : ℝ) - 1) / (2 * (k : ℝ))) := by ring
      linarith
    have ht2' : Real.log t * t ^ (-(((k : ℝ) - 1) / (2 * (k : ℝ)))) ≤ 1 / (2 * K) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]
      exact ht2.le
    calc
      K * (Real.log t) ^ ((1 : ℝ) / (k : ℝ)) * t ^ (-(((k : ℝ) - 1) / (k : ℝ)))
          ≤ K * Real.log t * t ^ (-(((k : ℝ) - 1) / (2 * (k : ℝ)))) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_rpow hK_pos.le
            exact mul_le_mul h1 hpow_le (Real.rpow_nonneg ht_pos.le _) (by positivity)
      _ = K * (Real.log t * t ^ (-(((k : ℝ) - 1) / (2 * (k : ℝ))))) := by ring
      _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left ht2' hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  have hev_Δ : ∀ᶠ t : ℝ in atTop, C_Δ * (Real.log t) ^ 2 * t ^ (-((1 : ℝ) / (k : ℝ))) ≤ 25 := by
    have hCΔ_pos : 0 < C_Δ := by dsimp only [C_Δ]; positivity
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hlim2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 25 / C_Δ))] with t ht1 ht2
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.rpow_neg ht_pos.le, mul_assoc, ← div_eq_mul_inv]
    have h2 : C_Δ * ((Real.log t) ^ 2 / t ^ ((1 : ℝ) / (k : ℝ))) < C_Δ * (25 / C_Δ) :=
      mul_lt_mul_of_pos_left ht2 hCΔ_pos
    have h3 : C_Δ * (25 / C_Δ) = 25 := by field_simp [hCΔ_pos.ne']
    linarith
  have hev_sub : ∀ᶠ t : ℝ in atTop,
      C_top * Real.log t * t ^ (-((1 : ℝ) / (k : ℝ))) ≤
        t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ)) := by
    have hC_pos : 0 < C_top := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hlim3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ) * C_top)))] with t ht1 ht2
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hpow_le : t ^ (-((1 : ℝ) / (k : ℝ))) ≤
        t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) * t ^ (-((1 : ℝ) / (4 * (k : ℝ)))) := by
      rw [← Real.rpow_add ht_pos]
      refine Real.rpow_le_rpow_of_exponent_le ht1.le ?_
      have : (1 : ℝ) / (2 * (k : ℝ)) + (1 : ℝ) / (4 * (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
        have hsum : (1 : ℝ) / (2 * (k : ℝ)) + (1 : ℝ) / (4 * (k : ℝ)) = 3 / (4 * (k : ℝ)) := by
          field_simp [hk_pos.ne']; ring
        rw [hsum, div_le_div_iff₀ (by positivity) hk_pos]; linarith
      linarith
    have ht2' : Real.log t * t ^ (-((1 : ℝ) / (4 * (k : ℝ)))) ≤ 1 / (2 * (k : ℝ) * C_top) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]; exact ht2.le
    calc
      C_top * Real.log t * t ^ (-((1 : ℝ) / (k : ℝ)))
          ≤ C_top * Real.log t * (t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) * t ^ (-((1 : ℝ) / (4 * (k : ℝ))))) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_pos.le (Real.log_nonneg ht1.le))
      _ = C_top * (Real.log t * t ^ (-((1 : ℝ) / (4 * (k : ℝ))))) * t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) := by
        ring
      _ ≤ C_top * (1 / (2 * (k : ℝ) * C_top)) * t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2' hC_pos.le)
          (Real.rpow_nonneg ht_pos.le _)
      _ = t ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ)) := by field_simp [hC_pos.ne']
  have hev_all := (hev_p.and (hev_Δ.and hev_sub)).and
    (eventually_gt_atTop (max 100 (max (40 * (k : ℝ) ^ 2) ((16 * (k : ℝ) ^ 2) ^ 2))))
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev_all
  let N₀ : ℕ := max 100 (max (40 * k ^ 2) (⌈T0⌉₊ + 1))
  have hN₀_ge : ∀ n : ℕ, N₀ ≤ n → T0 ≤ (n : ℝ) := fun n hn => by
    have h1 : ⌈T0⌉₊ + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : T0 ≤ (⌈T0⌉₊ : ℝ) := Nat.le_ceil T0
    have h3 : (⌈T0⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈T0⌉₊ ≤ n)
    linarith
  have hN₀_40 : 40 * k ^ 2 ≤ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₀_100 : 100 ≤ N₀ := le_max_left _ _
  -- Define the per-n bad events on Fin (n + 1) → Bool
  let tTop (n : ℕ) : ℕ := ⌈10 * Real.exp 1 * C_top * Real.log (n : ℝ)⌉₊
  let tSub : ℕ := 6 * k
  let BadLower (n : ℕ) (ω : Fin (n + 1) → Bool) : Prop :=
    (∑ S ∈ balancedFamily k n, if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) ≤
      (∑ S ∈ balancedFamily k n, ∏ i ∈ S, p i.val) / 4
  let BadUpperTop (n : ℕ) (ω : Fin (n + 1) → Bool) : Prop :=
    hasDisjointSets (supportFamily k n) (tTop n) ω
  let BadUpperSub (j n : ℕ) (ω : Fin (n + 1) → Bool) : Prop :=
    hasDisjointSets (supportFamily j n) tSub ω
  let Good (n : ℕ) (ω : Fin (n + 1) → Bool) : Prop :=
    ω ⟨0, Nat.zero_lt_succ n⟩ = false ∧
    (∀ h : 1 < n + 1, ω ⟨1, h⟩ = false) ∧
    ¬ BadLower n ω ∧
    ¬ BadUpperTop n ω ∧
    (∀ j ∈ Finset.Icc 2 (k - 1), ¬ BadUpperSub j n ω)
  -- Shared μ ≥ 100 * log n bound for all n ≥ N₀
  have hμ_ge_all : ∀ n : ℕ, N₀ ≤ n → 100 * Real.log (n : ℝ) ≤ ∑ S ∈ balancedFamily k n, ∏ i ∈ S, p i.val := by
    intro n hn
    have hT := hT0 (n : ℝ) (hN₀_ge n hn)
    have hn40 : 40 * k ^ 2 ≤ n := le_trans hN₀_40 hn
    have hn100 : 100 ≤ n := le_trans hN₀_100 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (n : ℝ) := by
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hwt_ge : ∀ x : Fin (n + 1), n / (4 * k) ≤ x.val →
        (K / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤ p x.val := by
      intro x hx
      have hx2 : 2 ≤ x.val := by
        have : 2 ≤ n / (4 * k) := by rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)]; nlinarith
        omega
      have hxm : (x.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
      have hx_pos : (0 : ℝ) < (x.val : ℝ) := by exact_mod_cast (by omega : 0 < x.val)
      have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log (x.val : ℝ) := by
        have h1 : (n : ℝ) / (8 * (k : ℝ)) ≤ (x.val : ℝ) := by
          have hnat : n ≤ 4 * k * x.val + 4 * k := by
            have := Nat.div_add_mod n (4 * k)
            have hmod := Nat.mod_lt n (by omega : 0 < 4 * k)
            have hmul := Nat.mul_le_mul_left (4 * k) hx
            omega
          have hr : (n : ℝ) ≤ 4 * (k : ℝ) * (x.val : ℝ) + 4 * (k : ℝ) := by exact_mod_cast hnat
          have hx1 : (1 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.val)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have h8k_sq : (8 * (k : ℝ)) ^ 2 ≤ (n : ℝ) := by
          have hgt : (16 * (k : ℝ) ^ 2) ^ 2 < (n : ℝ) :=
            lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hT.2
          have hk2_sq : 8 * (k : ℝ) ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
          have hsq := pow_le_pow_left₀ (by positivity) hk2_sq 2
          linarith
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (x.val : ℝ) := by
          have h1' : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (8 * (k : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hsq : (Real.sqrt (n : ℝ) * (8 * (k : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith
            nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ))]
          linarith
        calc
          Real.log (n : ℝ) / 2 = Real.log (Real.sqrt (n : ℝ)) := (Real.log_sqrt hn_pos.le).symm
          _ ≤ Real.log (x.val : ℝ) := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le
      have hlog_rpow : (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) / 2 ≤
          (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
        have h1 : (Real.log (n : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) ≤
            (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hlog_half (by positivity)
        have h2 : (Real.log (n : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) =
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.div_rpow (by linarith) (by norm_num) _
        have h2le : (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [div_le_one hk_pos]; linarith
        have hdiv : (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) / 2 ≤
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by positivity) h2le
        linarith
      have hpow_ge : (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) ≤
          (x.val : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
        refine Real.rpow_le_rpow_of_nonpos hx_pos hxm ?_
        have : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) hk_pos.le
        linarith
      dsimp only [p, weightP]
      rw [if_neg (not_lt.mpr hx2)]
      refine le_min ?_ ?_
      · have hle_half := hT.1.1
        have hnn : 0 ≤ K * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
            (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by positivity
        linarith
      · have h1 : (K / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
            K * (Real.log (x.val : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog_rpow hK_pos.le
          linarith
        exact mul_le_mul h1 hpow_ge (Real.rpow_nonneg hn_pos.le _) (by positivity)
    let pmin : ℝ := (K / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
      (n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))
    have hpmin_nn : 0 ≤ pmin := by dsimp only [pmin]; positivity
    have hterm_ge : ∀ S ∈ balancedFamily k n, pmin ^ k ≤ ∏ i ∈ S, p i.val := by
      intro S hS
      dsimp only [balancedFamily] at hS
      have hSprop := (Finset.mem_filter.mp hS).2
      calc
        pmin ^ k = ∏ _i ∈ S, pmin := by rw [Finset.prod_const, hSprop.1]
        _ ≤ ∏ i ∈ S, p i.val := Finset.prod_le_prod₀ (fun _ _ => hpmin_nn) fun i hi =>
          hwt_ge i (hSprop.2.2 i hi)
    have hpmin_pow : pmin ^ k = (K / 2) ^ k * Real.log (n : ℝ) * (n : ℝ) ^ (-((k : ℝ) - 1)) := by
      dsimp only [pmin]
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (by linarith),
        ← Real.rpow_natCast ((n : ℝ) ^ (-(((k : ℝ) - 1) / (k : ℝ)))) k,
        ← Real.rpow_mul hn_pos.le]
      have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
      have h2 : -(((k : ℝ) - 1) / (k : ℝ)) * (k : ℝ) = -((k : ℝ) - 1) := by field_simp [hk_pos.ne']
      rw [h1, h2, Real.rpow_one]
    have hcard_ge := balancedFamily_card_ge hk hn40
    have hprod_ge : ((n : ℝ) / (6 * (k : ℝ))) ^ (k - 1) / (Nat.factorial k : ℝ) * pmin ^ k =
        ((K / 2) ^ k / ((6 * (k : ℝ)) ^ (k - 1) * (Nat.factorial k : ℝ))) * Real.log (n : ℝ) := by
      rw [hpmin_pow, div_pow]
      have hn_cancel : (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (-((k : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
        rw [hcast, add_neg_cancel, Real.rpow_zero]
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.factorial_pos k)
      have h6k_ne : (6 * (k : ℝ)) ^ (k - 1) ≠ 0 := by positivity
      calc
        (n : ℝ) ^ (k - 1) / (6 * (k : ℝ)) ^ (k - 1) / (Nat.factorial k : ℝ) *
            ((K / 2) ^ k * Real.log (n : ℝ) * (n : ℝ) ^ (-((k : ℝ) - 1)))
            = ((K / 2) ^ k / ((6 * (k : ℝ)) ^ (k - 1) * (Nat.factorial k : ℝ))) * Real.log (n : ℝ) *
              ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ (-((k : ℝ) - 1))) := by
              field_simp [hfac_ne, h6k_ne]
        _ = _ := by rw [hn_cancel, mul_one]
    have hconst_ge : 100 ≤ (K / 2) ^ k / ((6 * (k : ℝ)) ^ (k - 1) * (Nat.factorial k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hK2 : K / 2 = 100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ) := by dsimp only [K]; ring
      rw [hK2]
      have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h1 : (100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ)) ^ k =
          (100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ)) *
            (100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ)) ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ d => simp [pow_succ']
      rw [h1]
      have hbase : 6 * (k : ℝ) ≤ 100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ) := by nlinarith
      have hpow : (6 * (k : ℝ)) ^ (k - 1) ≤ (100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ)) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hbase _
      have hlead : 100 * (Nat.factorial k : ℝ) ≤ 100 * (12 * (k : ℝ)) * (Nat.factorial k : ℝ) := by nlinarith
      have hmul := mul_le_mul hlead hpow (by positivity) (by positivity)
      linarith
    calc
      100 * Real.log (n : ℝ)
          ≤ ((K / 2) ^ k / ((6 * (k : ℝ)) ^ (k - 1) * (Nat.factorial k : ℝ))) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hconst_ge (by linarith)
      _ = ((n : ℝ) / (6 * (k : ℝ))) ^ (k - 1) / (Nat.factorial k : ℝ) * pmin ^ k := hprod_ge.symm
      _ ≤ ((balancedFamily k n).card : ℝ) * pmin ^ k :=
        mul_le_mul_of_nonneg_right hcard_ge (pow_nonneg hpmin_nn k)
      _ = ∑ _S ∈ balancedFamily k n, pmin ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ balancedFamily k n, ∏ i ∈ S, p i.val := Finset.sum_le_sum hterm_ge
  -- Prove probability bounds for every n ≥ N₀
  have hprob_lower : ∀ n : ℕ, N₀ ≤ n → prob p (n + 1) (BadLower n) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    intro n hn
    have hT := hT0 (n : ℝ) (hN₀_ge n hn)
    have hn40 : 40 * k ^ 2 ≤ n := le_trans hN₀_40 hn
    have hn100 : 100 ≤ n := le_trans hN₀_100 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (n : ℝ) := by
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hμ_ge := hμ_ge_all n hn
    -- Check Δ ≤ μ / 4
    have hΔ_le : (∑ S ∈ balancedFamily k n,
        ∑ T ∈ (balancedFamily k n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, p i.val) ≤ (∑ S ∈ balancedFamily k n, ∏ i ∈ S, p i.val) / 4 := by
      have h1 := balancedFamily_delta_le hk hK_ge1 hn40
      have h2 := hT.1.2.1
      have h3 : 25 ≤ (100 * Real.log (n : ℝ)) / 4 := by linarith
      exact h1.trans (h2.trans (h3.trans (div_le_div_of_nonneg_right hμ_ge (by norm_num))))
    have hjanson := janson_lower_tail hp (n + 1) (balancedFamily k n) hΔ_le
    refine hjanson.trans ?_
    have hexp_le : Real.exp (-(3 : ℝ) / 32 * ∑ S ∈ balancedFamily k n, ∏ i ∈ S, p i.val) ≤
        Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have h4 : Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      have hEq : Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [show -(4 : ℝ) * Real.log (n : ℝ) = -(4 * Real.log (n : ℝ)) by ring,
          Real.exp_neg, ← one_div, show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      rw [hEq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    exact hexp_le.trans h4
  have hprob_top : ∀ n : ℕ, N₀ ≤ n → prob p (n + 1) (BadUpperTop n) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    intro n hn
    have hn40 : 40 * k ^ 2 ≤ n := le_trans hN₀_40 hn
    have hn100 : 100 ≤ n := le_trans hN₀_100 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have h1 : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hdisj := prob_hasDisjointSets_le hp (n + 1) (supportFamily k n) (tTop n)
      (supportFamily_nonempty (by omega))
    have hμ_le : (∑ S ∈ supportFamily k n, ∏ i ∈ S, p i.val) ≤ C_top * Real.log (n : ℝ) := by
      have h1 := supportFamily_mu_le (k := k) (j := k) (m := n) hk (by omega) le_rfl hK_ge1 (by nlinarith)
      have hdiv1 : (k : ℝ) / (k : ℝ) = 1 := div_self hk_pos.ne'
      have hzero : -(((k : ℝ) - (k : ℝ)) / (k : ℝ)) = 0 := by ring
      rw [hdiv1, hzero, Real.rpow_one, Real.rpow_zero, mul_one] at h1
      exact h1
    have ht_ge : 10 * Real.exp 1 * C_top * Real.log (n : ℝ) ≤ (tTop n : ℝ) := Nat.le_ceil _
    have ht_pos : (0 : ℝ) < (tTop n : ℝ) := by
      have : 0 < 10 * Real.exp 1 * C_top * Real.log (n : ℝ) := by positivity
      linarith
    have hratio : (∑ S ∈ supportFamily k n, ∏ i ∈ S, p i.val) ^ tTop n / (Nat.factorial (tTop n) : ℝ) ≤
        (1 / 10 : ℝ) ^ tTop n := by
      have h1 : (∑ S ∈ supportFamily k n, ∏ i ∈ S, p i.val) ^ tTop n ≤
          (C_top * Real.log (n : ℝ)) ^ tTop n :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => (hp i.val).1) hμ_le _
      have h2 := factorial_ge_div_exp_pow (tTop n)
      have h3 : (C_top * Real.log (n : ℝ)) ^ tTop n / (Nat.factorial (tTop n) : ℝ) ≤
          (C_top * Real.log (n : ℝ)) ^ tTop n / ((tTop n : ℝ) / Real.exp 1) ^ tTop n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      have h4 : (C_top * Real.log (n : ℝ)) ^ tTop n / ((tTop n : ℝ) / Real.exp 1) ^ tTop n =
          (C_top * Real.log (n : ℝ) * Real.exp 1 / (tTop n : ℝ)) ^ tTop n := by
        rw [← div_pow, div_div_eq_mul_div]
      have h5 : C_top * Real.log (n : ℝ) * Real.exp 1 / (tTop n : ℝ) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith
      calc
        (∑ S ∈ supportFamily k n, ∏ i ∈ S, p i.val) ^ tTop n / (Nat.factorial (tTop n) : ℝ)
            ≤ (C_top * Real.log (n : ℝ)) ^ tTop n / (Nat.factorial (tTop n) : ℝ) :=
          div_le_div_of_nonneg_right h1 (by exact_mod_cast (Nat.factorial_pos _).le)
        _ ≤ (C_top * Real.log (n : ℝ) * Real.exp 1 / (tTop n : ℝ)) ^ tTop n := h4 ▸ h3
        _ ≤ (1 / 10 : ℝ) ^ tTop n := pow_le_pow_left₀ (by positivity) h5 _
    have h10_le : (1 / 10 : ℝ) ^ tTop n ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      have ht_log : 4 * Real.log (n : ℝ) ≤ (tTop n : ℝ) := by
        have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : 4 ≤ 10 * Real.exp 1 * C_top := by nlinarith
        nlinarith
      have h10_exp : Real.exp (-(tTop n : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
        have h1 : Real.exp (-(tTop n : ℝ)) ≤ Real.exp (-(4 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(4 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 4 := by
          rw [Real.exp_neg, ← one_div,
            show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]
        rw [h2] at h1
        refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
        have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (n : ℝ)]
      have hbase : (1 / 10 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hpow : (1 / 10 : ℝ) ^ tTop n ≤ Real.exp (-(tTop n : ℝ)) := by
        calc
          (1 / 10 : ℝ) ^ tTop n ≤ (Real.exp (-1)) ^ tTop n := pow_le_pow_left₀ (by norm_num) hbase _
          _ = Real.exp (-(tTop n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      exact hpow.trans h10_exp
    exact hdisj.trans (hratio.trans h10_le)
  have hprob_sub : ∀ n : ℕ, N₀ ≤ n → ∀ j ∈ Finset.Icc 2 (k - 1),
      prob p (n + 1) (BadUpperSub j n) ≤ 1 / (4 * (k : ℝ) * (n : ℝ) ^ 2) := by
    intro n hn j hj
    have hT := hT0 (n : ℝ) (hN₀_ge n hn)
    have hn40 : 40 * k ^ 2 ≤ n := le_trans hN₀_40 hn
    have hn100 : 100 ≤ n := le_trans hN₀_100 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk1 : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have h1 : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hdisj := prob_hasDisjointSets_le hp (n + 1) (supportFamily j n) tSub
      (supportFamily_nonempty (by omega))
    have hμ_le : (∑ S ∈ supportFamily j n, ∏ i ∈ S, p i.val) ≤
        (n : ℝ) ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ)) := by
      have h1 := supportFamily_mu_le (k := k) (j := j) (m := n) hk (by omega) (by omega) hK_ge1 (by nlinarith)
      have hC_le : ((j + 1 : ℝ) ^ (j + 1) * (2 * (k : ℝ)) ^ k * K ^ k) ≤ C_top := by
        dsimp only [C_top]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        have hbase : (j + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k + 1)
        exact (pow_le_pow_left₀ (by positivity) hbase _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have hlog_le : (Real.log (n : ℝ)) ^ ((j : ℝ) / (k : ℝ)) ≤ Real.log (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (Real.log (n : ℝ))]
        refine Real.rpow_le_rpow_of_exponent_le hlogn_ge1 ?_
        rw [div_le_one hk_pos]; exact_mod_cast (by omega : j ≤ k)
      have hn_le : (n : ℝ) ^ (-(((k : ℝ) - (j : ℝ)) / (k : ℝ))) ≤ (n : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        have hkj : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
          have : 1 + j ≤ k := by omega
          have hr : (1 : ℝ) + (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        have : (1 : ℝ) / (k : ℝ) ≤ ((k : ℝ) - (j : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hkj hk_pos.le
        linarith
      have h2 := h1.trans (mul_le_mul (mul_le_mul hC_le hlog_le (by positivity) (by positivity))
        hn_le (by positivity) (by positivity))
      exact h2.trans hT.1.2.2
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial tSub : ℝ) := by exact_mod_cast Nat.factorial_pos tSub
    have hpow_le : (∑ S ∈ supportFamily j n, ∏ i ∈ S, p i.val) ^ tSub / (Nat.factorial tSub : ℝ) ≤
        ((n : ℝ) ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ))) ^ tSub := by
      have h1 : (∑ S ∈ supportFamily j n, ∏ i ∈ S, p i.val) ^ tSub ≤
          ((n : ℝ) ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ))) ^ tSub :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => (hp i.val).1) hμ_le _
      exact (div_le_self (pow_nonneg (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => (hp i.val).1) _) hfac_ge1).trans h1
    have hfinal : ((n : ℝ) ^ (-((1 : ℝ) / (2 * (k : ℝ)))) / (2 * (k : ℝ))) ^ tSub ≤
        1 / (4 * (k : ℝ) * (n : ℝ) ^ 2) := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-((1 : ℝ) / (2 * (k : ℝ))))) tSub,
        ← Real.rpow_mul hn_pos.le]
      have hexp : -((1 : ℝ) / (2 * (k : ℝ))) * (tSub : ℝ) = -3 := by
        dsimp only [tSub]; push_cast; field_simp [hk_pos.ne']; ring
      rw [hexp, Real.rpow_neg hn_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h2k_pow : 4 * (k : ℝ) ≤ (2 * (k : ℝ)) ^ tSub := by
        have h1 : (2 * (k : ℝ)) ^ 2 ≤ (2 * (k : ℝ)) ^ tSub :=
          pow_le_pow_right₀ (by linarith) (by dsimp only [tSub]; omega)
        have h2 : 4 * (k : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        linarith
      have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [sq_nonneg (n : ℝ)]
      have hmul := mul_le_mul h2k_pow hn3 (by positivity) (by positivity)
      linarith [show (2 * (k : ℝ)) ^ tSub * (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * (2 * (k : ℝ)) ^ tSub by ring,
        show 4 * (k : ℝ) * (n : ℝ) ^ 2 = 4 * (k : ℝ) * (n : ℝ) ^ 2 by ring]
    exact hdisj.trans (hpow_le.trans hfinal)
  -- For every M ≥ N₀, show there exists ω : Fin (M + 1) → Bool satisfying Good n for all N₀ ≤ n ≤ M
  have hfin : ∀ M : ℕ, N₀ ≤ M → ∃ ω : Fin (M + 1) → Bool,
      ∀ n : ℕ, N₀ ≤ n → (hn : n ≤ M) →
        Good n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) := by
    intro M hM
    let AnyBad (ω : Fin (M + 1) → Bool) : Prop :=
      ω ⟨0, Nat.zero_lt_succ M⟩ = true ∨
      ω ⟨1, by omega⟩ = true ∨
      ∃ n ∈ Finset.Icc N₀ M,
        ∃ (hn : n ≤ M),
          BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i))
    have hprob_0 : prob p (M + 1) (fun ω => ω ⟨0, Nat.zero_lt_succ M⟩ = true) = 0 := by
      have h := prob_subset_eq (p := p) (M + 1) {⟨0, Nat.zero_lt_succ M⟩}
      have hev : (fun ω : Fin (M + 1) → Bool => ω ⟨0, Nat.zero_lt_succ M⟩ = true) =
          (fun ω : Fin (M + 1) → Bool => ∀ i ∈ ({⟨0, Nat.zero_lt_succ M⟩} : Finset (Fin (M + 1))), ω i = true) := by
        ext ω; simp
      rw [hev, h, Finset.prod_singleton]
      exact weightP_zero k K
    have hprob_1 : prob p (M + 1) (fun ω => ω ⟨1, by omega⟩ = true) = 0 := by
      have h := prob_subset_eq (p := p) (M + 1) {⟨1, by omega⟩}
      have hev : (fun ω : Fin (M + 1) → Bool => ω ⟨1, by omega⟩ = true) =
          (fun ω : Fin (M + 1) → Bool => ∀ i ∈ ({⟨1, by omega⟩} : Finset (Fin (M + 1))), ω i = true) := by
        ext ω; simp
      rw [hev, h, Finset.prod_singleton]
      exact weightP_one k K
    have hprob_n : ∀ n ∈ Finset.Icc N₀ M,
        prob p (M + 1) (fun ω => ∃ (hn : n ≤ M),
          BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i))) ≤
        1 / (n : ℝ) ^ 2 := by
      intro n hn
      have hnN0 : N₀ ≤ n := (Finset.mem_Icc.mp hn).1
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      have hcast : prob p (M + 1) (fun ω => ∃ (hn' : n ≤ M),
          BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn') i)) ∨
          BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn') i)) ∨
          ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn') i))) =
          prob p (n + 1) (fun ω => BadLower n ω ∨ BadUpperTop n ω ∨
            ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n ω) := by
        rw [← prob_castLE (Nat.succ_le_succ hnM)]
        congr 1; ext ω; simp [hnM]
      rw [hcast]
      have hunion3 : prob p (n + 1) (fun ω => BadLower n ω ∨ BadUpperTop n ω ∨
            ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n ω) ≤
          prob p (n + 1) (BadLower n) + prob p (n + 1) (BadUpperTop n) +
            ∑ j ∈ Finset.Icc 2 (k - 1), prob p (n + 1) (BadUpperSub j n) := by
        have h1 : prob p (n + 1) (fun ω => BadLower n ω ∨ BadUpperTop n ω ∨
              ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n ω) ≤
            prob p (n + 1) (BadLower n) + prob p (n + 1) (BadUpperTop n) +
              prob p (n + 1) (fun ω => ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n ω) := by
          unfold prob
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hw := prodWt_nonneg hp (n + 1) ω
          by_cases h1 : BadLower n ω <;> by_cases h2 : BadUpperTop n ω <;>
            by_cases h3 : ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n ω <;>
            simp only [h1, h2, h3, or_true, true_or, or_false, false_or, ↓reduceIte] <;> linarith
        linarith [prob_union_le hp (n + 1) (Finset.Icc 2 (k - 1)) (fun j => BadUpperSub j n)]
      have hsum_sub : (∑ j ∈ Finset.Icc 2 (k - 1), prob p (n + 1) (BadUpperSub j n)) ≤
          1 / (4 * (n : ℝ) ^ 2) := by
        calc
          ∑ j ∈ Finset.Icc 2 (k - 1), prob p (n + 1) (BadUpperSub j n)
              ≤ ∑ _j ∈ Finset.Icc 2 (k - 1), (1 / (4 * (k : ℝ) * (n : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun j hj => hprob_sub n hnN0 j hj
          _ = ((Finset.Icc 2 (k - 1)).card : ℝ) * (1 / (4 * (k : ℝ) * (n : ℝ) ^ 2)) := by simp
          _ ≤ (k : ℝ) * (1 / (4 * (k : ℝ) * (n : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : k - 1 + 1 - 2 ≤ k)
          _ = 1 / (4 * (n : ℝ) ^ 2) := by field_simp [hk_pos.ne']
      have h1 := hprob_lower n hnN0
      have h2 := hprob_top n hnN0
      linarith [show 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) ≤
        1 / (n : ℝ) ^ 2 by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have : 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) =
            3 / 4 * (1 / (n : ℝ) ^ 2) := by field_simp [hpos.ne']; ring
        rw [this]; nlinarith [one_div_pos.mpr hpos]]
    have hprob_any : prob p (M + 1) AnyBad < 1 := by
      have h1 : prob p (M + 1) AnyBad ≤
          prob p (M + 1) (fun ω => ω ⟨0, Nat.zero_lt_succ M⟩ = true) +
          prob p (M + 1) (fun ω => ω ⟨1, by omega⟩ = true) +
          prob p (M + 1) (fun ω => ∃ n ∈ Finset.Icc N₀ M, ∃ (hn : n ≤ M),
            BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
            BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
            ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i))) := by
        have hunion : ∀ (P Q R : (Fin (M + 1) → Bool) → Prop),
            prob p (M + 1) (fun ω => P ω ∨ Q ω ∨ R ω) ≤
              prob p (M + 1) P + prob p (M + 1) Q + prob p (M + 1) R := by
          intro P Q R
          unfold prob
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hw := prodWt_nonneg hp (M + 1) ω
          by_cases hP : P ω <;> by_cases hQ : Q ω <;> by_cases hR : R ω <;>
            simp [hP, hQ, hR] <;> linarith
        exact hunion _ _ _
      have h2 := prob_union_le hp (M + 1) (Finset.Icc N₀ M) (fun n ω => ∃ (hn : n ≤ M),
        BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
        BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
        ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)))
      have h3 : (∑ n ∈ Finset.Icc N₀ M, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) :=
        sum_inv_sq_le (by omega) hM
      have h4 : 1 / ((N₀ - 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < N₀ - 1))]
        exact_mod_cast (by omega : 1 < N₀ - 1)
      have hsum_le : (∑ n ∈ Finset.Icc N₀ M, prob p (M + 1) (fun ω => ∃ (hn : n ≤ M),
          BadLower n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          BadUpperTop n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)) ∨
          ∃ j ∈ Finset.Icc 2 (k - 1), BadUpperSub j n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)))) ≤
          ∑ n ∈ Finset.Icc N₀ M, (1 : ℝ) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum hprob_n
      linarith
    obtain ⟨ω, hω⟩ := exists_not_of_prob_lt_one (M + 1) hprob_any
    refine ⟨ω, fun n hnN0 hnM => ?_⟩
    dsimp only [AnyBad] at hω
    push Not at hω
    obtain ⟨h0, h1, hrest⟩ := hω
    have hgood := hrest n (Finset.mem_Icc.mpr ⟨hnN0, hnM⟩) hnM
    refine ⟨?_, ?_, hgood.1, hgood.2.1, hgood.2.2⟩
    · exact Bool.eq_false_iff.mpr h0
    · intro hlt; exact Bool.eq_false_iff.mpr h1
  -- Apply König compactness to obtain infinite A : Set ℕ
  obtain ⟨A, hA⟩ := konig_compactness N₀ Good hfin
  -- Deterministic bounds on repCount j m for j = 1, ..., k - 1 by induction on j
  let indA (n : ℕ) : Fin (n + 1) → Bool := fun i => by classical exact decide (i.val ∈ A)
  have hA0 : 0 ∉ A := by
    have h := (hA N₀ le_rfl).1
    simpa using h
  have hA1 : 1 ∉ A := by
    have h := (hA N₀ le_rfl).2.1 (by omega)
    simpa using h
  have hsub_bound : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → ∃ B : ℕ, ∀ m : ℕ, repCount j m (indA m) ≤ B := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hdk
      cases d with
      | zero =>
        -- Base case j = 1: at most 1 tuple (namely fun _ => ⟨m, _⟩)
        refine ⟨1, fun m => ?_⟩
        unfold repCount
        have hsub : (Finset.univ.filter (fun f : Fin 1 → Fin (m + 1) =>
            (∀ i, indA m (f i) = true) ∧ (∑ i : Fin 1, (f i).val) = m)) ⊆
            {fun _ => ⟨m, Nat.lt_succ_self m⟩} := by
          intro f hf
          rw [Finset.mem_singleton]
          ext i
          have hi0 : i = 0 := Fin.eq_zero i
          have hsum := (Finset.mem_filter.mp hf).2.2
          simp only [Fin.sum_univ_one] at hsum
          rw [hi0]; exact hsum
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      | succ d' =>
        obtain ⟨Bprev, hBprev⟩ := ih (by omega) (by omega)
        let B : ℕ := max ((N₀ + 1) ^ (d' + 2)) ((d' + 2) * ((d' + 2) * tSub) * Bprev)
        refine ⟨B, fun m => ?_⟩
        by_cases hm : m < N₀
        · have htriv : repCount (d' + 2) m (indA m) ≤ (m + 1) ^ (d' + 2) := by
            unfold repCount
            calc
              _ ≤ (Finset.univ : Finset (Fin (d' + 2) → Fin (m + 1))).card := Finset.card_filter_le _ _
              _ = (m + 1) ^ (d' + 2) := by simp
          exact htriv.trans ((Nat.pow_le_pow_left (by omega) _).trans (le_max_left _ _))
        · have hm_ge : N₀ ≤ m := not_lt.mp hm
          have hnd : ¬ hasDisjointSets (supportFamily (d' + 2) m) tSub (indA m) :=
            (hA m hm_ge).2.2.2.2 (d' + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have h0m : indA m ⟨0, Nat.zero_lt_succ m⟩ = false := by simp [indA, hA0]
          have h1m : ∀ h : 1 < m + 1, indA m ⟨1, h⟩ = false := fun _ => by simp [indA, hA1]
          have hcov := repCount_le_of_not_disjoint (j := d' + 2) (m := m) (t := tSub) (B := Bprev)
            (by omega) (indA m) h0m h1m hnd (fun m' hm' => by
              have heq : (fun i : Fin (m' + 1) => indA m (Fin.castLE (Nat.succ_le_succ hm') i)) = indA m' := by
                ext i; rfl
              rw [heq]; exact hBprev m')
          exact hcov.trans (le_max_right _ _)
  obtain ⟨Bkm1, hBkm1⟩ := hsub_bound (k - 1) (by omega) le_rfl
  -- Choose c₁ = 25, c₂ = k * k * (10 * e * C_top + 2) * max 1 Bkm1
  let c₁ : ℝ := 25
  let c₂ : ℝ := max 25 ((k : ℝ) * ((k : ℝ) * (10 * Real.exp 1 * C_top + 2)) * ((Bkm1 : ℝ) + 1))
  refine ⟨A, c₁, c₂, by norm_num [c₁], le_max_left _ _, N₀, by omega, fun n hn => ?_⟩
  dsimp only
  change c₁ * Real.log (n : ℝ) ≤ (repCount k n (indA n) : ℝ) ∧
    (repCount k n (indA n) : ℝ) ≤ c₂ * Real.log (n : ℝ)
  have hn40 : 40 * k ^ 2 ≤ n := le_trans hN₀_40 hn
  have hn100 : 100 ≤ n := le_trans hN₀_100 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h1 : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  constructor
  · -- Lower bound: repCount k n ≥ balancedFamily count > μ / 4 ≥ 25 * log n
    have hnotBad : ¬ BadLower n (indA n) := (hA n hn).2.2.1
    dsimp only [BadLower] at hnotBad
    push Not at hnotBad
    -- Each S ∈ balancedFamily k n present in indA n yields at least 1 ordered k-tuple summing to n
    have hbal_le_rep : (∑ S ∈ balancedFamily k n, if ∀ i ∈ S, indA n i = true then (1 : ℝ) else 0) ≤
        (repCount k n (indA n) : ℝ) := by
      rw [Finset.sum_boole]
      have hcard_le : ((balancedFamily k n).filter (fun S => ∀ i ∈ S, indA n i = true)).card ≤
          repCount k n (indA n) := by
        unfold repCount
        -- Map each S ∈ balancedFamily k n to an ordering eS : Fin k → Fin (n + 1) of S
        refine Finset.card_le_card_of_injOn
          (fun S =>
            if hS : S.card = k then
              fun i => ((Fintype.equivFinOfCardEq (α := S) (by rw [Fintype.card_coe, hS])).symm i).1
            else fun _ => ⟨0, Nat.zero_lt_succ n⟩) ?_ ?_
        · intro S hS
          have hS' : S ∈ (balancedFamily k n).filter (fun S => ∀ i ∈ S, indA n i = true) := hS
          have hSbal := (Finset.mem_filter.mp hS').1
          have hStrue := (Finset.mem_filter.mp hS').2
          dsimp only [balancedFamily] at hSbal
          have ⟨hScard, hSsum, _⟩ := (Finset.mem_filter.mp hSbal).2
          dsimp only
          simp only [hScard, ↓reduceDIte]
          let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (α := S) (by rw [Fintype.card_coe, hScard])).symm
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
          · intro i; exact hStrue (eS i).1 (eS i).2
          · have hinj : Function.Injective (fun i : Fin k => (eS i).1) :=
              fun a b h => eS.injective (Subtype.ext h)
            have himg : Finset.univ.image (fun i : Fin k => (eS i).1) = S := by
              ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS i).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
            rw [← Finset.sum_image (fun _ _ _ _ h => hinj h), himg]
            exact hSsum
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hS₁' : S₁ ∈ (balancedFamily k n).filter (fun S => ∀ i ∈ S, indA n i = true) := hS₁
          have hS₂' : S₂ ∈ (balancedFamily k n).filter (fun S => ∀ i ∈ S, indA n i = true) := hS₂
          have hS₁bal := (Finset.mem_filter.mp hS₁').1
          have hS₂bal := (Finset.mem_filter.mp hS₂').1
          dsimp only [balancedFamily] at hS₁bal hS₂bal
          have hS₁card := (Finset.mem_filter.mp hS₁bal).2.1
          have hS₂card := (Finset.mem_filter.mp hS₂bal).2.1
          simp only [hS₁card, hS₂card, ↓reduceDIte] at hEq
          let e₁ : Fin k ≃ S₁ := (Fintype.equivFinOfCardEq (α := S₁) (by rw [Fintype.card_coe, hS₁card])).symm
          let e₂ : Fin k ≃ S₂ := (Fintype.equivFinOfCardEq (α := S₂) (by rw [Fintype.card_coe, hS₂card])).symm
          have himg1 : Finset.univ.image (fun i : Fin k => (e₁ i).1) = S₁ := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (e₁ i).2, fun hx => ⟨e₁.symm ⟨x, hx⟩, by simp⟩⟩
          have himg2 : Finset.univ.image (fun i : Fin k => (e₂ i).1) = S₂ := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (e₂ i).2, fun hx => ⟨e₂.symm ⟨x, hx⟩, by simp⟩⟩
          rw [← himg1, ← himg2]
          exact congrArg (Finset.univ.image ·) hEq
      exact_mod_cast hcard_le
    -- Use shared μ ≥ 100 * log n bound
    have hμ_ge := hμ_ge_all n hn
    dsimp only [c₁]; linarith
  · -- Upper bound: repCount k n ≤ k * (k * tTop n) * Bkm1 ≤ c₂ * log n
    have hnd : ¬ hasDisjointSets (supportFamily k n) (tTop n) (indA n) := (hA n hn).2.2.2.1
    have h0n : indA n ⟨0, Nat.zero_lt_succ n⟩ = false := by simp [indA, hA0]
    have h1n : ∀ h : 1 < n + 1, indA n ⟨1, h⟩ = false := fun _ => by simp [indA, hA1]
    have hcov := repCount_le_of_not_disjoint (j := k) (m := n) (t := tTop n) (B := Bkm1)
      hk (indA n) h0n h1n hnd (fun m' hm' => by
        have heq : (fun i : Fin (m' + 1) => indA n (Fin.castLE (Nat.succ_le_succ hm') i)) = indA m' := by
          ext i; rfl
        rw [heq]; exact hBkm1 m')
    have hcov_r : (repCount k n (indA n) : ℝ) ≤ (k : ℝ) * ((k : ℝ) * (tTop n : ℝ)) * (Bkm1 : ℝ) := by
      exact_mod_cast hcov
    have ht_le : (tTop n : ℝ) ≤ (10 * Real.exp 1 * C_top + 2) * Real.log (n : ℝ) := by
      have h1 : (tTop n : ℝ) < 10 * Real.exp 1 * C_top * Real.log (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hc2_ge : (k : ℝ) * ((k : ℝ) * (10 * Real.exp 1 * C_top + 2)) * ((Bkm1 : ℝ) + 1) ≤ c₂ :=
      le_max_right _ _
    have hstep1 : (k : ℝ) * ((k : ℝ) * (tTop n : ℝ)) * (Bkm1 : ℝ) ≤
        (k : ℝ) * ((k : ℝ) * ((10 * Real.exp 1 * C_top + 2) * Real.log (n : ℝ))) * ((Bkm1 : ℝ) + 1) := by
      have h1 : (k : ℝ) * ((k : ℝ) * (tTop n : ℝ)) ≤
          (k : ℝ) * ((k : ℝ) * ((10 * Real.exp 1 * C_top + 2) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_le hk_pos.le) hk_pos.le
      exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg Bkm1) (by positivity)
    have hstep2 : (k : ℝ) * ((k : ℝ) * ((10 * Real.exp 1 * C_top + 2) * Real.log (n : ℝ))) * ((Bkm1 : ℝ) + 1) =
        ((k : ℝ) * ((k : ℝ) * (10 * Real.exp 1 * C_top + 2)) * ((Bkm1 : ℝ) + 1)) * Real.log (n : ℝ) := by
      ring
    have hstep3 : ((k : ℝ) * ((k : ℝ) * (10 * Real.exp 1 * C_top + 2)) * ((Bkm1 : ℝ) + 1)) * Real.log (n : ℝ) ≤
        c₂ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc2_ge (by linarith)
    linarith

end ErdosTetali1990Aux

theorem Conjectures.Goldbach.ErdosTetali1990KFoldAdditiveBasisLogRepresentations : (letI := Classical.propDecidable;
∀ k : ℕ, k ≥ 2 → ∃ A : Set ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∃ N₀ : ℕ, N₀ ≥ 2 ∧
  ∀ n : ℕ, n ≥ N₀ →
    let r : ℝ := (((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
      (fun f => (∀ i, (f i : ℕ) ∈ A) ∧ (∑ i : Fin k, (f i : ℕ)) = n)).card : ℝ)
    c₁ * Real.log (n : ℝ) ≤ r ∧ r ≤ c₂ * Real.log (n : ℝ)) := by
  let := Classical.propDecidable
  intro k hk
  obtain ⟨A, c₁, c₂, hc₁, hc₁₂, N₀, hN₀, hbound⟩ := ErdosTetali1990Aux.main_erdos_tetali k hk
  refine ⟨A, c₁, c₂, hc₁, hc₁₂, N₀, hN₀, fun n hn => ?_⟩
  have hb := hbound n hn
  have hcard :
      ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun f => (∀ i, (f i : ℕ) ∈ A) ∧ (∑ i : Fin k, (f i : ℕ)) = n)).card =
      ErdosTetali1990Aux.repCount k n (fun i => by classical exact decide (i.val ∈ A)) := by
    unfold ErdosTetali1990Aux.repCount
    refine Finset.card_bij (fun f _ => f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨fun i => by classical simp [hf.1 i], hf.2⟩
    · intro _ _ _ _ h; exact h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨f, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun i => by classical have := hf.1 i; simpa using this, hf.2⟩
  dsimp only at hb ⊢
  rw [hcard]
  exact hb


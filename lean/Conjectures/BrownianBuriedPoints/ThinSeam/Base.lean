import Mathlib

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Cantor space `Cant = ℕ → Bool`, base-256 embedding, and alternating jump set -/

abbrev Cant := ℕ → Bool

def alt : Cant := fun n => decide (n % 2 = 1)

def diffSet (x : Cant) : Set ℕ := { n : ℕ | x n ≠ alt n }

def isFin (x : Cant) : Prop := (diffSet x).Finite

def isInf (x : Cant) : Prop := (diffSet x).Infinite

lemma isInf_iff_not_isFin (x : Cant) : isInf x ↔ ¬ isFin x := Iff.rfl

def cEmb (x : Cant) : ℝ :=
  ∑' n : ℕ, (if x n then (255 : ℝ) else 0) * ((256 : ℝ)⁻¹) ^ (n + 1)

lemma summable_geom_256 : Summable (fun n : ℕ => (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => ((256 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : Summable (fun n : ℕ => ((256 : ℝ)⁻¹) ^ (n + 1)) := by
    simpa [pow_succ] using h.mul_right (256 : ℝ)⁻¹
  exact h1.mul_left 255

lemma tsum_geom_256 : ∑' n : ℕ, (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (n + 1) = 1 := by
  have h1 : ∑' n : ℕ, ((256 : ℝ)⁻¹) ^ n = (1 - (256 : ℝ)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (by norm_num)
  have h2 : ∑' n : ℕ, ((256 : ℝ)⁻¹) ^ (n + 1) = ((256 : ℝ)⁻¹) * (1 - (256 : ℝ)⁻¹)⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, h1]
  rw [tsum_mul_left, h2]
  norm_num

lemma summable_cEmb_term (x : Cant) :
    Summable (fun n : ℕ => (if x n then (255 : ℝ) else 0) * ((256 : ℝ)⁻¹) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by split_ifs <;> norm_num) (by positivity))
    (fun n => ?_) summable_geom_256
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs <;> norm_num

lemma cEmb_nonneg (x : Cant) : 0 ≤ cEmb x :=
  tsum_nonneg fun _ => mul_nonneg (by split_ifs <;> norm_num) (by positivity)

lemma cEmb_le_one (x : Cant) : cEmb x ≤ 1 := by
  rw [← tsum_geom_256]
  refine (summable_cEmb_term x).tsum_le_tsum (fun n => ?_) summable_geom_256
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs <;> norm_num

lemma cEmb_not (x : Cant) : cEmb (fun n => !(x n)) = 1 - cEmb x := by
  have hadd : cEmb x + cEmb (fun n => !(x n)) = 1 := by
    rw [cEmb, cEmb, ← (summable_cEmb_term x).tsum_add (summable_cEmb_term _), ← tsum_geom_256]
    congr 1
    ext n
    cases hx : x n <;> simp
  linarith

lemma continuous_cEmb : Continuous cEmb := by
  refine continuous_tsum (fun n => ?_) summable_geom_256 (fun n x => ?_)
  · have hc : Continuous (fun b : Bool => if b then (255 : ℝ) else 0) :=
      continuous_of_discreteTopology
    exact (hc.comp (continuous_apply n)).mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs <;> norm_num

lemma tsum_tail_256 (N : ℕ) :
    ∑' k : ℕ, (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (N + k + 1) = ((256 : ℝ)⁻¹) ^ N := by
  have h : ∀ k : ℕ, (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (N + k + 1) =
      ((256 : ℝ)⁻¹) ^ N * ((255 : ℝ) * ((256 : ℝ)⁻¹) ^ (k + 1)) := by
    intro k
    have : N + k + 1 = N + (k + 1) := by omega
    rw [this, pow_add]
    ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geom_256, mul_one]

lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun n => |f n|)) :
    |∑' n : ℕ, f n| ≤ ∑' n : ℕ, |f n| := by
  have h1 : Summable (fun n => ‖f n‖) := by simpa [Real.norm_eq_abs] using hf
  simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1

lemma abs_cEmb_sub_le_of_eq_lt {x y : Cant} {N : ℕ} (h : ∀ i < N, x i = y i) :
    |cEmb x - cEmb y| ≤ ((256 : ℝ)⁻¹) ^ N := by
  have hdiff : cEmb x - cEmb y =
      ∑' n : ℕ, ((if x n then (255 : ℝ) else 0) - (if y n then (255 : ℝ) else 0)) *
        ((256 : ℝ)⁻¹) ^ (n + 1) := by
    rw [cEmb, cEmb, ← (summable_cEmb_term x).tsum_sub (summable_cEmb_term y)]
    congr 1; ext n; ring
  rw [hdiff]
  have hsum : Summable (fun n : ℕ =>
      ((if x n then (255 : ℝ) else 0) - (if y n then (255 : ℝ) else 0)) *
        ((256 : ℝ)⁻¹) ^ (n + 1)) := by
    have := (summable_cEmb_term x).sub (summable_cEmb_term y)
    convert this using 1; ext n; ring
  have hshift : (∑' n : ℕ, ((if x n then (255 : ℝ) else 0) - (if y n then (255 : ℝ) else 0)) *
      ((256 : ℝ)⁻¹) ^ (n + 1)) =
      ∑' k : ℕ, ((if x (N + k) then (255 : ℝ) else 0) - (if y (N + k) then (255 : ℝ) else 0)) *
        ((256 : ℝ)⁻¹) ^ (N + k + 1) := by
    rw [← hsum.sum_add_tsum_nat_add N]
    have h0 : ∑ i ∈ Finset.range N,
        ((if x i then (255 : ℝ) else 0) - (if y i then (255 : ℝ) else 0)) *
          ((256 : ℝ)⁻¹) ^ (i + 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h i (Finset.mem_range.mp hi)]
      ring
    rw [h0, zero_add]
    congr 1; ext k
    have hk : k + N = N + k := Nat.add_comm k N
    rw [hk]
  rw [hshift, ← tsum_tail_256 N]
  have hsum_tail : Summable (fun k : ℕ => (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (N + k + 1)) :=
    summable_geom_256.comp_injective (add_right_injective N)
  have hsum_abs : Summable (fun k : ℕ =>
      |((if x (N + k) then (255 : ℝ) else 0) - (if y (N + k) then (255 : ℝ) else 0)) *
        ((256 : ℝ)⁻¹) ^ (N + k + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum_tail
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (N + k + 1))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (N + k + 1))
    cases x (N + k) <;> cases y (N + k) <;> norm_num
  calc
    |∑' k : ℕ, ((if x (N + k) then (255 : ℝ) else 0) - (if y (N + k) then (255 : ℝ) else 0)) *
        ((256 : ℝ)⁻¹) ^ (N + k + 1)|
        ≤ ∑' k : ℕ, |((if x (N + k) then (255 : ℝ) else 0) - (if y (N + k) then (255 : ℝ) else 0)) *
            ((256 : ℝ)⁻¹) ^ (N + k + 1)| :=
          abs_tsum_le hsum_abs
    _ ≤ ∑' k : ℕ, (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (N + k + 1) := by
          refine hsum_abs.tsum_le_tsum (fun k => ?_) hsum_tail
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (N + k + 1))]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (N + k + 1))
          cases x (N + k) <;> cases y (N + k) <;> norm_num

lemma cEmb_lt_of_first_diff {x y : Cant} {n : ℕ}
    (heq : ∀ i < n, x i = y i) (hx : x n = false) (hy : y n = true) :
    cEmb x < cEmb y := by
  have hdiff : cEmb y - cEmb x =
      (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (n + 1) +
        ∑' k : ℕ, ((if y (n + 1 + k) then (255 : ℝ) else 0) -
          (if x (n + 1 + k) then (255 : ℝ) else 0)) * ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1) := by
    have hsum : Summable (fun i : ℕ =>
        ((if y i then (255 : ℝ) else 0) - (if x i then (255 : ℝ) else 0)) *
          ((256 : ℝ)⁻¹) ^ (i + 1)) := by
      have := (summable_cEmb_term y).sub (summable_cEmb_term x)
      convert this using 1; ext i; ring
    have h1 : cEmb y - cEmb x =
        ∑' i : ℕ, ((if y i then (255 : ℝ) else 0) - (if x i then (255 : ℝ) else 0)) *
          ((256 : ℝ)⁻¹) ^ (i + 1) := by
      rw [cEmb, cEmb, ← (summable_cEmb_term y).tsum_sub (summable_cEmb_term x)]
      congr 1; ext i; ring
    rw [h1, ← hsum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range n,
        ((if y i then (255 : ℝ) else 0) - (if x i then (255 : ℝ) else 0)) *
          ((256 : ℝ)⁻¹) ^ (i + 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [heq i (Finset.mem_range.mp hi)]
      ring
    rw [h0, zero_add, hx, hy]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
    congr 1
    congr 1
    ext k
    have hk : k + (n + 1) = n + 1 + k := Nat.add_comm k (n + 1)
    rw [hk]
  have htail : -(∑' k : ℕ, (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1)) ≤
      ∑' k : ℕ, ((if y (n + 1 + k) then (255 : ℝ) else 0) -
        (if x (n + 1 + k) then (255 : ℝ) else 0)) * ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1) := by
    have hsum_t : Summable (fun k : ℕ => (255 : ℝ) * ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1)) :=
      summable_geom_256.comp_injective (add_right_injective (n + 1))
    have hsum_d : Summable (fun k : ℕ =>
        ((if y (n + 1 + k) then (255 : ℝ) else 0) -
          (if x (n + 1 + k) then (255 : ℝ) else 0)) * ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1)) := by
      have hsub := ((summable_cEmb_term y).sub (summable_cEmb_term x)).comp_injective
        (add_right_injective (n + 1))
      refine hsub.congr fun k => ?_
      dsimp only [Function.comp_apply]
      ring
    rw [← tsum_neg]
    refine hsum_t.neg.tsum_le_tsum (fun k => ?_) hsum_d
    have hpos : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (n + 1 + k + 1) := by positivity
    cases y (n + 1 + k) <;> cases x (n + 1 + k) <;> simp
  rw [tsum_tail_256 (n + 1)] at htail
  have hpos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (n + 1) := by positivity
  linarith

lemma cEmb_injective : Function.Injective cEmb := by
  intro x y hxy
  by_contra hne
  have hex : ∃ n, x n ≠ y n := by
    by_contra h; push Not at h; exact hne (funext h)
  let n := Nat.find hex
  have hn : x n ≠ y n := Nat.find_spec hex
  have hlt : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min hex hi)
  cases hx : x n <;> cases hy : y n
  · exact hn (hx.trans hy.symm)
  · exact ne_of_lt (cEmb_lt_of_first_diff hlt hx hy) hxy
  · exact ne_of_gt (cEmb_lt_of_first_diff (fun i hi => (hlt i hi).symm) hy hx) hxy
  · exact hn (hx.trans hy.symm)

lemma cEmb_lt_iff {x y : Cant} :
    cEmb x < cEmb y ↔ ∃ n, (∀ i < n, x i = y i) ∧ x n = false ∧ y n = true := by
  constructor
  · intro hlt
    have hne : x ≠ y := fun h => ne_of_lt hlt (congrArg cEmb h)
    have hex : ∃ n, x n ≠ y n := by
      by_contra h; push Not at h; exact hne (funext h)
    let n := Nat.find hex
    have hn : x n ≠ y n := Nat.find_spec hex
    have hprev : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min hex hi)
    cases hx : x n <;> cases hy : y n
    · exact (hn (hx.trans hy.symm)).elim
    · exact ⟨n, hprev, hx, hy⟩
    · have := cEmb_lt_of_first_diff (fun i hi => (hprev i hi).symm) hy hx
      linarith
    · exact (hn (hx.trans hy.symm)).elim
  · rintro ⟨n, heq, hx, hy⟩
    exact cEmb_lt_of_first_diff heq hx hy

/-! ### Alternating-diff jump function `hVal`, `prevWeight`, `nextWeight` -/

def prevWeight (x : Cant) (n : ℕ) : ℝ :=
  if h : ((Finset.range n).filter (fun i => x i ≠ alt i)).Nonempty then
    ((256 : ℝ)⁻¹) ^ (((Finset.range n).filter (fun i => x i ≠ alt i)).max' h + 3)
  else
    ((256 : ℝ)⁻¹) ^ 2

lemma prevWeight_pos (x : Cant) (n : ℕ) : 0 < prevWeight x n := by
  unfold prevWeight
  split_ifs <;> positivity

lemma prevWeight_le_base (x : Cant) (n : ℕ) : prevWeight x n ≤ ((256 : ℝ)⁻¹) ^ 2 := by
  unfold prevWeight
  split_ifs with h
  · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  · exact le_rfl

lemma prevWeight_congr {x y : Cant} {n : ℕ} (h : ∀ i < n, x i = y i) :
    prevWeight x n = prevWeight y n := by
  unfold prevWeight
  have hfilt : (Finset.range n).filter (fun i => x i ≠ alt i) =
      (Finset.range n).filter (fun i => y i ≠ alt i) := by
    refine Finset.filter_congr fun i hi => ?_
    rw [h i (Finset.mem_range.mp hi)]
  simp only [hfilt]

def jumpTerm (x : Cant) (n : ℕ) : ℝ :=
  if x n = alt n then 0
  else (if n % 2 = 0 then (1 : ℝ) else -1) * prevWeight x n

lemma jumpTerm_congr {x y : Cant} {n : ℕ} (h : ∀ i ≤ n, x i = y i) :
    jumpTerm x n = jumpTerm y n := by
  unfold jumpTerm
  rw [h n le_rfl, prevWeight_congr (fun i hi => h i (le_of_lt hi))]

lemma abs_jumpTerm_eq (x : Cant) (n : ℕ) :
    |jumpTerm x n| = if x n = alt n then 0 else prevWeight x n := by
  unfold jumpTerm
  split_ifs <;> simp [abs_of_pos (prevWeight_pos x n)]

private lemma prevMax_ge_of_diff_lt {x : Cant} {m n : ℕ} (hm : x m ≠ alt m) (hmn : m < n) :
    ∃ h : ((Finset.range n).filter (fun i => x i ≠ alt i)).Nonempty,
      m ≤ ((Finset.range n).filter (fun i => x i ≠ alt i)).max' h := by
  have hmem : m ∈ (Finset.range n).filter (fun i => x i ≠ alt i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hm⟩
  exact ⟨⟨m, hmem⟩, Finset.le_max' _ m hmem⟩

private lemma prevMax_strictMono_on_diff {x : Cant} {n₁ n₂ : ℕ}
    (h1 : x n₁ ≠ alt n₁) (h12 : n₁ < n₂)
    (hne1 : ((Finset.range n₁).filter (fun i => x i ≠ alt i)).Nonempty)
    (hne2 : ((Finset.range n₂).filter (fun i => x i ≠ alt i)).Nonempty) :
    ((Finset.range n₁).filter (fun i => x i ≠ alt i)).max' hne1 <
    ((Finset.range n₂).filter (fun i => x i ≠ alt i)).max' hne2 := by
  have hm1_lt : ((Finset.range n₁).filter (fun i => x i ≠ alt i)).max' hne1 < n₁ :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne1)).1
  have hmem : n₁ ∈ (Finset.range n₂).filter (fun i => x i ≠ alt i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h12, h1⟩
  exact lt_of_lt_of_le hm1_lt (Finset.le_max' _ n₁ hmem)

private lemma sum_abs_jumpTerm_gt_le {x : Cant} {n₀ : ℕ} (hn₀ : x n₀ ≠ alt n₀) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n₀ < n) :
    ∑ n ∈ F, |jumpTerm x n| ≤ (2 : ℝ) * ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by
  let F' := F.filter (fun n => x n ≠ alt n)
  have hsum_eq : ∑ n ∈ F, |jumpTerm x n| = ∑ n ∈ F', prevWeight x n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [abs_jumpTerm_eq]
    split_ifs with h1 h2 <;> simp_all
  rw [hsum_eq]
  let f : ℕ → ℕ := fun n =>
    if h : ((Finset.range n).filter (fun i => x i ≠ alt i)).Nonempty then
      ((Finset.range n).filter (fun i => x i ≠ alt i)).max' h
    else 0
  have hf_ge : ∀ n ∈ F', n₀ ≤ f n := by
    intro n hn
    have hlt : n₀ < n := hF n (Finset.mem_filter.mp hn).1
    obtain ⟨hne, hge⟩ := prevMax_ge_of_diff_lt hn₀ hlt
    simpa [f, hne] using hge
  have hf_pw : ∀ n ∈ F', prevWeight x n = ((256 : ℝ)⁻¹) ^ (f n + 3) := by
    intro n hn
    have hlt : n₀ < n := hF n (Finset.mem_filter.mp hn).1
    obtain ⟨hne, _⟩ := prevMax_ge_of_diff_lt hn₀ hlt
    simp [prevWeight, f, hne]
  have hf_inj : Set.InjOn f F' := by
    intro a ha b hb hab
    by_contra hne
    have hda : x a ≠ alt a := (Finset.mem_filter.mp ha).2
    have hdb : x b ≠ alt b := (Finset.mem_filter.mp hb).2
    have ha_gt : n₀ < a := hF a (Finset.mem_filter.mp ha).1
    have hb_gt : n₀ < b := hF b (Finset.mem_filter.mp hb).1
    obtain ⟨hnea, _⟩ := prevMax_ge_of_diff_lt hn₀ ha_gt
    obtain ⟨hneb, _⟩ := prevMax_ge_of_diff_lt hn₀ hb_gt
    have hab' : ((Finset.range a).filter (fun i => x i ≠ alt i)).max' hnea =
        ((Finset.range b).filter (fun i => x i ≠ alt i)).max' hneb := by
      simpa [f, hnea, hneb] using hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (prevMax_strictMono_on_diff hda hlt hnea hneb) hab'
    · exact ne_of_gt (prevMax_strictMono_on_diff hdb hgt hneb hnea) hab'
  have hsum_img : ∑ n ∈ F', prevWeight x n = ∑ m ∈ F'.image f, ((256 : ℝ)⁻¹) ^ (m + 3) := by
    rw [Finset.sum_image hf_inj]
    exact Finset.sum_congr rfl hf_pw
  rw [hsum_img]
  let M := (F'.image f).sup id + 1
  have hsub : F'.image f ⊆ (Finset.range M).image (fun k => n₀ + k) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hge := hf_ge n hn
    have hle : f n ≤ (F'.image f).sup id := Finset.le_sup (f := id) hm
    refine Finset.mem_image.mpr ⟨f n - n₀, Finset.mem_range.mpr (by omega), by omega⟩
  calc
    ∑ m ∈ F'.image f, ((256 : ℝ)⁻¹) ^ (m + 3)
        ≤ ∑ m ∈ (Finset.range M).image (fun k => n₀ + k), ((256 : ℝ)⁻¹) ^ (m + 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range M, ((256 : ℝ)⁻¹) ^ (n₀ + k + 3) := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
    _ = ((256 : ℝ)⁻¹) ^ (n₀ + 3) * ∑ k ∈ Finset.range M, ((256 : ℝ)⁻¹) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : n₀ + k + 3 = (n₀ + 3) + k := by omega
          rw [this, pow_add]
    _ ≤ ((256 : ℝ)⁻¹) ^ (n₀ + 3) * (∑' k : ℕ, ((256 : ℝ)⁻¹) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).sum_le_tsum
            (Finset.range M) (fun _ _ => by positivity)
    _ ≤ (2 : ℝ) * ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          have hpos : (0 : ℝ) ≤ ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by positivity
          nlinarith

lemma summable_abs_jumpTerm (x : Cant) : Summable (fun n => |jumpTerm x n|) := by
  by_cases hex : ∃ n, x n ≠ alt n
  · let n₀ := Nat.find hex
    have hn₀ : x n₀ ≠ alt n₀ := Nat.find_spec hex
    refine summable_of_sum_le (fun _ => abs_nonneg _) (c := (3 : ℝ)) fun F => ?_
    have hsplit : F = (F.filter (fun n => n ≤ n₀)) ∪ (F.filter (fun n => n₀ < n)) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn; by_cases h : n ≤ n₀ <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, lt_of_not_ge h⟩]
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hdisj : Disjoint (F.filter (fun n => n ≤ n₀)) (F.filter (fun n => n₀ < n)) := by
      refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
      have h1' : n ≤ n₀ := (Finset.mem_filter.mp h1).2
      have h2' : n₀ < n := (Finset.mem_filter.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ n ∈ F.filter (fun n => n ≤ n₀), |jumpTerm x n| ≤ 1 := by
      have hzero : ∀ n ∈ F.filter (fun n => n ≤ n₀), n ≠ n₀ → |jumpTerm x n| = 0 := by
        intro n hn hne
        have hlt : n < n₀ := lt_of_le_of_ne (Finset.mem_filter.mp hn).2 hne
        have heq : x n = alt n := not_not.mp (Nat.find_min hex hlt)
        simp [abs_jumpTerm_eq, heq]
      calc
        ∑ n ∈ F.filter (fun n => n ≤ n₀), |jumpTerm x n|
            ≤ ∑ n ∈ insert n₀ (F.filter (fun n => n ≤ n₀)), |jumpTerm x n| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
                (fun _ _ _ => abs_nonneg _)
        _ = |jumpTerm x n₀| := by
              rw [Finset.sum_eq_single n₀]
              · intro b hb hne
                exact hzero b (Finset.mem_of_mem_insert_of_ne hb hne) hne
              · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim
        _ ≤ 1 := by
              rw [abs_jumpTerm_eq]
              split_ifs
              · norm_num
              · linarith [prevWeight_le_base x n₀, (by norm_num : ((256 : ℝ)⁻¹) ^ 2 ≤ 1)]
    have h2 : ∑ n ∈ F.filter (fun n => n₀ < n), |jumpTerm x n| ≤
        2 * ((256 : ℝ)⁻¹) ^ (n₀ + 3) :=
      sum_abs_jumpTerm_gt_le hn₀ _ (fun _ h => (Finset.mem_filter.mp h).2)
    have h3 : ((256 : ℝ)⁻¹) ^ (n₀ + 3) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  · push Not at hex
    have h0 : (fun n => |jumpTerm x n|) = fun _ => 0 := by
      ext n; simp [abs_jumpTerm_eq, hex n]
    rw [h0]
    exact summable_zero

lemma summable_jumpTerm (x : Cant) : Summable (jumpTerm x) :=
  (summable_abs_jumpTerm x).of_abs

def hVal (x : Cant) : ℝ := (1 / 2 : ℝ) + ∑' n : ℕ, jumpTerm x n

lemma tsum_abs_jumpTerm_gt_le {x : Cant} {n₀ : ℕ} (hn₀ : x n₀ ≠ alt n₀) :
    ∑' k : ℕ, |jumpTerm x (n₀ + 1 + k)| ≤ 2 * ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by
  have hsum : Summable (fun k : ℕ => |jumpTerm x (n₀ + 1 + k)|) :=
    (summable_abs_jumpTerm x).comp_injective (add_right_injective (n₀ + 1))
  refine hsum.tsum_le_of_sum_le fun F => ?_
  have h1 : ∑ k ∈ F, |jumpTerm x (n₀ + 1 + k)| =
      ∑ n ∈ F.image (fun k => n₀ + 1 + k), |jumpTerm x n| := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
  rw [h1]
  refine sum_abs_jumpTerm_gt_le hn₀ _ fun n hn => ?_
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
  omega

lemma abs_tsum_jumpTerm_gt_le {x : Cant} {n₀ : ℕ} (hn₀ : x n₀ ≠ alt n₀) :
    |∑' k : ℕ, jumpTerm x (n₀ + 1 + k)| ≤ 2 * ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by
  have hsum : Summable (fun k : ℕ => |jumpTerm x (n₀ + 1 + k)|) :=
    (summable_abs_jumpTerm x).comp_injective (add_right_injective (n₀ + 1))
  exact le_trans (abs_tsum_le hsum) (tsum_abs_jumpTerm_gt_le hn₀)

lemma abs_hVal_sub_half_le (x : Cant) : |hVal x - 1 / 2| ≤ 2 * ((256 : ℝ)⁻¹) ^ 2 := by
  have hsub : hVal x - 1 / 2 = ∑' n : ℕ, jumpTerm x n := by unfold hVal; ring
  rw [hsub]
  by_cases hex : ∃ n, x n ≠ alt n
  · let n₀ := Nat.find hex
    have hn₀ : x n₀ ≠ alt n₀ := Nat.find_spec hex
    have hsplit := (summable_jumpTerm x).sum_add_tsum_nat_add (n₀ + 1)
    rw [← hsplit, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range n₀, jumpTerm x i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have heq : x i = alt i := not_not.mp (Nat.find_min hex (Finset.mem_range.mp hi))
      simp [jumpTerm, heq]
    rw [h0, zero_add]
    have htail := abs_tsum_jumpTerm_gt_le hn₀
    have hhead : |jumpTerm x n₀| ≤ ((256 : ℝ)⁻¹) ^ 2 := by
      rw [abs_jumpTerm_eq]
      simp only [hn₀, ↓reduceIte]
      exact prevWeight_le_base x n₀
    have hpow : ((256 : ℝ)⁻¹) ^ (n₀ + 3) ≤ ((256 : ℝ)⁻¹) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hconv : ∑' k : ℕ, jumpTerm x (k + (n₀ + 1)) = ∑' k : ℕ, jumpTerm x (n₀ + 1 + k) := by
      congr 1; ext k; congr 1; omega
    rw [hconv]
    calc
      |jumpTerm x n₀ + ∑' k : ℕ, jumpTerm x (n₀ + 1 + k)|
          ≤ |jumpTerm x n₀| + |∑' k : ℕ, jumpTerm x (n₀ + 1 + k)| := abs_add_le _ _
      _ ≤ ((256 : ℝ)⁻¹) ^ 2 + 2 * ((256 : ℝ)⁻¹) ^ 3 := by linarith
      _ ≤ 2 * ((256 : ℝ)⁻¹) ^ 2 := by norm_num
  · push Not at hex
    have h0 : (fun n => jumpTerm x n) = fun _ => 0 := by ext n; simp [jumpTerm, hex n]
    rw [h0, tsum_zero, abs_zero]
    positivity

def nextWeight (x : Cant) : ℝ :=
  if h : isFin x then
    if hne : h.toFinset.Nonempty then ((256 : ℝ)⁻¹) ^ (h.toFinset.max' hne + 3) else ((256 : ℝ)⁻¹) ^ 2
  else 0

lemma nextWeight_pos_of_isFin {x : Cant} (hx : isFin x) : 0 < nextWeight x := by
  unfold nextWeight
  simp only [hx, ↓reduceDIte]
  split_ifs <;> positivity

lemma nextWeight_nonneg (x : Cant) : 0 ≤ nextWeight x := by
  by_cases h : isFin x
  · exact le_of_lt (nextWeight_pos_of_isFin h)
  · simp [nextWeight, h]

lemma nextWeight_le_base (x : Cant) : nextWeight x ≤ ((256 : ℝ)⁻¹) ^ 2 := by
  unfold nextWeight
  split_ifs with h1 h2
  · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  · exact le_rfl
  · positivity

lemma nextWeight_eq_prevWeight_of_gt {q : Cant} (hq : isFin q) {N : ℕ}
    (hN : ∀ i ≥ N, q i = alt i) :
    nextWeight q = prevWeight q N := by
  unfold nextWeight prevWeight
  simp only [hq, ↓reduceDIte]
  have hfilt : hq.toFinset = (Finset.range N).filter (fun i => q i ≠ alt i) := by
    ext i
    simp only [Set.Finite.mem_toFinset, diffSet, Finset.mem_filter, Finset.mem_range]
    change q i ≠ alt i ↔ i < N ∧ q i ≠ alt i
    constructor
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hge
      exact hne (hN i (le_of_not_gt hge))
    · exact And.right
  simp only [hfilt]

lemma hVal_eq_sum_of_isFin {q : Cant} {N : ℕ} (hN : ∀ i ≥ N, q i = alt i) :
    hVal q = 1 / 2 + ∑ i ∈ Finset.range N, jumpTerm q i := by
  unfold hVal
  congr 1
  rw [← (summable_jumpTerm q).sum_add_tsum_nat_add N]
  have h0 : ∑' k : ℕ, jumpTerm q (k + N) = 0 := by
    have : (fun k : ℕ => jumpTerm q (k + N)) = fun _ => 0 := by
      ext k; simp [jumpTerm, hN (k + N) (by omega)]
    rw [this, tsum_zero]
  rw [h0, add_zero]

lemma exists_alt_bound_of_isFin {q : Cant} (hq : isFin q) (M : ℕ) :
    ∃ N ≥ M, ∀ i ≥ N, q i = alt i := by
  let N0 := if hne : hq.toFinset.Nonempty then hq.toFinset.max' hne + 1 else 0
  refine ⟨max N0 M, le_max_right _ _, fun i hi => ?_⟩
  by_contra hne
  have hmem : i ∈ hq.toFinset := hq.mem_toFinset.mpr hne
  have hneF : hq.toFinset.Nonempty := ⟨i, hmem⟩
  have hle : i ≤ hq.toFinset.max' hneF := Finset.le_max' _ i hmem
  have hN0_le : N0 ≤ max N0 M := le_max_left _ _
  have hN0_eq : N0 = hq.toFinset.max' hneF + 1 := by simp [N0, hneF]
  omega

lemma abs_hVal_sub_of_eq_lt_fin {q x : Cant} (hq : isFin q) {N : ℕ}
    (hN : ∀ i ≥ N, q i = alt i) (heq : ∀ i < N, x i = q i) (hne : x ≠ q) :
    ∃ n₀ : ℕ, N ≤ n₀ ∧ x n₀ ≠ alt n₀ ∧ (∀ i, N ≤ i → i < n₀ → x i = alt i) ∧
      |hVal x - (hVal q + (if n₀ % 2 = 0 then (1 : ℝ) else -1) * nextWeight q)| ≤
        2 * ((256 : ℝ)⁻¹) ^ (n₀ + 3) ∧
      nextWeight x ≤ ((256 : ℝ)⁻¹) ^ (n₀ + 3) := by
  have hex : ∃ n, x n ≠ q n := by
    by_contra h; push Not at h; exact hne (funext h)
  let n₀ := Nat.find hex
  have hn₀_ne : x n₀ ≠ q n₀ := Nat.find_spec hex
  have hN_le : N ≤ n₀ := by
    by_contra hlt
    exact hn₀_ne (heq n₀ (lt_of_not_ge hlt))
  have hn₀_alt : x n₀ ≠ alt n₀ := by rwa [hN n₀ hN_le] at hn₀_ne
  have hmid : ∀ i, N ≤ i → i < n₀ → x i = alt i := by
    intro i hiN hin₀
    have hxi : x i = q i := not_not.mp (Nat.find_min hex hin₀)
    rwa [hN i hiN] at hxi
  have hpw : prevWeight x n₀ = nextWeight q := by
    rw [nextWeight_eq_prevWeight_of_gt hq hN]
    unfold prevWeight
    have hfilt : (Finset.range n₀).filter (fun i => x i ≠ alt i) =
        (Finset.range N).filter (fun i => q i ≠ alt i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hin₀, hxi⟩
        by_cases hiN : i < N
        · exact ⟨hiN, by rwa [← heq i hiN]⟩
        · exact (hxi (hmid i (le_of_not_gt hiN) hin₀)).elim
      · rintro ⟨hiN, hqi⟩
        exact ⟨lt_of_lt_of_le hiN hN_le, by rwa [heq i hiN]⟩
    simp only [hfilt]
  have hdiff : hVal x - (hVal q + (if n₀ % 2 = 0 then (1 : ℝ) else -1) * nextWeight q) =
      ∑' k : ℕ, jumpTerm x (n₀ + 1 + k) := by
    rw [hVal, hVal_eq_sum_of_isFin hN, ← (summable_jumpTerm x).sum_add_tsum_nat_add (n₀ + 1),
      Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range n₀, jumpTerm x i = ∑ i ∈ Finset.range N, jumpTerm q i := by
      have h1 : Finset.range n₀ = Finset.range N ∪ Finset.Ico N n₀ := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range N) (Finset.Ico N n₀) := by
        refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
        have h1' := Finset.mem_range.mp h1
        have h2' := (Finset.mem_Ico.mp h2).1
        omega
      rw [h1, Finset.sum_union hd]
      have hA : ∑ i ∈ Finset.range N, jumpTerm x i = ∑ i ∈ Finset.range N, jumpTerm q i := by
        refine Finset.sum_congr rfl fun i hi => jumpTerm_congr fun j hj =>
          heq j (lt_of_le_of_lt hj (Finset.mem_range.mp hi))
      have hB : ∑ i ∈ Finset.Ico N n₀, jumpTerm x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        simp [jumpTerm, hmid i hi1 hi2]
      rw [hA, hB, add_zero]
    rw [hsplit]
    have hj : jumpTerm x n₀ = (if n₀ % 2 = 0 then (1 : ℝ) else -1) * nextWeight q := by
      simp [jumpTerm, hn₀_alt, hpw]
    rw [hj]
    have hconv : ∑' k : ℕ, jumpTerm x (k + (n₀ + 1)) = ∑' k : ℕ, jumpTerm x (n₀ + 1 + k) := by
      congr 1; ext k; congr 1; omega
    rw [hconv]
    ring
  refine ⟨n₀, hN_le, hn₀_alt, hmid, ?_, ?_⟩
  · rw [hdiff]
    exact abs_tsum_jumpTerm_gt_le hn₀_alt
  · by_cases hxf : isFin x
    · unfold nextWeight
      simp only [hxf, ↓reduceDIte]
      have hmem : n₀ ∈ hxf.toFinset := hxf.mem_toFinset.mpr hn₀_alt
      have hneF : hxf.toFinset.Nonempty := ⟨n₀, hmem⟩
      simp only [hneF, ↓reduceDIte]
      have hle : n₀ ≤ hxf.toFinset.max' hneF := Finset.le_max' _ n₀ hmem
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    · simp only [nextWeight, hxf, ↓reduceDIte]
      positivity

lemma abs_hVal_sub_of_eq_lt_diff {x y : Cant} {m N : ℕ}
    (hmN : m < N) (hmx : x m ≠ alt m) (heq : ∀ i < N, y i = x i) :
    |hVal y - hVal x| ≤ 4 * ((256 : ℝ)⁻¹) ^ (m + 3) ∧
    nextWeight y ≤ ((256 : ℝ)⁻¹) ^ (m + 3) := by
  have hmy : y m ≠ alt m := by rwa [heq m hmN]
  have hdiff : hVal y - hVal x =
      (∑' k : ℕ, jumpTerm y (m + 1 + k)) - (∑' k : ℕ, jumpTerm x (m + 1 + k)) := by
    unfold hVal
    rw [← (summable_jumpTerm y).sum_add_tsum_nat_add (m + 1),
      ← (summable_jumpTerm x).sum_add_tsum_nat_add (m + 1)]
    have hsum : ∑ i ∈ Finset.range (m + 1), jumpTerm y i =
        ∑ i ∈ Finset.range (m + 1), jumpTerm x i := by
      refine Finset.sum_congr rfl fun i hi => jumpTerm_congr fun j hj =>
        heq j (by have := Finset.mem_range.mp hi; omega)
    rw [hsum]
    have hcy : ∑' k : ℕ, jumpTerm y (k + (m + 1)) = ∑' k : ℕ, jumpTerm y (m + 1 + k) := by
      congr 1; ext k; congr 1; omega
    have hcx : ∑' k : ℕ, jumpTerm x (k + (m + 1)) = ∑' k : ℕ, jumpTerm x (m + 1 + k) := by
      congr 1; ext k; congr 1; omega
    rw [hcy, hcx]
    ring
  constructor
  · rw [hdiff]
    have h1 := abs_tsum_jumpTerm_gt_le hmy
    have h2 := abs_tsum_jumpTerm_gt_le hmx
    calc
      |(∑' k : ℕ, jumpTerm y (m + 1 + k)) - (∑' k : ℕ, jumpTerm x (m + 1 + k))|
          ≤ |∑' k : ℕ, jumpTerm y (m + 1 + k)| + |∑' k : ℕ, jumpTerm x (m + 1 + k)| :=
            abs_sub _ _
      _ ≤ 4 * ((256 : ℝ)⁻¹) ^ (m + 3) := by linarith
  · by_cases hyf : isFin y
    · unfold nextWeight
      simp only [hyf, ↓reduceDIte]
      have hmem : m ∈ hyf.toFinset := hyf.mem_toFinset.mpr hmy
      have hneF : hyf.toFinset.Nonempty := ⟨m, hmem⟩
      simp only [hneF, ↓reduceDIte]
      have hle : m ≤ hyf.toFinset.max' hneF := Finset.le_max' _ m hmem
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    · simp only [nextWeight, hyf, ↓reduceDIte]
      positivity

lemma exists_pow_inv_256_lt (c ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, c * ((256 : ℝ)⁻¹) ^ (m + 3) < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (c / ε)
  refine ⟨M, fun m hm => ?_⟩
  have h1 : (M : ℝ) ≤ (256 : ℝ) ^ (m + 3) := by
    have : M ≤ 256 ^ M := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by norm_num) M)
    exact_mod_cast le_trans this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (0 : ℝ) < (256 : ℝ) ^ (m + 3) := by positivity
  rw [inv_pow, mul_inv_lt_iff₀ h2]
  have h3 : c / ε < (256 : ℝ) ^ (m + 3) := lt_of_lt_of_le hM h1
  rw [div_lt_iff₀ hε] at h3
  linarith

/-! ### Base compact sets `D_base`, `Dplus_base`, `S_base`, `J_base` -/

def D_base : Set (Cant × ℝ) :=
  { p | (isInf p.1 ∧ p.2 = hVal p.1) ∨
        (isFin p.1 ∧ (p.2 = hVal p.1 - nextWeight p.1 ∨ p.2 = hVal p.1 + nextWeight p.1)) }

def Dplus_base : Set (Cant × ℝ) :=
  { p | (isInf p.1 ∧ p.2 = hVal p.1) ∨
        (isFin p.1 ∧ p.2 ∈ Set.Icc (hVal p.1 - nextWeight p.1) (hVal p.1 + nextWeight p.1)) }

def S_base : Set (Cant × ℝ) :=
  { p | isFin p.1 ∧ p.2 = hVal p.1 }

def J_base : Set (Cant × ℝ) := D_base ∪ S_base

lemma D_base_sub_Dplus_base : D_base ⊆ Dplus_base := by
  rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr ⟨h1, ?_, ?_⟩ <;> linarith [nextWeight_pos_of_isFin h1]
  · refine Or.inr ⟨h1, ?_, ?_⟩ <;> linarith [nextWeight_pos_of_isFin h1]

lemma S_base_sub_Dplus_base : S_base ⊆ Dplus_base := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  refine Or.inr ⟨h1, ?_, ?_⟩ <;> linarith [nextWeight_pos_of_isFin h1]

lemma D_base_disjoint_S_base : Disjoint D_base S_base := by
  refine Set.disjoint_left.mpr fun ⟨x, y⟩ hD hS => ?_
  rcases hD with ⟨hinf, _⟩ | ⟨hfin, hy | hy⟩
  · exact hinf hS.1
  · linarith [hS.2, nextWeight_pos_of_isFin hfin]
  · linarith [hS.2, nextWeight_pos_of_isFin hfin]

lemma Dplus_base_sub_strip : Dplus_base ⊆ Set.univ ×ˢ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rintro ⟨x, y⟩ h
  refine ⟨Set.mem_univ _, ?_⟩
  have h1 := abs_hVal_sub_half_le x
  have h2 := nextWeight_le_base x
  have h3 : (256 : ℝ)⁻¹ ^ 2 ≤ (1 / 1000 : ℝ) := by norm_num
  rcases h with ⟨_, hy⟩ | ⟨_, hy1, hy2⟩
  · dsimp only at hy; constructor <;> linarith [abs_le.mp h1]
  · dsimp only at hy1 hy2; constructor <;> linarith [abs_le.mp h1]

lemma Dplus_base_y_near_hVal {p : Cant × ℝ} (hp : p ∈ Dplus_base) :
    |p.2 - hVal p.1| ≤ nextWeight p.1 := by
  rcases hp with ⟨_, hy⟩ | ⟨_, hy1, hy2⟩
  · rw [hy, sub_self, abs_zero]; exact nextWeight_nonneg p.1
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma isOpen_cyl (x : Cant) (N : ℕ) : IsOpen { y : Cant | ∀ i < N, y i = x i } := by
  have heq : { y : Cant | ∀ i < N, y i = x i } =
      ⋂ i ∈ Finset.range N, (fun y : Cant => y i) ⁻¹' {x i} := by
    ext y; simp [Finset.mem_range]
  rw [heq]
  exact (Finset.range N).finite_toSet.isOpen_biInter fun i _ =>
    (isOpen_discrete _).preimage (continuous_apply i)

lemma isClosed_cyl (x : Cant) (N : ℕ) : IsClosed { y : Cant | ∀ i < N, y i = x i } := by
  have heq : { y : Cant | ∀ i < N, y i = x i } =
      ⋂ i ∈ Finset.range N, (fun y : Cant => y i) ⁻¹' {x i} := by
    ext y; simp [Finset.mem_range]
  rw [heq]
  exact isClosed_biInter fun i _ => (isClosed_discrete _).preimage (continuous_apply i)

lemma mem_nhds_cant_cyl {x : Cant} {U : Set Cant} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, { y : Cant | ∀ i < N, y i = x i } ⊆ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hU
  let N := hIfin.toFinset.sup id + 1
  refine ⟨N, fun y hy => hsub fun i hi => ?_⟩
  have hiN : i < N := by
    have : i ≤ hIfin.toFinset.sup id := Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hi)
    omega
  rw [hy i hiN]
  exact mem_of_mem_nhds (ht i)

lemma Dplus_near_of_isInf {x : Cant} (hinf : isInf x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ∈ Dplus_base, (∀ i < N, p.1 i = x i) → |p.2 - hVal x| < ε := by
  obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 5 ε hε
  have hex : ∃ m ≥ M, x m ≠ alt m := by
    by_contra h; push Not at h
    exact hinf ((Set.finite_lt_nat M).subset fun n hn => by
      by_contra hge; exact hn (h n (le_of_not_gt hge)))
  obtain ⟨m, hmM, hmx⟩ := hex
  refine ⟨m + 1, fun p hp hcyl => ?_⟩
  obtain ⟨h1, h2⟩ := abs_hVal_sub_of_eq_lt_diff (Nat.lt_succ_self m) hmx hcyl
  have h3 := Dplus_base_y_near_hVal hp
  have h4 := hM m hmM
  have htri : |p.2 - hVal x| ≤ |p.2 - hVal p.1| + |hVal p.1 - hVal x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (p.2 - hVal p.1) (hVal p.1 - hVal x)
  linarith

lemma Dplus_near_of_isFin {q : Cant} (hq : isFin q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∀ i ≥ N, q i = alt i) ∧
      ∀ p ∈ Dplus_base, (∀ i < N, p.1 i = q i) → p.1 ≠ q →
        (cEmb p.1 > cEmb q ∧ |p.2 - (hVal q + nextWeight q)| < ε) ∨
        (cEmb p.1 < cEmb q ∧ |p.2 - (hVal q - nextWeight q)| < ε) := by
  obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 3 ε hε
  obtain ⟨N, hNM, hN_alt⟩ := exists_alt_bound_of_isFin hq M
  refine ⟨N, hN_alt, fun p hp hcyl hne => ?_⟩
  obtain ⟨n₀, hNn₀, hn₀_alt, hmid, hdist, hnw⟩ := abs_hVal_sub_of_eq_lt_fin hq hN_alt hcyl hne
  have h3 := Dplus_base_y_near_hVal hp
  have h4 := hM n₀ (le_trans hNM hNn₀)
  have hfirst : ∀ i < n₀, p.1 i = q i := by
    intro i hin₀
    by_cases hiN : i < N
    · exact hcyl i hiN
    · rw [hmid i (le_of_not_gt hiN) hin₀, hN_alt i (le_of_not_gt hiN)]
  by_cases hpar : n₀ % 2 = 0
  · left
    have hq_val : q n₀ = false := by
      rw [hN_alt n₀ hNn₀]; simp [alt, hpar]
    have hp_val : p.1 n₀ = true := by
      have : p.1 n₀ ≠ false := by
        rwa [alt, show decide (n₀ % 2 = 1) = false by simp; omega] at hn₀_alt
      cases h : p.1 n₀ <;> simp_all
    refine ⟨cEmb_lt_of_first_diff (fun i hi => (hfirst i hi).symm) hq_val hp_val, ?_⟩
    simp only [hpar, ↓reduceIte, one_mul] at hdist
    have htri : |p.2 - (hVal q + nextWeight q)| ≤
        |p.2 - hVal p.1| + |hVal p.1 - (hVal q + nextWeight q)| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (p.2 - hVal p.1) (hVal p.1 - (hVal q + nextWeight q))
    linarith
  · right
    have hpar1 : n₀ % 2 = 1 := by omega
    have hq_val : q n₀ = true := by
      rw [hN_alt n₀ hNn₀]; simp [alt, hpar1]
    have hp_val : p.1 n₀ = false := by
      have : p.1 n₀ ≠ true := by
        rwa [alt, show decide (n₀ % 2 = 1) = true by simp [hpar1]] at hn₀_alt
      cases h : p.1 n₀ <;> simp_all
    refine ⟨cEmb_lt_of_first_diff hfirst hp_val hq_val, ?_⟩
    simp only [hpar, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] at hdist
    have htri : |p.2 - (hVal q - nextWeight q)| ≤
        |p.2 - hVal p.1| + |hVal p.1 - (hVal q - nextWeight q)| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (p.2 - hVal p.1) (hVal p.1 - (hVal q - nextWeight q))
    linarith

private lemma isClosed_of_sub_Dplus {E : Set (Cant × ℝ)}
    (hDsub : D_base ⊆ E) (hEsub : E ⊆ Dplus_base)
    (hfiber : ∀ q : Cant, isFin q → IsClosed { y : ℝ | (q, y) ∈ E }) :
    IsClosed E := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hnot
  by_cases hxf : isFin x
  · have hy_not_mem : y ∉ { t : ℝ | (x, t) ∈ E } := hnot
    have hopen_f : IsOpen { t : ℝ | (x, t) ∈ E }ᶜ := (hfiber x hxf).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_f y hy_not_mem
    have hy1 : |y - (hVal x - nextWeight x)| ≥ ε := by
      by_contra hlt; push Not at hlt
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hlt)
        (hDsub (Or.inr ⟨hxf, Or.inl rfl⟩))
    have hy2 : |y - (hVal x + nextWeight x)| ≥ ε := by
      by_contra hlt; push Not at hlt
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hlt)
        (hDsub (Or.inr ⟨hxf, Or.inr rfl⟩))
    obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hxf (half_pos hε)
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
        (Metric.ball_mem_nhds y (half_pos hε))) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hE'
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    by_cases heq : x' = x
    · subst heq
      exact hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith) hE'
    · rcases hnear (x', y') (hEsub hE') hx' heq with ⟨_, hd⟩ | ⟨_, hd⟩
      · have htri := abs_sub_le (hVal x + nextWeight x) y' y
        rw [abs_sub_comm (hVal x + nextWeight x) y, abs_sub_comm (hVal x + nextWeight x) y'] at htri
        dsimp only at hy' hd
        linarith
      · have htri := abs_sub_le (hVal x - nextWeight x) y' y
        rw [abs_sub_comm (hVal x - nextWeight x) y, abs_sub_comm (hVal x - nextWeight x) y'] at htri
        dsimp only at hy' hd
        linarith
  · have hinf : isInf x := hxf
    have hyne : y ≠ hVal x := fun h => hnot (hDsub (Or.inl ⟨hinf, h⟩))
    let ε := |y - hVal x| / 2
    have hε : 0 < ε := by
      have : 0 < |y - hVal x| := abs_pos.mpr (sub_ne_zero.mpr hyne)
      positivity
    obtain ⟨N, hnear⟩ := Dplus_near_of_isInf hinf hε
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
        (Metric.ball_mem_nhds y hε)) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hE'
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have hd := hnear (x', y') (hEsub hE') hx'
    have htri := abs_sub_le (hVal x) y' y
    rw [abs_sub_comm (hVal x) y, abs_sub_comm (hVal x) y'] at htri
    dsimp only [ε] at hy' hd
    linarith

lemma isClosed_D_base : IsClosed D_base := by
  refine isClosed_of_sub_Dplus subset_rfl D_base_sub_Dplus_base fun q hq => ?_
  have heq : { y : ℝ | (q, y) ∈ D_base } =
      {hVal q - nextWeight q} ∪ {hVal q + nextWeight q} := by
    ext y; simp [D_base, isInf_iff_not_isFin, hq]; tauto
  rw [heq]
  exact isClosed_singleton.union isClosed_singleton

lemma isClosed_Dplus_base : IsClosed Dplus_base := by
  refine isClosed_of_sub_Dplus D_base_sub_Dplus_base subset_rfl fun q hq => ?_
  have heq : { y : ℝ | (q, y) ∈ Dplus_base } =
      Set.Icc (hVal q - nextWeight q) (hVal q + nextWeight q) := by
    ext y; simp [Dplus_base, isInf_iff_not_isFin, hq]
  rw [heq]
  exact isClosed_Icc

lemma isClosed_J_base : IsClosed J_base := by
  refine isClosed_of_sub_Dplus Set.subset_union_left
    (Set.union_subset D_base_sub_Dplus_base S_base_sub_Dplus_base) fun q hq => ?_
  have heq : { y : ℝ | (q, y) ∈ J_base } =
      ({hVal q - nextWeight q} ∪ {hVal q + nextWeight q}) ∪ {hVal q} := by
    ext y; simp [J_base, D_base, S_base, isInf_iff_not_isFin, hq]; tauto
  rw [heq]
  exact (isClosed_singleton.union isClosed_singleton).union isClosed_singleton

lemma isCompact_D_base : IsCompact D_base :=
  (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_D_base
    (D_base_sub_Dplus_base.trans Dplus_base_sub_strip)

lemma isCompact_Dplus_base : IsCompact Dplus_base :=
  (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_Dplus_base Dplus_base_sub_strip

lemma isCompact_J_base : IsCompact J_base :=
  (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_J_base
    ((Set.union_subset D_base_sub_Dplus_base S_base_sub_Dplus_base).trans Dplus_base_sub_strip)

lemma countable_isFin : ({ x : Cant | isFin x }).Countable := by
  let f : { x : Cant | isFin x } → Finset ℕ := fun x => x.2.toFinset
  have hf : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    ext n
    by_cases hxn : x n = alt n
    · have hnot : n ∉ hx.toFinset := by simp [diffSet, hxn]
      rw [show hx.toFinset = hy.toFinset from hxy] at hnot
      have hyn : y n = alt n := by
        by_contra hne; exact hnot (hy.mem_toFinset.mpr hne)
      dsimp only; rw [hxn, hyn]
    · have hmem : n ∈ hx.toFinset := hx.mem_toFinset.mpr hxn
      rw [show hx.toFinset = hy.toFinset from hxy] at hmem
      have hyn : y n ≠ alt n := hy.mem_toFinset.mp hmem
      cases h1 : x n <;> cases h2 : y n <;> cases h3 : alt n <;> simp_all
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf)

lemma infinite_isFin : ({ x : Cant | isFin x }).Infinite := by
  let g : ℕ → Cant := fun k n => if n = k then !(alt k) else alt n
  have hg_in : ∀ k, g k ∈ { x : Cant | isFin x } := by
    intro k
    refine (Set.finite_singleton k).subset fun n hn => ?_
    by_contra hne
    have hne' : n ≠ k := hne
    have : g k n = alt n := by simp [g, hne']
    exact hn this
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have h1 := congrFun hab a
    simp only [g, ↓reduceIte, hne] at h1
    cases h : alt a <;> simp [h] at h1
  exact Set.infinite_of_injective_forall_mem hg_inj hg_in

lemma countable_S_base : S_base.Countable := by
  have heq : S_base = (fun x : Cant => (x, hVal x)) '' { x : Cant | isFin x } := by
    ext ⟨x, y⟩
    simp only [S_base, Set.mem_image, Prod.mk.injEq]
    change (isFin x ∧ y = hVal x) ↔ ∃ a, isFin a ∧ a = x ∧ hVal a = y
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨x, h1, rfl, rfl⟩
    · rintro ⟨x', hx', rfl, rfl⟩; exact ⟨hx', rfl⟩
  rw [heq]
  exact countable_isFin.image _

lemma infinite_S_base : S_base.Infinite := by
  have heq : S_base = (fun x : Cant => (x, hVal x)) '' { x : Cant | isFin x } := by
    ext ⟨x, y⟩
    simp only [S_base, Set.mem_image, Prod.mk.injEq]
    change (isFin x ∧ y = hVal x) ↔ ∃ a, isFin a ∧ a = x ∧ hVal a = y
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨x, h1, rfl, rfl⟩
    · rintro ⟨x', hx', rfl, rfl⟩; exact ⟨hx', rfl⟩
  rw [heq]
  exact infinite_isFin.image (fun _ _ _ _ h => congrArg Prod.fst h)

lemma not_countable_isInf : ¬ ({ x : Cant | isInf x }).Countable := by
  intro hinf_c
  have huniv : (Set.univ : Set Cant) = { x : Cant | isFin x } ∪ { x : Cant | isInf x } := by
    ext x; simp [isInf_iff_not_isFin]; tauto
  have hc : (Set.univ : Set Cant).Countable := huniv ▸ countable_isFin.union hinf_c
  have : Countable Cant := Set.countable_univ_iff.mp hc
  obtain ⟨f, hf⟩ := exists_surjective_nat Cant
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have := congrFun hn n
  cases hv : f n n <;> simp [hv] at this

lemma exists_fin_in_cyl (x : Cant) (N : ℕ) :
    ∃ q : Cant, isFin q ∧ (∀ i < N, q i = x i) ∧ (∀ i ≥ N, q i = alt i) := by
  refine ⟨fun i => if i < N then x i else alt i, ?_, fun i hi => by simp [hi],
    fun i hi => by simp [not_lt.mpr hi]⟩
  refine (Set.finite_lt_nat N).subset fun i hi => ?_
  by_contra hge
  have h1 : ¬ i < N := hge
  change (if i < N then x i else alt i) ≠ alt i at hi
  simp [h1] at hi

lemma exists_inf_in_cyl_parity (q : Cant) (N : ℕ) (even_first : Bool) :
    ∃ x : Cant, isInf x ∧ (∀ i < N, x i = q i) ∧
      ∃ n₀ ≥ N, (n₀ % 2 = 0 ↔ even_first = true) ∧
        x n₀ ≠ alt n₀ ∧ (∀ i, N ≤ i → i < n₀ → x i = alt i) := by
  let n₀ := if even_first then 2 * N else 2 * N + 1
  let x : Cant := fun i =>
    if i < N then q i
    else if i < n₀ then alt i
    else if i % 2 = n₀ % 2 then !(alt i)
    else alt i
  have hNn₀ : N ≤ n₀ := by dsimp only [n₀]; split_ifs <;> omega
  have hpar : n₀ % 2 = 0 ↔ even_first = true := by
    dsimp only [n₀]; cases even_first <;> simp
  have hn₀_alt : x n₀ ≠ alt n₀ := by
    have h1 : ¬ n₀ < N := by omega
    have h2 : ¬ n₀ < n₀ := lt_irrefl _
    simp only [x, h1, h2, ↓reduceIte]
    cases h : alt n₀ <;> simp
  have hinf : isInf x := by
    refine Set.infinite_of_injective_forall_mem (f := fun k => n₀ + 2 * k)
      (fun a b h => by dsimp only at h; omega) fun k => ?_
    have h1 : ¬ (n₀ + 2 * k) < N := by omega
    have h2 : ¬ (n₀ + 2 * k) < n₀ := by omega
    have h3 : (n₀ + 2 * k) % 2 = n₀ % 2 := by omega
    change x (n₀ + 2 * k) ≠ alt (n₀ + 2 * k)
    simp only [x, h1, h2, h3, ↓reduceIte]
    cases h : alt (n₀ + 2 * k) <;> simp
  refine ⟨x, hinf, fun i hi => by simp [x, hi], n₀, hNn₀, hpar, hn₀_alt, fun i hiN hin₀ => ?_⟩
  have h1 : ¬ i < N := by omega
  simp [x, h1, hin₀]

lemma closure_S_base : closure S_base = J_base := by
  refine subset_antisymm (isClosed_J_base.closure_subset_iff.mpr Set.subset_union_right) ?_
  rintro ⟨x, y⟩ (hD | hS)
  · rw [mem_closure_iff]
    intro U hU hmem
    rw [isOpen_prod_iff] at hU
    obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hsub⟩ := hU x y hmem
    obtain ⟨N₁, hcyl₁⟩ := mem_nhds_cant_cyl (hU₁.mem_nhds hxU₁)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₂ y hyU₂
    rcases hD with ⟨hinf, hy_eq⟩ | ⟨hfin, hy_eq | hy_eq⟩
    · dsimp only at hinf hy_eq; subst hy_eq
      obtain ⟨N₂, hnear⟩ := Dplus_near_of_isInf hinf hε
      obtain ⟨q, hqf, hq_eq, _⟩ := exists_fin_in_cyl x (max N₁ N₂)
      refine ⟨(q, hVal q), hsub ⟨hcyl₁ fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_left _ _)),
        hball ?_⟩, hqf, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact hnear (q, hVal q) (S_base_sub_Dplus_base ⟨hqf, rfl⟩)
        (fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_right _ _)))
    · dsimp only at hfin hy_eq; subst hy_eq
      obtain ⟨N₂, hN₂_alt, hnear⟩ := Dplus_near_of_isFin hfin hε
      let N := max N₁ N₂
      let n₀ := 2 * N + 1
      let q : Cant := fun i => if i = n₀ then !(alt n₀) else x i
      have hqf : isFin q := by
        refine (hfin.union (Set.finite_singleton n₀)).subset fun i hi => ?_
        by_cases hin : i = n₀
        · exact Or.inr hin
        · left
          change x i ≠ alt i
          change q i ≠ alt i at hi
          simpa [q, hin] using hi
      have hq_eq : ∀ i < N, q i = x i := fun i hi => by
        have : i ≠ n₀ := by omega
        simp [q, this]
      have hq_ne : q ≠ x := by
        intro h
        have h1 := congrFun h n₀
        simp only [q, ↓reduceIte] at h1
        rw [hN₂_alt n₀ (by omega)] at h1
        cases hv : alt n₀ <;> simp [hv] at h1
      have hq_lt : cEmb q < cEmb x := by
        have hpar : n₀ % 2 = 1 := by omega
        have hx_val : x n₀ = true := by rw [hN₂_alt n₀ (by omega)]; simp [alt, hpar]
        have hq_val : q n₀ = false := by simp [q, alt, hpar]
        refine cEmb_lt_of_first_diff (fun i hi => ?_) hq_val hx_val
        have : i ≠ n₀ := by omega
        simp [q, this]
      have hdist : |hVal q - (hVal x - nextWeight x)| < ε := by
        rcases hnear (q, hVal q) (S_base_sub_Dplus_base ⟨hqf, rfl⟩)
            (fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_right _ _))) hq_ne with
          ⟨hgt, _⟩ | ⟨_, hd⟩
        · linarith
        · exact hd
      refine ⟨(q, hVal q), hsub ⟨hcyl₁ fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_left _ _)),
        hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hdist)⟩, hqf, rfl⟩
    · dsimp only at hfin hy_eq; subst hy_eq
      obtain ⟨N₂, hN₂_alt, hnear⟩ := Dplus_near_of_isFin hfin hε
      let N := max N₁ N₂
      let n₀ := 2 * N
      let q : Cant := fun i => if i = n₀ then !(alt n₀) else x i
      have hqf : isFin q := by
        refine (hfin.union (Set.finite_singleton n₀)).subset fun i hi => ?_
        by_cases hin : i = n₀
        · exact Or.inr hin
        · left
          change x i ≠ alt i
          change q i ≠ alt i at hi
          simpa [q, hin] using hi
      have hq_eq : ∀ i < N, q i = x i := fun i hi => by
        have : i ≠ n₀ := by omega
        simp [q, this]
      have hq_ne : q ≠ x := by
        intro h
        have h1 := congrFun h n₀
        simp only [q, ↓reduceIte] at h1
        rw [hN₂_alt n₀ (by omega)] at h1
        cases hv : alt n₀ <;> simp [hv] at h1
      have hq_gt : cEmb x < cEmb q := by
        have hpar : n₀ % 2 = 0 := by omega
        have hx_val : x n₀ = false := by rw [hN₂_alt n₀ (by omega)]; simp [alt, hpar]
        have hq_val : q n₀ = true := by simp [q, alt, hpar]
        refine cEmb_lt_of_first_diff (fun i hi => ?_) hx_val hq_val
        have : i ≠ n₀ := by omega
        simp [q, this]
      have hdist : |hVal q - (hVal x + nextWeight x)| < ε := by
        rcases hnear (q, hVal q) (S_base_sub_Dplus_base ⟨hqf, rfl⟩)
            (fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_right _ _))) hq_ne with
          ⟨_, hd⟩ | ⟨hlt, _⟩
        · exact hd
        · linarith
      refine ⟨(q, hVal q), hsub ⟨hcyl₁ fun i hi => hq_eq i (lt_of_lt_of_le hi (le_max_left _ _)),
        hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hdist)⟩, hqf, rfl⟩
  · exact subset_closure hS

lemma isGδ_compl_Dplus_diff_S_base : IsGδ (Dplus_base \ S_base)ᶜ := by
  have heq : (Dplus_base \ S_base)ᶜ =
      D_baseᶜ ∩ ⋂ q : { x : Cant | isFin x }, ⋂ k : ℕ,
        ({q.1} ×ˢ (Set.Icc (hVal q.1 - nextWeight q.1) (hVal q.1 - nextWeight q.1 / (k + 2)) ∪
          Set.Icc (hVal q.1 + nextWeight q.1 / (k + 2)) (hVal q.1 + nextWeight q.1)))ᶜ := by
    ext ⟨x, y⟩
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hnot
      refine ⟨fun hD => hnot ⟨D_base_sub_Dplus_base hD,
          fun hS => Set.disjoint_left.mp D_base_disjoint_S_base hD hS⟩,
        fun q k ⟨hxq, hy⟩ => ?_⟩
      subst hxq
      have hw : 0 < nextWeight q.1 := nextWeight_pos_of_isFin q.2
      have hdiv : 0 < nextWeight q.1 / ((k : ℝ) + 2) := by positivity
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot ⟨Or.inr ⟨q.2, h1, by linarith⟩, fun hS => by linarith [hS.2]⟩
      · exact hnot ⟨Or.inr ⟨q.2, by linarith, h2⟩, fun hS => by linarith [hS.2]⟩
    · rintro ⟨hnotD, hnotI⟩ ⟨hDp, hnotS⟩
      rcases hDp with ⟨hinf, hy⟩ | ⟨hfin, hy1, hy2⟩
      · exact hnotD (Or.inl ⟨hinf, hy⟩)
      · have hyne : y ≠ hVal x := fun h => hnotS ⟨hfin, h⟩
        have hw : 0 < nextWeight x := nextWeight_pos_of_isFin hfin
        rcases lt_or_gt_of_ne hyne with hlt | hgt
        · obtain ⟨k, hk⟩ := exists_nat_gt (nextWeight x / (hVal x - y))
          have hsub : 0 < hVal x - y := sub_pos.mpr hlt
          have hstep : nextWeight x / ((k : ℝ) + 2) < hVal x - y := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : nextWeight x < (k : ℝ) * (hVal x - y) := (div_lt_iff₀ hsub).mp hk
            nlinarith
          exact hnotI ⟨x, hfin⟩ k ⟨rfl, Or.inl ⟨hy1, by linarith⟩⟩
        · obtain ⟨k, hk⟩ := exists_nat_gt (nextWeight x / (y - hVal x))
          have hsub : 0 < y - hVal x := sub_pos.mpr hgt
          have hstep : nextWeight x / ((k : ℝ) + 2) < y - hVal x := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : nextWeight x < (k : ℝ) * (y - hVal x) := (div_lt_iff₀ hsub).mp hk
            nlinarith
          exact hnotI ⟨x, hfin⟩ k ⟨rfl, Or.inr ⟨by linarith, hy2⟩⟩
  rw [heq]
  have : Countable { x : Cant | isFin x } := countable_isFin.to_subtype
  refine isClosed_D_base.isOpen_compl.isGδ.inter (IsGδ.iInter fun q => ?_)
  exact IsGδ.iInter_of_isOpen fun k =>
    (isClosed_singleton.prod (isClosed_Icc.union isClosed_Icc)).isOpen_compl

end

end BrownianBuriedPointsThinSeam

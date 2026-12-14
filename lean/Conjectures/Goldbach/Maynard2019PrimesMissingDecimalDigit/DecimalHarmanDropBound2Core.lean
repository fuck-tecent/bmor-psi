import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound1

/-!
# Dropped-Region Model Upper Bounds (Part 2: U34, U5, U9)

Proves upper bounds on `droppedD34`, `droppedD5`, and `droppedD9` at `maynardDecimalCutoffs X`
from `DropEnv X η`, matching `DropCert.totalU34`, `totalU5`, and `totalU9`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section MultiVarHelpers

/-- Subadditivity of `DropCert.cdiv _ DropCert.V`. -/
lemma cdiv_V_add_le (x y : ℕ) :
    DropCert.cdiv (x + y) DropCert.V ≤ DropCert.cdiv x DropCert.V + DropCert.cdiv y DropCert.V := by
  unfold DropCert.cdiv
  have hV : 0 < DropCert.V := by unfold DropCert.V; norm_num
  set q1 := (x + DropCert.V - 1) / DropCert.V
  set q2 := (y + DropCert.V - 1) / DropCert.V
  have hx : x ≤ q1 * DropCert.V := by
    have h1 : DropCert.V * q1 + (x + DropCert.V - 1) % DropCert.V = x + DropCert.V - 1 :=
      Nat.div_add_mod (x + DropCert.V - 1) DropCert.V
    have h2 := Nat.mod_lt (x + DropCert.V - 1) hV
    have h3 : DropCert.V * q1 = q1 * DropCert.V := mul_comm _ _
    omega
  have hy : y ≤ q2 * DropCert.V := by
    have h1 : DropCert.V * q2 + (y + DropCert.V - 1) % DropCert.V = y + DropCert.V - 1 :=
      Nat.div_add_mod (y + DropCert.V - 1) DropCert.V
    have h2 := Nat.mod_lt (y + DropCert.V - 1) hV
    have h3 : DropCert.V * q2 = q2 * DropCert.V := mul_comm _ _
    omega
  have hxy : x + y + DropCert.V - 1 < (q1 + q2 + 1) * DropCert.V := by
    have hdist : (q1 + q2 + 1) * DropCert.V = q1 * DropCert.V + q2 * DropCert.V + DropCert.V := by ring
    omega
  have hdiv : (x + y + DropCert.V - 1) / DropCert.V < q1 + q2 + 1 :=
    (Nat.div_lt_iff_lt_mul hV).mpr hxy
  omega

/-- `DropCert.mulV a 0 = 0`. -/
lemma mulV_zero (a : ℕ) : DropCert.mulV a 0 = 0 := by
  unfold DropCert.mulV DropCert.cdiv
  have hV : 0 < DropCert.V := by unfold DropCert.V; norm_num
  rw [mul_zero, zero_add]
  exact Nat.div_eq_of_lt (by omega)

/-- Subadditivity of `DropCert.mulV a _` over a `Finset.sum`. -/
lemma mulV_sum_le {ι : Type*} (a : ℕ) (s : Finset ι) (g : ι → ℕ) :
    DropCert.mulV a (∑ i ∈ s, g i) ≤ ∑ i ∈ s, DropCert.mulV a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mulV_zero]
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
    have h1 : DropCert.mulV a (g x + ∑ i ∈ t, g i) ≤
        DropCert.mulV a (g x) + DropCert.mulV a (∑ i ∈ t, g i) := by
      unfold DropCert.mulV; rw [mul_add]; exact cdiv_V_add_le _ _
    exact le_trans h1 (Nat.add_le_add_left ih _)

/-- Subadditivity of `DropCert.mulV a _` over `DropCert.sumList`. -/
lemma mulV_sumList_le (a : ℕ) (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) :
    DropCert.mulV a (DropCert.sumList f l) ≤ DropCert.sumList (fun x => DropCert.mulV a (f x)) l := by
  induction l with
  | nil => unfold DropCert.sumList; rw [mulV_zero]
  | cons hd tl ih =>
    unfold DropCert.sumList
    have h1 : DropCert.mulV a (f hd + DropCert.sumList f tl) ≤
        DropCert.mulV a (f hd) + DropCert.mulV a (DropCert.sumList f tl) := by
      unfold DropCert.mulV; rw [mul_add]; exact cdiv_V_add_le _ _
    exact le_trans h1 (Nat.add_le_add_left ih _)

/-- Monotonicity of `DropCert.mulV a _` in the second argument. -/
lemma mulV_mono_right (a : ℕ) {x y : ℕ} (h : x ≤ y) :
    DropCert.mulV a x ≤ DropCert.mulV a y := by
  unfold DropCert.mulV DropCert.cdiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left a h) _) _)

/-- Monotonicity of `DropCert.mulV _ b` in the first argument. -/
lemma mulV_mono_left {a₁ a₂ : ℕ} (b : ℕ) (h : a₁ ≤ a₂) :
    DropCert.mulV a₁ b ≤ DropCert.mulV a₂ b := by
  unfold DropCert.mulV DropCert.cdiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right b h) _) _)

/-- `DropCert.sumNat f n = ∑ i ∈ Finset.range n, f i`. -/
lemma sumNat_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    DropCert.sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [DropCert.sumNat]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    unfold DropCert.sumNat
    rw [ih]

/-- Covering property of `subOneIv` on `natPowX X`-indexed intervals. -/
lemma subOneIv_natPowX_cover {X elo ehi q : ℕ} (hX : 1 ≤ X) {ivs : List (ℕ × ℕ)}
    (hq : ∃ iv ∈ ivs, natPowX X iv.1 < q ∧ q ≤ natPowX X iv.2)
    (hnot : ¬ (natPowX X elo < q ∧ q ≤ natPowX X ehi)) :
    ∃ iv ∈ DropCert.subOneIv elo ehi ivs, natPowX X iv.1 < q ∧ q ≤ natPowX X iv.2 := by
  induction ivs with
  | nil => rcases hq with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    rcases hq with ⟨iv, hmem, h1, h2⟩
    simp only [List.mem_cons] at hmem
    unfold DropCert.subOneIv; dsimp only
    rcases hmem with rfl | htl
    · dsimp only at h1 h2
      by_cases hdisj : ehi ≤ lo ∨ hi ≤ elo
      · simp only [hdisj, ↓reduceIte]
        exact ⟨(lo, hi), List.mem_cons_self, h1, h2⟩
      · simp only [hdisj, ↓reduceIte]
        by_cases hq1 : q ≤ natPowX X elo
        · have hlo_lt : lo < elo := by
            by_contra hge
            have := natPowX_mono hX (by omega : elo ≤ lo)
            omega
          exact ⟨(lo, elo), by simp [hlo_lt], h1, hq1⟩
        · have hgt : natPowX X ehi < q := by
            by_contra hle
            exact hnot ⟨by omega, by omega⟩
          have hehi_lt : ehi < hi := by
            by_contra hge
            have := natPowX_mono hX (by omega : hi ≤ ehi)
            omega
          refine ⟨(ehi, hi), ?_, hgt, h2⟩
          by_cases hlo_lt : lo < elo <;> simp [hehi_lt, hlo_lt]
    · rcases ih ⟨iv, htl, h1, h2⟩ with ⟨iv', hiv', h1', h2'⟩
      refine ⟨iv', ?_, h1', h2'⟩
      by_cases hdisj : ehi ≤ lo ∨ hi ≤ elo
      · simp only [hdisj, ↓reduceIte]; exact List.mem_cons_of_mem _ hiv'
      · simp only [hdisj, ↓reduceIte]
        by_cases hlo_lt : lo < elo <;> by_cases hehi_lt : ehi < hi <;> simp [hlo_lt, hehi_lt, hiv']

/-- Covering property of `subIvs` on `natPowX X`-indexed intervals. -/
lemma subIvs_natPowX_cover {X q : ℕ} (hX : 1 ≤ X) {ivs es : List (ℕ × ℕ)}
    (hq : ∃ iv ∈ ivs, natPowX X iv.1 < q ∧ q ≤ natPowX X iv.2)
    (hnot : ∀ e ∈ es, e.1 < e.2 → ¬ (natPowX X e.1 < q ∧ q ≤ natPowX X e.2)) :
    ∃ iv ∈ DropCert.subIvs ivs es, natPowX X iv.1 < q ∧ q ≤ natPowX X iv.2 := by
  induction es generalizing ivs with
  | nil => exact hq
  | cons e rest ih =>
    rcases e with ⟨elo, ehi⟩
    unfold DropCert.subIvs
    split_ifs with hlt
    · exact ih (subOneIv_natPowX_cover hX hq (hnot (elo, ehi) List.mem_cons_self hlt))
        (fun e' he' => hnot e' (List.mem_cons_of_mem _ he'))
    · exact ih hq (fun e' he' => hnot e' (List.mem_cons_of_mem _ he'))

/-- Summing a nonnegative function over a `Finset ℕ` covered by `natPowX X`-indexed intervals `ivs`. -/
lemma sum_le_sumList_natPowX_cover {X : ℕ} {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x)
    {ivs : List (ℕ × ℕ)} {g : ℕ × ℕ → ℝ}
    (hcov : ∀ x ∈ S, ∃ iv ∈ ivs, natPowX X iv.1 < x ∧ x ≤ natPowX X iv.2)
    (hbound : ∀ iv ∈ ivs, ∑ x ∈ S.filter (fun x => natPowX X iv.1 < x ∧ x ≤ natPowX X iv.2), f x ≤ g iv)
    (hg : ∀ iv ∈ ivs, 0 ≤ g iv) :
    ∑ x ∈ S, f x ≤ (ivs.map g).sum := by
  induction ivs generalizing S with
  | nil =>
    have hemp : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; rcases hcov x hx with ⟨_, h, _⟩; cases h
    rw [hemp, Finset.sum_empty]; simp
  | cons hd tl ih =>
    let S1 := S.filter (fun x => natPowX X hd.1 < x ∧ x ≤ natPowX X hd.2)
    let S2 := S.filter (fun x => ¬ (natPowX X hd.1 < x ∧ x ≤ natPowX X hd.2))
    have hsp : ∑ x ∈ S, f x = ∑ x ∈ S1, f x + ∑ x ∈ S2, f x :=
      (Finset.sum_filter_add_sum_filter_not S (fun x => natPowX X hd.1 < x ∧ x ≤ natPowX X hd.2) f).symm
    have h1 : ∑ x ∈ S1, f x ≤ g hd := hbound hd List.mem_cons_self
    have h2 : ∑ x ∈ S2, f x ≤ (tl.map g).sum := by
      apply ih (S := S2)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        rcases hcov x hx'.1 with ⟨iv, hiv, hlt, hle⟩
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | htl
        · exact absurd ⟨hlt, hle⟩ hx'.2
        · exact ⟨iv, htl, hlt, hle⟩
      · intro iv hiv
        have hsub : S2.filter (fun x => natPowX X iv.1 < x ∧ x ≤ natPowX X iv.2) ⊆
            S.filter (fun x => natPowX X iv.1 < x ∧ x ≤ natPowX X iv.2) := by
          intro x hx
          simp only [S2, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x)
          (hbound iv (List.mem_cons_of_mem _ hiv))
      · intro iv hiv; exact hg iv (List.mem_cons_of_mem _ hiv)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Non-membership in `exclPair u0 u1` when `X^(u0/C) < d ≤ X^(u1/C)` (or `d = 1, u0 = u1 = 0`),
`¬ inTypeII C (d * q)`, and `d * q ≠ C.z₃`, `d * q ≠ C.z₆`. -/
lemma not_mem_exclPair_of_not_inTypeII {X : ℕ} (hX : 2 ^ 40 ≤ X) {d u0 u1 q : ℕ}
    (hd0 : (X : ℝ) ^ ((u0 : ℝ) / (DropCert.C : ℝ)) ≤ (d : ℝ))
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((u1 : ℝ) / (DropCert.C : ℝ)))
    (hnot : ¬ inTypeII (maynardDecimalCutoffs X hX) (d * q))
    (hne3 : d * q ≠ (maynardDecimalCutoffs X hX).z₃)
    (hne6 : d * q ≠ (maynardDecimalCutoffs X hX).z₆) :
    ∀ e ∈ DropCert.exclPair u0 u1, e.1 < e.2 → ¬ (natPowX X e.1 < q ∧ q ≤ natPowX X e.2) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  intro e he hlt ⟨hqlo, hqhi⟩
  unfold DropCert.exclPair at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · dsimp only at hlt hqlo hqhi
    have hu1 : u1 < DropCert.TH2 := by
      by_contra hge
      have hsub : DropCert.TH2 - u1 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hsub] at hlt; omega
    have hu0 : u0 < DropCert.TH1 := by
      by_cases h0 : u0 < DropCert.TH1
      · exact h0
      · have hsub0 : DropCert.TH1 - u0 = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hsub0] at hqlo
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          have : natPowX X 0 = 1 := by unfold natPowX; simp
          rw [this] at hqlo; exact_mod_cast (by omega : 1 ≤ q)
        have hth1 : (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) ≤ (d : ℝ) := by
          refine le_trans ?_ hd0
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : DropCert.TH1 ≤ u0))
            (by unfold DropCert.C; positivity)
        have hlo_dq : (maynardDecimalCutoffs X hX).z₂ ≤ d * q := by
          rw [maynardDecimalCutoffs_z2]; unfold natPowX
          refine Nat.floor_le_of_le ?_
          calc (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ))
              = (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (d : ℝ) * (q : ℝ) := mul_le_mul hth1 hq1 (by norm_num) (by positivity)
            _ = ((d * q : ℕ) : ℝ) := by push_cast; ring
        have hhi_dq : d * q ≤ (maynardDecimalCutoffs X hX).z₃ := by
          rw [maynardDecimalCutoffs_z3]; unfold natPowX
          refine Nat.le_floor ?_
          have hqr : (q : ℝ) ≤ (X : ℝ) ^ (((DropCert.TH2 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
            le_rpow_of_le_natPowX hqhi
          have hm := mul_le_mul hd1 hqr (by positivity) (by positivity)
          rw [← Real.rpow_add hX_pos] at hm
          have hexp : (u1 : ℝ) / (DropCert.C : ℝ) + ((DropCert.TH2 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ) =
              (DropCert.TH2 : ℝ) / (DropCert.C : ℝ) := by
            rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu1.le]
          rw [hexp] at hm; exact_mod_cast hm
        exact absurd (Or.inl ⟨hlo_dq, by omega⟩) hnot
    have hq_gt : (X : ℝ) ^ (((DropCert.TH1 - u0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (q : ℝ) :=
      rpow_lt_of_natPowX_lt hqlo
    have hlo_dq : (maynardDecimalCutoffs X hX).z₂ ≤ d * q := by
      rw [maynardDecimalCutoffs_z2]; unfold natPowX
      refine Nat.floor_le_of_le ?_
      have hm := mul_le_mul hd0 hq_gt.le (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have hexp : (u0 : ℝ) / (DropCert.C : ℝ) + ((DropCert.TH1 - u0 : ℕ) : ℝ) / (DropCert.C : ℝ) =
          (DropCert.TH1 : ℝ) / (DropCert.C : ℝ) := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu0.le]
      rw [hexp] at hm; exact_mod_cast hm
    have hhi_dq : d * q ≤ (maynardDecimalCutoffs X hX).z₃ := by
      rw [maynardDecimalCutoffs_z3]; unfold natPowX
      refine Nat.le_floor ?_
      have hqr : (q : ℝ) ≤ (X : ℝ) ^ (((DropCert.TH2 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX hqhi
      have hm := mul_le_mul hd1 hqr (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have hexp : (u1 : ℝ) / (DropCert.C : ℝ) + ((DropCert.TH2 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ) =
          (DropCert.TH2 : ℝ) / (DropCert.C : ℝ) := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu1.le]
      rw [hexp] at hm; exact_mod_cast hm
    exact absurd (Or.inl ⟨hlo_dq, by omega⟩) hnot
  · dsimp only at hlt hqlo hqhi
    have hu1 : u1 < DropCert.Z6 := by
      by_contra hge
      have hsub : DropCert.Z6 - u1 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hsub] at hlt; omega
    have hu0 : u0 < DropCert.Z5 := by
      by_cases h0 : u0 < DropCert.Z5
      · exact h0
      · have hsub0 : DropCert.Z5 - u0 = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hsub0] at hqlo
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          have : natPowX X 0 = 1 := by unfold natPowX; simp
          rw [this] at hqlo; exact_mod_cast (by omega : 1 ≤ q)
        have hz5 : (X : ℝ) ^ ((DropCert.Z5 : ℝ) / (DropCert.C : ℝ)) ≤ (d : ℝ) := by
          refine le_trans ?_ hd0
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : DropCert.Z5 ≤ u0))
            (by unfold DropCert.C; positivity)
        have hlo_dq : (maynardDecimalCutoffs X hX).z₅ ≤ d * q := by
          rw [maynardDecimalCutoffs_z5]; unfold natPowX
          refine Nat.floor_le_of_le ?_
          calc (X : ℝ) ^ ((DropCert.Z5 : ℝ) / (DropCert.C : ℝ))
              = (X : ℝ) ^ ((DropCert.Z5 : ℝ) / (DropCert.C : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (d : ℝ) * (q : ℝ) := mul_le_mul hz5 hq1 (by norm_num) (by positivity)
            _ = ((d * q : ℕ) : ℝ) := by push_cast; ring
        have hhi_dq : d * q ≤ (maynardDecimalCutoffs X hX).z₆ := by
          rw [maynardDecimalCutoffs_z6]; unfold natPowX
          refine Nat.le_floor ?_
          have hqr : (q : ℝ) ≤ (X : ℝ) ^ (((DropCert.Z6 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
            le_rpow_of_le_natPowX hqhi
          have hm := mul_le_mul hd1 hqr (by positivity) (by positivity)
          rw [← Real.rpow_add hX_pos] at hm
          have hexp : (u1 : ℝ) / (DropCert.C : ℝ) + ((DropCert.Z6 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ) =
              (DropCert.Z6 : ℝ) / (DropCert.C : ℝ) := by
            rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu1.le]
          rw [hexp] at hm; exact_mod_cast hm
        exact absurd (Or.inr ⟨hlo_dq, by omega⟩) hnot
    have hq_gt : (X : ℝ) ^ (((DropCert.Z5 - u0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (q : ℝ) :=
      rpow_lt_of_natPowX_lt hqlo
    have hlo_dq : (maynardDecimalCutoffs X hX).z₅ ≤ d * q := by
      rw [maynardDecimalCutoffs_z5]; unfold natPowX
      refine Nat.floor_le_of_le ?_
      have hm := mul_le_mul hd0 hq_gt.le (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have hexp : (u0 : ℝ) / (DropCert.C : ℝ) + ((DropCert.Z5 - u0 : ℕ) : ℝ) / (DropCert.C : ℝ) =
          (DropCert.Z5 : ℝ) / (DropCert.C : ℝ) := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu0.le]
      rw [hexp] at hm; exact_mod_cast hm
    have hhi_dq : d * q ≤ (maynardDecimalCutoffs X hX).z₆ := by
      rw [maynardDecimalCutoffs_z6]; unfold natPowX
      refine Nat.le_floor ?_
      have hqr : (q : ℝ) ≤ (X : ℝ) ^ (((DropCert.Z6 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX hqhi
      have hm := mul_le_mul hd1 hqr (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have hexp : (u1 : ℝ) / (DropCert.C : ℝ) + ((DropCert.Z6 - u1 : ℕ) : ℝ) / (DropCert.C : ℝ) =
          (DropCert.Z6 : ℝ) / (DropCert.C : ℝ) := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hu1.le]
      rw [hexp] at hm; exact_mod_cast hm
    exact absurd (Or.inr ⟨hlo_dq, by omega⟩) hnot

/-- Helper: `2 * log X ≤ X^(3601/10000)` and `natPowX X GAP * (2 * log X) ≤ natPowX X TH2` for `X ≥ 2^40`. -/
lemma natPowX_GAP_mul_two_log_le_TH2 {X : ℕ} (hX : 2 ^ 40 ≤ X) :
    (natPowX X DropCert.GAP : ℝ) * (2 * Real.log (X : ℝ)) ≤ (natPowX X DropCert.TH2 : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  -- Show `2 * log X ≤ (1/2) * X^(3601/10000)` using `log u ≤ u - 1` at `u = X^(1/4)`
  have hlog_le : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 4))
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hexp_gap : (16 : ℝ) ≤ (X : ℝ) ^ ((1101 : ℝ) / 10000) := by
    have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
    have h1 : (16 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((1101 : ℝ) / 10000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : (4 : ℝ) ≤ (40 : ℝ) * ((1101 : ℝ) / 10000) := by norm_num
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((40 : ℝ) * ((1101 : ℝ) / 10000)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have htwo_log : 2 * Real.log (X : ℝ) ≤ (1 : ℝ) / 2 * (X : ℝ) ^ ((3601 : ℝ) / 10000) := by
    have hprod : (X : ℝ) ^ ((3601 : ℝ) / 10000) =
        (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1101 : ℝ) / 10000) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hpos4 : 0 < (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hX_pos _
    nlinarith [hlog_le, hexp_gap, hprod, hpos4]
  have h1 : (natPowX X DropCert.GAP : ℝ) * (2 * Real.log (X : ℝ)) ≤
      (1 : ℝ) / 2 * (X : ℝ) ^ ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
    have hgap := natPowX_le_rpow X DropCert.GAP
    have hm := mul_le_mul hgap htwo_log (by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      have := Real.log_nonneg this; linarith) (by positivity)
    have hprod : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) *
        ((1 : ℝ) / 2 * (X : ℝ) ^ ((3601 : ℝ) / 10000)) =
        (1 : ℝ) / 2 * (X : ℝ) ^ ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hX_pos]
      congr 2; unfold DropCert.GAP DropCert.TH2 DropCert.C; norm_num
    linarith
  have hth2_ge : (2 : ℝ) ≤ (X : ℝ) ^ ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
    have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 : (2 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : (1 : ℝ) ≤ (40 : ℝ) * ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
        unfold DropCert.TH2 DropCert.C; norm_num
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((40 : ℝ) * ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans h2 (Real.rpow_le_rpow (by positivity) hbase (by unfold DropCert.TH2 DropCert.C; norm_num))
  have hfl := rpow_lt_natPowX_succ X DropCert.TH2
  linarith

/-- Helper: `natPowX X GAP` is positive for `X ≥ 10000`. -/
lemma natPowX_GAP_pos {X : ℕ} (hX : 10000 ≤ X) : 0 < natPowX X DropCert.GAP := by
  by_contra h0
  have h0' : natPowX X DropCert.GAP = 0 := by omega
  have hlt := rpow_lt_natPowX_succ X DropCert.GAP
  rw [h0'] at hlt
  have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by positivity)
  linarith

/-- Helper: `1 ≤ 2 * log X` from `DropEnv X η`. -/
lemma one_le_two_log_of_env {X : ℕ} {η : ℝ} (env : DropEnv X η) :
    (1 : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h1 := env.hlogX; have h2 := env.hη; have h3 := env.hη_small
  have : (10000 : ℝ) / η ≥ 10000000 := by
    rw [ge_iff_le, le_div_iff₀ h2]; nlinarith only [h2, h3]
  linarith

/-- 2-variable single-point tail bound: `∑_{(p,q) ∈ S} siftSum(p*q*r₀) ≤ η * X / log X` when `r₀ ≥ natPowX X GAP`. -/
lemma tail_2var_point_le {X : ℕ} {η : ℝ} (env : DropEnv X η) {r₀ : ℕ}
    (hr₀ : natPowX X DropCert.GAP ≤ r₀) {S : Finset (ℕ × ℕ)}
    (hS : ∀ x ∈ S, 1 ≤ x.1 ∧ x.1 ≤ X ∧ 1 ≤ x.2 ∧ x.2 ≤ X) (z : ℕ × ℕ → ℕ) :
    ∑ x ∈ S, siftSum oneWeight X (x.1 * x.2 * r₀) (z x) ≤ η * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hgap_pos := natPowX_GAP_pos env.hX
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hlog1 := one_le_two_log_of_env env
  have h1 : ∑ x ∈ S, siftSum oneWeight X (x.1 * x.2 * r₀) (z x) ≤
      ((X : ℝ) / (r₀ : ℝ)) * ∑ x ∈ S, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxi := hS x hx
    have hle := siftSum_oneWeight_le_div (X := X) (d := x.1 * x.2 * r₀) (z := z x)
      (Nat.mul_pos (Nat.mul_pos hxi.1 hxi.2.2.1) hr₀_pos)
    have heq : (X : ℝ) / ((x.1 * x.2 * r₀ : ℕ) : ℝ) =
        ((X : ℝ) / (r₀ : ℝ)) * (((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) := by
      push_cast; ring
    linarith
  have hsub : S ⊆ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X) := by
    intro x hx; have hxi := hS x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxi.1, hxi.2.1⟩, Finset.mem_Icc.mpr ⟨hxi.2.2.1, hxi.2.2.2⟩⟩
  have h2 : ∑ x ∈ S, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
    have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ × ℕ => ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) hsub fun _ _ _ => by positivity
    rw [Finset.sum_product] at ha
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul] at ha
    have hh := sum_inv_Icc_le env.hX
    have hsq : (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤
        (2 * Real.log (X : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul hh hh (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
    have hcub : (2 * Real.log (X : ℝ)) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
      have : 0 ≤ (2 * Real.log (X : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hlog1, this]
    linarith
  have h3 : (X : ℝ) / (r₀ : ℝ) ≤ (X : ℝ) / (natPowX X DropCert.GAP : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hgap_pos) (by exact_mod_cast hr₀)
  have h4 := mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  exact le_trans h1 (le_trans h4 env.hz1_tail)

/-- 3-variable single-point tail bound: `∑_{(p,q,r) ∈ S} siftSum(p*q*r*s₀) ≤ η * X / log X` when `s₀ ≥ natPowX X GAP`. -/
lemma tail_3var_point_le {X : ℕ} {η : ℝ} (env : DropEnv X η) {s₀ : ℕ}
    (hs₀ : natPowX X DropCert.GAP ≤ s₀) {S : Finset (ℕ × ℕ × ℕ)}
    (hS : ∀ y ∈ S, 1 ≤ y.1 ∧ y.1 ≤ X ∧ 1 ≤ y.2.1 ∧ y.2.1 ≤ X ∧ 1 ≤ y.2.2 ∧ y.2.2 ≤ X)
    (z : ℕ × ℕ × ℕ → ℕ) :
    ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * s₀) (z y) ≤ η * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hgap_pos := natPowX_GAP_pos env.hX
  have hs₀_pos : 1 ≤ s₀ := by omega
  have hlog1 := one_le_two_log_of_env env
  have h1 : ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * s₀) (z y) ≤
      ((X : ℝ) / (s₀ : ℝ)) *
        ∑ y ∈ S, ((1 : ℝ) / (y.1 : ℝ)) * (((1 : ℝ) / (y.2.1 : ℝ)) * ((1 : ℝ) / (y.2.2 : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyi := hS y hy
    have hle := siftSum_oneWeight_le_div (X := X) (d := y.1 * y.2.1 * y.2.2 * s₀) (z := z y)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hyi.1 hyi.2.2.1) hyi.2.2.2.2.1) hs₀_pos)
    have heq : (X : ℝ) / ((y.1 * y.2.1 * y.2.2 * s₀ : ℕ) : ℝ) =
        ((X : ℝ) / (s₀ : ℝ)) * (((1 : ℝ) / (y.1 : ℝ)) * (((1 : ℝ) / (y.2.1 : ℝ)) * ((1 : ℝ) / (y.2.2 : ℝ)))) := by
      push_cast; ring
    linarith
  have hsub : S ⊆ (Finset.Icc 1 X) ×ˢ ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)) := by
    intro y hy; have hyi := hS y hy
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hyi.1, hyi.2.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hyi.2.2.1, hyi.2.2.2.1⟩,
        Finset.mem_Icc.mpr ⟨hyi.2.2.2.2.1, hyi.2.2.2.2.2⟩⟩⟩
  have h2 : ∑ y ∈ S, ((1 : ℝ) / (y.1 : ℝ)) * (((1 : ℝ) / (y.2.1 : ℝ)) * ((1 : ℝ) / (y.2.2 : ℝ))) ≤
      (2 * Real.log (X : ℝ)) ^ 3 := by
    have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : ℕ × ℕ × ℕ => ((1 : ℝ) / (y.1 : ℝ)) * (((1 : ℝ) / (y.2.1 : ℝ)) * ((1 : ℝ) / (y.2.2 : ℝ)))) hsub fun _ _ _ => by positivity
    rw [Finset.sum_product] at ha
    have hinner : ∀ a ∈ Finset.Icc 1 X,
        ∑ b ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
          ((1 : ℝ) / (a : ℝ)) * (((1 : ℝ) / (b.1 : ℝ)) * ((1 : ℝ) / (b.2 : ℝ))) =
        ((1 : ℝ) / (a : ℝ)) *
          ((∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ))) := by
      intro a _
      rw [← Finset.mul_sum, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul] at ha
    have hh := sum_inv_Icc_le env.hX
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤
        (2 * Real.log (X : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul hh hh hnn (by linarith)
    have hcub : (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) *
        ((∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ))) ≤
        (2 * Real.log (X : ℝ)) ^ 3 := by
      have : (2 * Real.log (X : ℝ)) ^ 3 = (2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2 := by ring
      rw [this]; exact mul_le_mul hh hsq (by positivity) (by linarith)
    linarith
  have h3 : (X : ℝ) / (s₀ : ℝ) ≤ (X : ℝ) / (natPowX X DropCert.GAP : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hgap_pos) (by exact_mod_cast hs₀)
  have h4 := mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  exact le_trans h1 (le_trans h4 env.hz1_tail)

/-- Generic exact-hit tail bound for 3-tuples `(a, b, c)`: if `a * b * c` is divisible by a fixed
`m` with `natPowX X GAP ≤ m ≤ X` and the factors of `m` lie in `m.primeFactors`, the sum of
`siftSum oneWeight X (a * b * c) (z _)` is `≤ η * X / log X`.
Parameterized by `k ∈ {1, 2, 3}` factors lying in `m.primeFactors` and `3 - k` factors in `Icc 1 X`. -/
lemma tail_3var_hit_le {X m : ℕ} {η : ℝ} (env : DropEnv X η)
    (hm_lo : natPowX X DropCert.GAP ≤ m) (hm_hi : m ≤ X)
    {S : Finset (ℕ × ℕ × ℕ)} (z : ℕ × ℕ × ℕ → ℕ)
    (hprod : ∀ y ∈ S, 1 ≤ y.1 ∧ y.1 ≤ X ∧ 1 ≤ y.2.1 ∧ y.2.1 ≤ X ∧ 1 ≤ y.2.2 ∧ y.2.2 ≤ X)
    (hcase : (∀ y ∈ S, y.1 = m) ∨
             (∀ y ∈ S, y.1 ∈ m.primeFactors ∧ y.2.1 ∈ m.primeFactors ∧ y.1 * y.2.1 = m) ∨
             (∀ y ∈ S, y.1 ∈ m.primeFactors ∧ y.2.1 ∈ m.primeFactors ∧ y.2.2 ∈ m.primeFactors ∧
               y.1 * y.2.1 * y.2.2 = m)) :
    ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) (z y) ≤ η * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hgap_pos := natPowX_GAP_pos env.hX
  have hm_pos : 1 ≤ m := by omega
  have hlog1 := one_le_two_log_of_env env
  have hcard_pf : (m.primeFactors.card : ℝ) ≤ 2 * Real.log (X : ℝ) :=
    card_primeFactors_le_two_log env.hX hm_pos hm_hi
  have hdiv_le : (X : ℝ) / (m : ℝ) ≤ (X : ℝ) / (natPowX X DropCert.GAP : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hgap_pos) (by exact_mod_cast hm_lo)
  rcases hcase with hc1 | hc2 | hc3
  · -- Case 1: y.1 = m
    have hbij : ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) (z y) =
        ∑ x ∈ S.image (fun y => (y.2.1, y.2.2)),
          siftSum oneWeight X (x.1 * x.2 * m) (z (m, x.1, x.2)) := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have h1 := hc1 y hy; rcases y with ⟨y1, y2, y3⟩; dsimp only at h1 ⊢; subst h1; congr 1; ring
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at hab
        have ha1 := hc1 (a1, a2, a3) ha; have hb1 := hc1 (b1, b2, b3) hb
        dsimp only at ha1 hb1; rcases hab with ⟨rfl, rfl⟩; subst ha1; subst hb1; rfl
    rw [hbij]
    refine tail_2var_point_le env hm_lo ?_ _
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyi := hprod y hy; exact ⟨hyi.2.2.1, hyi.2.2.2.1, hyi.2.2.2.2.1, hyi.2.2.2.2.2⟩
  · -- Case 2: y.1, y.2.1 ∈ m.primeFactors and y.1 * y.2.1 = m
    have h1 : ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) (z y) ≤
        ((X : ℝ) / (m : ℝ)) * ∑ y ∈ S, (1 : ℝ) / (y.2.2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hyi := hprod y hy; have hc := hc2 y hy
      have hle := siftSum_oneWeight_le_div (X := X) (d := y.1 * y.2.1 * y.2.2) (z := z y)
        (Nat.mul_pos (Nat.mul_pos hyi.1 hyi.2.2.1) hyi.2.2.2.2.1)
      have heq : (X : ℝ) / ((y.1 * y.2.1 * y.2.2 : ℕ) : ℝ) = ((X : ℝ) / (m : ℝ)) * ((1 : ℝ) / (y.2.2 : ℝ)) := by
        rw [hc.2.2]; push_cast; ring
      linarith
    have hsub : S ⊆ m.primeFactors ×ˢ (m.primeFactors ×ˢ Finset.Icc 1 X) := by
      intro y hy; have hyi := hprod y hy; have hc := hc2 y hy
      exact Finset.mem_product.mpr ⟨hc.1, Finset.mem_product.mpr ⟨hc.2.1, Finset.mem_Icc.mpr ⟨hyi.2.2.2.2.1, hyi.2.2.2.2.2⟩⟩⟩
    have h2 : ∑ y ∈ S, (1 : ℝ) / (y.2.2 : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : ℕ × ℕ × ℕ => (1 : ℝ) / (y.2.2 : ℝ)) hsub fun _ _ _ => by positivity
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at ha
      have hh := sum_inv_Icc_le env.hX
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have h3 : (m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤
          (2 * Real.log (X : ℝ)) ^ 3 := by
        have hstep1 := mul_le_mul hcard_pf hh hnn (by linarith)
        have hstep2 := mul_le_mul hcard_pf hstep1 (by positivity) (by linarith)
        nlinarith only [hstep2]
      linarith
    exact le_trans h1 (le_trans (mul_le_mul hdiv_le h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) env.hz1_tail)
  · -- Case 3: y.1, y.2.1, y.2.2 ∈ m.primeFactors and y.1 * y.2.1 * y.2.2 = m
    have h1 : ∑ y ∈ S, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) (z y) ≤
        ((X : ℝ) / (m : ℝ)) * (S.card : ℝ) := by
      have : ((X : ℝ) / (m : ℝ)) * (S.card : ℝ) = ∑ _y ∈ S, ((X : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [this]
      refine Finset.sum_le_sum fun y hy => ?_
      have hyi := hprod y hy; have hc := hc3 y hy
      have hle := siftSum_oneWeight_le_div (X := X) (d := y.1 * y.2.1 * y.2.2) (z := z y)
        (Nat.mul_pos (Nat.mul_pos hyi.1 hyi.2.2.1) hyi.2.2.2.2.1)
      have heq : (X : ℝ) / ((y.1 * y.2.1 * y.2.2 : ℕ) : ℝ) = (X : ℝ) / (m : ℝ) := by rw [hc.2.2.2]
      linarith
    have hsub : S ⊆ m.primeFactors ×ˢ (m.primeFactors ×ˢ m.primeFactors) := by
      intro y hy; have hc := hc3 y hy
      exact Finset.mem_product.mpr ⟨hc.1, Finset.mem_product.mpr ⟨hc.2.1, hc.2.2.1⟩⟩
    have h2 : (S.card : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
      have hc : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) ^ 3 := by
        have hnat : S.card ≤ m.primeFactors.card * (m.primeFactors.card * m.primeFactors.card) := by
          simpa [Finset.card_product] using Finset.card_le_card hsub
        have hr : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ)) := by
          exact_mod_cast hnat
        linarith [show (m.primeFactors.card : ℝ) ^ 3 = (m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ)) by ring]
      exact le_trans hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_pf 3)
    exact le_trans h1 (le_trans (mul_le_mul hdiv_le h2 (Nat.cast_nonneg _) (by positivity)) env.hz1_tail)

/-- Generic exact-hit tail bound for 4-tuples `(a, b, c, d)` when `natPowX X TH2 ≤ m ≤ X`
and `k ∈ {2, 3, 4}` factors multiply to `m`. -/
lemma tail_4var_hit_le {X m : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    (hm_lo : natPowX X DropCert.TH2 ≤ m) (hm_hi : m ≤ X)
    {S : Finset (ℕ × ℕ × ℕ × ℕ)} (z : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hprod : ∀ w ∈ S, 1 ≤ w.1 ∧ w.1 ≤ X ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ X ∧
      1 ≤ w.2.2.1 ∧ w.2.2.1 ≤ X ∧ 1 ≤ w.2.2.2 ∧ w.2.2.2 ≤ X)
    (hcase : (∀ w ∈ S, w.1 ∈ m.primeFactors ∧ w.2.1 ∈ m.primeFactors ∧ w.1 * w.2.1 = m) ∨
             (∀ w ∈ S, w.1 ∈ m.primeFactors ∧ w.2.1 ∈ m.primeFactors ∧ w.2.2.1 ∈ m.primeFactors ∧
               w.1 * w.2.1 * w.2.2.1 = m) ∨
             (∀ w ∈ S, w.1 ∈ m.primeFactors ∧ w.2.1 ∈ m.primeFactors ∧ w.2.2.1 ∈ m.primeFactors ∧
               w.2.2.2 ∈ m.primeFactors ∧ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)) :
    ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z w) ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hgap_pos := natPowX_GAP_pos env.hX
  have hth2_pos : 0 < natPowX X DropCert.TH2 :=
    lt_of_lt_of_le hgap_pos (natPowX_mono (by omega) (by unfold DropCert.GAP DropCert.TH2; norm_num))
  have hm_pos : 1 ≤ m := by omega
  have hlog1 := one_le_two_log_of_env env
  have hcard_pf : (m.primeFactors.card : ℝ) ≤ 2 * Real.log (X : ℝ) :=
    card_primeFactors_le_two_log env.hX hm_pos hm_hi
  have hkey : ((X : ℝ) / (m : ℝ)) * (2 * Real.log (X : ℝ)) ^ 4 ≤ η * (X : ℝ) / Real.log (X : ℝ) := by
    have hmul := natPowX_GAP_mul_two_log_le_TH2 hX
    have hm_ge : (natPowX X DropCert.GAP : ℝ) * (2 * Real.log (X : ℝ)) ≤ (m : ℝ) :=
      le_trans hmul (by exact_mod_cast hm_lo)
    have hdiv : ((X : ℝ) / (m : ℝ)) * (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / (natPowX X DropCert.GAP : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by exact_mod_cast hm_pos) (by exact_mod_cast hgap_pos)]
      have : (X : ℝ) * (2 * Real.log (X : ℝ)) * (natPowX X DropCert.GAP : ℝ) =
          (X : ℝ) * ((natPowX X DropCert.GAP : ℝ) * (2 * Real.log (X : ℝ))) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hm_ge hX_pos.le
    have h4 : ((X : ℝ) / (m : ℝ)) * (2 * Real.log (X : ℝ)) ^ 4 =
        (((X : ℝ) / (m : ℝ)) * (2 * Real.log (X : ℝ))) * (2 * Real.log (X : ℝ)) ^ 3 := by ring
    rw [h4]
    exact le_trans (mul_le_mul_of_nonneg_right hdiv (by positivity)) env.hz1_tail
  rcases hcase with hc2 | hc3 | hc4
  · have h1 : ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z w) ≤
        ((X : ℝ) / (m : ℝ)) * ∑ w ∈ S, ((1 : ℝ) / (w.2.2.1 : ℝ)) * ((1 : ℝ) / (w.2.2.2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hwi := hprod w hw; have hc := hc2 w hw
      have hle := siftSum_oneWeight_le_div (X := X) (d := w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z := z w)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwi.1 hwi.2.2.1) hwi.2.2.2.2.1) hwi.2.2.2.2.2.2.1)
      have heq : (X : ℝ) / ((w.1 * w.2.1 * w.2.2.1 * w.2.2.2 : ℕ) : ℝ) =
          ((X : ℝ) / (m : ℝ)) * (((1 : ℝ) / (w.2.2.1 : ℝ)) * ((1 : ℝ) / (w.2.2.2 : ℝ))) := by
        rw [hc.2.2]; push_cast; ring
      linarith
    have hsub : S ⊆ m.primeFactors ×ˢ (m.primeFactors ×ˢ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X)) := by
      intro w hw; have hwi := hprod w hw; have hc := hc2 w hw
      exact Finset.mem_product.mpr ⟨hc.1, Finset.mem_product.mpr ⟨hc.2.1,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hwi.2.2.2.2.1, hwi.2.2.2.2.2.1⟩,
          Finset.mem_Icc.mpr ⟨hwi.2.2.2.2.2.2.1, hwi.2.2.2.2.2.2.2⟩⟩⟩⟩
    have h2 : ∑ w ∈ S, ((1 : ℝ) / (w.2.2.1 : ℝ)) * ((1 : ℝ) / (w.2.2.2 : ℝ)) ≤ (2 * Real.log (X : ℝ)) ^ 4 := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : ℕ × ℕ × ℕ × ℕ => ((1 : ℝ) / (w.2.2.1 : ℝ)) * ((1 : ℝ) / (w.2.2.2 : ℝ))) hsub fun _ _ _ => by positivity
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul_sum] at ha
      have hh := sum_inv_Icc_le env.hX
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hsq1 : (m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul hcard_pf hcard_pf (Nat.cast_nonneg _) (by linarith)
      have hsq2 : (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤
          (2 * Real.log (X : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul hh hh hnn (by linarith)
      have h4 := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      have hassoc : (m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) *
          ((∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)))) =
          ((m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ)) *
          ((∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ))) := by ring
      have hpow : (2 * Real.log (X : ℝ)) ^ 2 * (2 * Real.log (X : ℝ)) ^ 2 = (2 * Real.log (X : ℝ)) ^ 4 := by ring
      linarith
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) hkey)
  · have h1 : ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z w) ≤
        ((X : ℝ) / (m : ℝ)) * ∑ w ∈ S, (1 : ℝ) / (w.2.2.2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hwi := hprod w hw; have hc := hc3 w hw
      have hle := siftSum_oneWeight_le_div (X := X) (d := w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z := z w)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwi.1 hwi.2.2.1) hwi.2.2.2.2.1) hwi.2.2.2.2.2.2.1)
      have heq : (X : ℝ) / ((w.1 * w.2.1 * w.2.2.1 * w.2.2.2 : ℕ) : ℝ) = ((X : ℝ) / (m : ℝ)) * ((1 : ℝ) / (w.2.2.2 : ℝ)) := by
        rw [hc.2.2.2]; push_cast; ring
      linarith
    have hsub : S ⊆ m.primeFactors ×ˢ (m.primeFactors ×ˢ (m.primeFactors ×ˢ Finset.Icc 1 X)) := by
      intro w hw; have hwi := hprod w hw; have hc := hc3 w hw
      exact Finset.mem_product.mpr ⟨hc.1, Finset.mem_product.mpr ⟨hc.2.1,
        Finset.mem_product.mpr ⟨hc.2.2.1, Finset.mem_Icc.mpr ⟨hwi.2.2.2.2.2.2.1, hwi.2.2.2.2.2.2.2⟩⟩⟩⟩
    have h2 : ∑ w ∈ S, (1 : ℝ) / (w.2.2.2 : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 4 := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : ℕ × ℕ × ℕ × ℕ => (1 : ℝ) / (w.2.2.2 : ℝ)) hsub fun _ _ _ => by positivity
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at ha
      have hh := sum_inv_Icc_le env.hX
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hc3' : (m.primeFactors.card : ℝ) ^ 3 ≤ (2 * Real.log (X : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_pf 3
      have h4 := mul_le_mul hc3' hh hnn (by positivity)
      have hassoc : (m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) *
          ((m.primeFactors.card : ℝ) * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ))) =
          (m.primeFactors.card : ℝ) ^ 3 * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by ring
      have hpow : (2 * Real.log (X : ℝ)) ^ 3 * (2 * Real.log (X : ℝ)) = (2 * Real.log (X : ℝ)) ^ 4 := by ring
      linarith
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) hkey)
  · have h1 : ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z w) ≤
        ((X : ℝ) / (m : ℝ)) * (S.card : ℝ) := by
      have : ((X : ℝ) / (m : ℝ)) * (S.card : ℝ) = ∑ _w ∈ S, ((X : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [this]
      refine Finset.sum_le_sum fun w hw => ?_
      have hwi := hprod w hw; have hc := hc4 w hw
      have hle := siftSum_oneWeight_le_div (X := X) (d := w.1 * w.2.1 * w.2.2.1 * w.2.2.2) (z := z w)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwi.1 hwi.2.2.1) hwi.2.2.2.2.1) hwi.2.2.2.2.2.2.1)
      have heq : (X : ℝ) / ((w.1 * w.2.1 * w.2.2.1 * w.2.2.2 : ℕ) : ℝ) = (X : ℝ) / (m : ℝ) := by rw [hc.2.2.2.2]
      linarith
    have hsub : S ⊆ m.primeFactors ×ˢ (m.primeFactors ×ˢ (m.primeFactors ×ˢ m.primeFactors)) := by
      intro w hw; have hc := hc4 w hw
      exact Finset.mem_product.mpr ⟨hc.1, Finset.mem_product.mpr ⟨hc.2.1, Finset.mem_product.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩⟩⟩
    have h2 : (S.card : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 4 := by
      have hc : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) ^ 4 := by
        have hnat : S.card ≤ m.primeFactors.card * (m.primeFactors.card * (m.primeFactors.card * m.primeFactors.card)) := by
          simpa [Finset.card_product] using Finset.card_le_card hsub
        have hr : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) *
            ((m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ))) := by
          exact_mod_cast hnat
        linarith [show (m.primeFactors.card : ℝ) ^ 4 = (m.primeFactors.card : ℝ) *
          ((m.primeFactors.card : ℝ) * ((m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ))) by ring]
      exact le_trans hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_pf 4)
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) hkey)

/-- No-exact-hit predicate for 3-tuples `(p, q, r)` against `C.z₃` and `C.z₆`. -/
def noExactHit3 (C : HarmanCutoffs) (p q r : ℕ) : Prop :=
  p ≠ C.z₃ ∧ q ≠ C.z₃ ∧ r ≠ C.z₃ ∧ p * q ≠ C.z₃ ∧ p * r ≠ C.z₃ ∧ q * r ≠ C.z₃ ∧ p * q * r ≠ C.z₃ ∧
  p ≠ C.z₆ ∧ q ≠ C.z₆ ∧ r ≠ C.z₆ ∧ p * q ≠ C.z₆ ∧ p * r ≠ C.z₆ ∧ q * r ≠ C.z₆ ∧ p * q * r ≠ C.z₆

instance instDecidableNoExactHit3 (C : HarmanCutoffs) (p q r : ℕ) : Decidable (noExactHit3 C p q r) := by
  unfold noExactHit3; infer_instance

/-- No-exact-hit predicate for 4-tuples `(p, q, r, s)` against `C.z₃` and `C.z₆`. -/
def noExactHit4 (C : HarmanCutoffs) (p q r s : ℕ) : Prop :=
  p * q ≠ C.z₃ ∧ p * r ≠ C.z₃ ∧ p * s ≠ C.z₃ ∧ q * r ≠ C.z₃ ∧ q * s ≠ C.z₃ ∧ r * s ≠ C.z₃ ∧
  p * q * r ≠ C.z₃ ∧ p * q * s ≠ C.z₃ ∧ p * r * s ≠ C.z₃ ∧ q * r * s ≠ C.z₃ ∧ p * q * r * s ≠ C.z₃ ∧
  p * q ≠ C.z₆ ∧ p * r ≠ C.z₆ ∧ p * s ≠ C.z₆ ∧ q * r ≠ C.z₆ ∧ q * s ≠ C.z₆ ∧ r * s ≠ C.z₆ ∧
  p * q * r ≠ C.z₆ ∧ p * q * s ≠ C.z₆ ∧ p * r * s ≠ C.z₆ ∧ q * r * s ≠ C.z₆ ∧ p * q * r * s ≠ C.z₆

instance instDecidableNoExactHit4 (C : HarmanCutoffs) (p q r s : ℕ) : Decidable (noExactHit4 C p q r s) := by
  unfold noExactHit4; infer_instance

/-- Sum of `siftSum oneWeight X (p * q * r) r` over exact-hit 3-tuples is `≤ 14 * (η * X / log X)`. -/
lemma sum_not_noExactHit3_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {S : Finset (ℕ × ℕ × ℕ)}
    (hS : ∀ y ∈ S, y.1.Prime ∧ y.2.1.Prime ∧ y.2.2.Prime ∧ y.1 ≤ X ∧ y.2.1 ≤ X ∧ y.2.2 ≤ X) :
    ∑ y ∈ S.filter (fun y => ¬ noExactHit3 (maynardDecimalCutoffs X hX) y.1 y.2.1 y.2.2),
        siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
      14 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hnn : ∀ y : ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 :=
    fun y => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  -- Helper: bound for one fixed target `m ∈ {C.z₃, C.z₆}` across all 7 subset products
  have hone : ∀ m : ℕ, natPowX X DropCert.GAP ≤ m → m ≤ X →
      ∑ y ∈ S.filter (fun y => y.1 = m ∨ y.2.1 = m ∨ y.2.2 = m ∨
          y.1 * y.2.1 = m ∨ y.1 * y.2.2 = m ∨ y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m),
        siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
      7 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
    intro m hm_lo hm_hi
    have hm0 : m ≠ 0 := by have := natPowX_GAP_pos env.hX; omega
    have hsplit : ∀ (P Q : ℕ × ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        ∑ y ∈ S.filter (fun y => P y ∨ Q y), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
          (∑ y ∈ S.filter P, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
          (∑ y ∈ S.filter Q, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
      intro P Q _ _
      have hsub : S.filter (fun y => P y ∨ Q y) ⊆ S.filter P ∪ S.filter Q := by
        intro y hy; simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
        rcases hy.2 with h | h; exact Or.inl ⟨hy.1, h⟩; exact Or.inr ⟨hy.1, h⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y)
        (by rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg (s := S.filter P ∩ S.filter Q) (fun y _ => hnn y)])
    have hb_perm : ∀ (e : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ)) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P],
        (∀ y, (e y).1 * (e y).2.1 * (e y).2.2 = y.1 * y.2.1 * y.2.2) →
        (∀ y ∈ S.filter P, (e y).1.Prime ∧ (e y).2.1.Prime ∧ (e y).2.2.Prime ∧
          (e y).1 ≤ X ∧ (e y).2.1 ≤ X ∧ (e y).2.2 ≤ X) →
        ((∀ y ∈ (S.filter P).image e, y.1 = m) ∨
         (∀ y ∈ (S.filter P).image e, y.1 ∈ m.primeFactors ∧ y.2.1 ∈ m.primeFactors ∧ y.1 * y.2.1 = m) ∨
         (∀ y ∈ (S.filter P).image e, y.1 ∈ m.primeFactors ∧ y.2.1 ∈ m.primeFactors ∧ y.2.2 ∈ m.primeFactors ∧
           y.1 * y.2.1 * y.2.2 = m)) →
        ∑ y ∈ S.filter P, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
      intro e P _ hmul hpr hcase
      have heq : ∑ y ∈ S.filter P, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 =
          ∑ w ∈ (S.filter P).image e, siftSum oneWeight X (w.1 * w.2.1 * w.2.2) (e.symm w).2.2 := by
        symm; rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        refine Finset.sum_congr rfl fun y _ => by rw [hmul, Equiv.symm_apply_apply]
      rw [heq]
      refine tail_3var_hit_le env hm_lo hm_hi _ ?_ hcase
      intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have h := hpr y hy
      exact ⟨h.1.one_le, h.2.2.2.1, h.2.1.one_le, h.2.2.2.2.1, h.2.2.1.one_le, h.2.2.2.2.2⟩
    let eId : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) := Equiv.refl _
    let e213 : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
      ⟨fun y => (y.2.1, y.1, y.2.2), fun y => (y.2.1, y.1, y.2.2), fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
    let e312 : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
      ⟨fun y => (y.2.2, y.1, y.2.1), fun y => (y.2.1, y.2.2, y.1), fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
    let e132 : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
      ⟨fun y => (y.1, y.2.2, y.2.1), fun y => (y.1, y.2.2, y.2.1), fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
    let e231 : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
      ⟨fun y => (y.2.1, y.2.2, y.1), fun y => (y.2.2, y.1, y.2.1), fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
    have h1 : ∑ y ∈ S.filter (fun y => y.1 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm eId _ (fun _ => rfl) (fun y hy => hS y (Finset.mem_filter.mp hy).1)
        (Or.inl fun w hw => by rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2)
    have h2 : ∑ y ∈ S.filter (fun y => y.2.1 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm e213 _ (fun y => by dsimp [e213]; ring)
        (fun y hy => by have h := hS y (Finset.mem_filter.mp hy).1; exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
        (Or.inl fun w hw => by rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2)
    have h3 : ∑ y ∈ S.filter (fun y => y.2.2 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm e312 _ (fun y => by dsimp [e312]; ring)
        (fun y hy => by have h := hS y (Finset.mem_filter.mp hy).1; exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩)
        (Or.inl fun w hw => by rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2)
    have h4 : ∑ y ∈ S.filter (fun y => y.1 * y.2.1 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm eId _ (fun _ => rfl) (fun y hy => hS y (Finset.mem_filter.mp hy).1)
        (Or.inr (Or.inl fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          have h := hS y (Finset.mem_filter.mp hy).1; have heq := (Finset.mem_filter.mp hy).2
          exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨y.2.1, heq.symm⟩, hm0⟩,
                 Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨y.1, by rw [mul_comm]; exact heq.symm⟩, hm0⟩, heq⟩))
    have h5 : ∑ y ∈ S.filter (fun y => y.1 * y.2.2 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm e132 _ (fun y => by dsimp [e132]; ring)
        (fun y hy => by have h := hS y (Finset.mem_filter.mp hy).1; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩)
        (Or.inr (Or.inl fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          have h := hS y (Finset.mem_filter.mp hy).1; have heq := (Finset.mem_filter.mp hy).2
          exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨y.2.2, heq.symm⟩, hm0⟩,
                 Nat.mem_primeFactors.mpr ⟨h.2.2.1, ⟨y.1, by rw [mul_comm]; exact heq.symm⟩, hm0⟩, heq⟩))
    have h6 : ∑ y ∈ S.filter (fun y => y.2.1 * y.2.2 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm e231 _ (fun y => by dsimp [e231]; ring)
        (fun y hy => by have h := hS y (Finset.mem_filter.mp hy).1; exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩)
        (Or.inr (Or.inl fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          have h := hS y (Finset.mem_filter.mp hy).1; have heq := (Finset.mem_filter.mp hy).2
          exact ⟨Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨y.2.2, heq.symm⟩, hm0⟩,
                 Nat.mem_primeFactors.mpr ⟨h.2.2.1, ⟨y.2.1, by rw [mul_comm]; exact heq.symm⟩, hm0⟩, heq⟩))
    have h7 : ∑ y ∈ S.filter (fun y => y.1 * y.2.1 * y.2.2 = m), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤ _ :=
      hb_perm eId _ (fun _ => rfl) (fun y hy => hS y (Finset.mem_filter.mp hy).1)
        (Or.inr (Or.inr fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          have h := hS y (Finset.mem_filter.mp hy).1; have heq := (Finset.mem_filter.mp hy).2
          exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨y.2.1 * y.2.2, by dsimp [eId]; rw [← heq]; ring⟩, hm0⟩,
                 Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨y.1 * y.2.2, by dsimp [eId]; rw [← heq]; ring⟩, hm0⟩,
                 Nat.mem_primeFactors.mpr ⟨h.2.2.1, ⟨y.1 * y.2.1, by dsimp [eId]; rw [← heq]; ring⟩, hm0⟩, heq⟩))
    have hs1 := hsplit (fun y => y.1 = m)
      (fun y => y.2.1 = m ∨ y.2.2 = m ∨ y.1 * y.2.1 = m ∨ y.1 * y.2.2 = m ∨ y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m)
    have hs2 := hsplit (fun y => y.2.1 = m)
      (fun y => y.2.2 = m ∨ y.1 * y.2.1 = m ∨ y.1 * y.2.2 = m ∨ y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m)
    have hs3 := hsplit (fun y => y.2.2 = m)
      (fun y => y.1 * y.2.1 = m ∨ y.1 * y.2.2 = m ∨ y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m)
    have hs4 := hsplit (fun y => y.1 * y.2.1 = m)
      (fun y => y.1 * y.2.2 = m ∨ y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m)
    have hs5 := hsplit (fun y => y.1 * y.2.2 = m)
      (fun y => y.2.1 * y.2.2 = m ∨ y.1 * y.2.1 * y.2.2 = m)
    have hs6 := hsplit (fun y => y.2.1 * y.2.2 = m) (fun y => y.1 * y.2.1 * y.2.2 = m)
    linarith
  have hsub : S.filter (fun y => ¬ noExactHit3 C y.1 y.2.1 y.2.2) ⊆
      S.filter (fun y => y.1 = C.z₃ ∨ y.2.1 = C.z₃ ∨ y.2.2 = C.z₃ ∨
          y.1 * y.2.1 = C.z₃ ∨ y.1 * y.2.2 = C.z₃ ∨ y.2.1 * y.2.2 = C.z₃ ∨ y.1 * y.2.1 * y.2.2 = C.z₃) ∪
      S.filter (fun y => y.1 = C.z₆ ∨ y.2.1 = C.z₆ ∨ y.2.2 = C.z₆ ∨
          y.1 * y.2.1 = C.z₆ ∨ y.1 * y.2.2 = C.z₆ ∨ y.2.1 * y.2.2 = C.z₆ ∨ y.1 * y.2.1 * y.2.2 = C.z₆) := by
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hnot
    exact hy'.2 ⟨
      fun h => hnot (Or.inl ⟨hy'.1, Or.inl h⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inl h)⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inr (Or.inl h))⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩),
      fun h => hnot (Or.inl ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inl h⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inl h)⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inr (Or.inl h))⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩),
      fun h => hnot (Or.inr ⟨hy'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩)⟩
  have hle : ∑ y ∈ S.filter (fun y => ¬ noExactHit3 C y.1 y.2.1 y.2.2),
        siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
      (∑ y ∈ S.filter (fun y => y.1 = C.z₃ ∨ y.2.1 = C.z₃ ∨ y.2.2 = C.z₃ ∨
          y.1 * y.2.1 = C.z₃ ∨ y.1 * y.2.2 = C.z₃ ∨ y.2.1 * y.2.2 = C.z₃ ∨ y.1 * y.2.1 * y.2.2 = C.z₃),
        siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
      (∑ y ∈ S.filter (fun y => y.1 = C.z₆ ∨ y.2.1 = C.z₆ ∨ y.2.2 = C.z₆ ∨
          y.1 * y.2.1 = C.z₆ ∨ y.1 * y.2.2 = C.z₆ ∨ y.2.1 * y.2.2 = C.z₆ ∨ y.1 * y.2.1 * y.2.2 = C.z₆),
        siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y) ?_
    let A := S.filter (fun y => y.1 = C.z₃ ∨ y.2.1 = C.z₃ ∨ y.2.2 = C.z₃ ∨
        y.1 * y.2.1 = C.z₃ ∨ y.1 * y.2.2 = C.z₃ ∨ y.2.1 * y.2.2 = C.z₃ ∨ y.1 * y.2.1 * y.2.2 = C.z₃)
    let B := S.filter (fun y => y.1 = C.z₆ ∨ y.2.1 = C.z₆ ∨ y.2.2 = C.z₆ ∨
        y.1 * y.2.1 = C.z₆ ∨ y.1 * y.2.2 = C.z₆ ∨ y.2.1 * y.2.2 = C.z₆ ∨ y.1 * y.2.1 * y.2.2 = C.z₆)
    have hun := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun y => siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2)
    have hinter : 0 ≤ ∑ y ∈ A ∩ B, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 :=
      Finset.sum_nonneg fun y _ => hnn y
    linarith
  have hz3_lo : natPowX X DropCert.GAP ≤ C.z₃ := by
    rw [maynardDecimalCutoffs_z3]; exact natPowX_mono hX1 (by unfold DropCert.GAP DropCert.TH2; norm_num)
  have hz6_lo : natPowX X DropCert.GAP ≤ C.z₆ := by
    rw [maynardDecimalCutoffs_z6]; exact natPowX_mono hX1 (by unfold DropCert.GAP DropCert.Z6; norm_num)
  have hz3_hi : C.z₃ ≤ X := le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X))
  have hz6_hi : C.z₆ ≤ X := C.h6X
  linarith [hone C.z₃ hz3_lo hz3_hi, hone C.z₆ hz6_lo hz6_hi]

/-- Sum of `siftSum oneWeight X (p * q * r * s) s` over exact-hit 4-tuples is `≤ 22 * (η * X / log X)`. -/
lemma sum_not_noExactHit4_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {S : Finset (ℕ × ℕ × ℕ × ℕ)}
    (hS : ∀ w ∈ S, w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.1.Prime ∧ w.2.2.2.Prime ∧
      w.1 ≤ X ∧ w.2.1 ≤ X ∧ w.2.2.1 ≤ X ∧ w.2.2.2 ≤ X) :
    ∑ w ∈ S.filter (fun w => ¬ noExactHit4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      22 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
    fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  have hone : ∀ m : ℕ, natPowX X DropCert.TH2 ≤ m → m ≤ X →
      ∑ w ∈ S.filter (fun w =>
          w.1 * w.2.1 = m ∨ w.1 * w.2.2.1 = m ∨ w.1 * w.2.2.2 = m ∨
          w.2.1 * w.2.2.1 = m ∨ w.2.1 * w.2.2.2 = m ∨ w.2.2.1 * w.2.2.2 = m ∨
          w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
          w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      11 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
    intro m hm_lo hm_hi
    have hm0 : m ≠ 0 := by
      have := natPowX_GAP_pos env.hX
      have := natPowX_mono (a := DropCert.GAP) (b := DropCert.TH2) hX1 (by unfold DropCert.GAP DropCert.TH2; norm_num)
      omega
    have hsplit : ∀ (P Q : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        ∑ w ∈ S.filter (fun w => P w ∨ Q w), siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          (∑ w ∈ S.filter P, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
          (∑ w ∈ S.filter Q, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
      intro P Q _ _
      have hsub : S.filter (fun w => P w ∨ Q w) ⊆ S.filter P ∪ S.filter Q := by
        intro w hw; simp only [Finset.mem_union, Finset.mem_filter] at hw ⊢
        rcases hw.2 with h | h; exact Or.inl ⟨hw.1, h⟩; exact Or.inr ⟨hw.1, h⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w)
        (by rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg (s := S.filter P ∩ S.filter Q) (fun w _ => hnn w)])
    have hb2 : ∀ (e : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ)) (P : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P],
        (∀ w, (e w).1 * (e w).2.1 * (e w).2.2.1 * (e w).2.2.2 = w.1 * w.2.1 * w.2.2.1 * w.2.2.2) →
        (∀ w ∈ S.filter P, (e w).1.Prime ∧ (e w).2.1.Prime ∧ (e w).2.2.1.Prime ∧ (e w).2.2.2.Prime ∧
          (e w).1 ≤ X ∧ (e w).2.1 ≤ X ∧ (e w).2.2.1 ≤ X ∧ (e w).2.2.2 ≤ X) →
        (∀ w ∈ S.filter P, (e w).1 * (e w).2.1 = m) →
        ∑ w ∈ S.filter P, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
      intro e P _ hmul hpr heq_m
      have heq : ∑ w ∈ S.filter P, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
          ∑ u ∈ (S.filter P).image e, siftSum oneWeight X (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) (e.symm u).2.2.2 := by
        symm; rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        refine Finset.sum_congr rfl fun w _ => by rw [hmul, Equiv.symm_apply_apply]
      rw [heq]
      refine tail_4var_hit_le hX env hm_lo hm_hi _ ?_ (Or.inl ?_)
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have h := hpr w hw
        exact ⟨h.1.one_le, h.2.2.2.2.1, h.2.1.one_le, h.2.2.2.2.2.1,
               h.2.2.1.one_le, h.2.2.2.2.2.2.1, h.2.2.2.1.one_le, h.2.2.2.2.2.2.2⟩
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have h := hpr w hw; have hm' := heq_m w hw
        exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨(e w).2.1, hm'.symm⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨(e w).1, by rw [mul_comm]; exact hm'.symm⟩, hm0⟩, hm'⟩
    have hb3 : ∀ (e : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ)) (P : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P],
        (∀ w, (e w).1 * (e w).2.1 * (e w).2.2.1 * (e w).2.2.2 = w.1 * w.2.1 * w.2.2.1 * w.2.2.2) →
        (∀ w ∈ S.filter P, (e w).1.Prime ∧ (e w).2.1.Prime ∧ (e w).2.2.1.Prime ∧ (e w).2.2.2.Prime ∧
          (e w).1 ≤ X ∧ (e w).2.1 ≤ X ∧ (e w).2.2.1 ≤ X ∧ (e w).2.2.2 ≤ X) →
        (∀ w ∈ S.filter P, (e w).1 * (e w).2.1 * (e w).2.2.1 = m) →
        ∑ w ∈ S.filter P, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
      intro e P _ hmul hpr heq_m
      have heq : ∑ w ∈ S.filter P, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
          ∑ u ∈ (S.filter P).image e, siftSum oneWeight X (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) (e.symm u).2.2.2 := by
        symm; rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        refine Finset.sum_congr rfl fun w _ => by rw [hmul, Equiv.symm_apply_apply]
      rw [heq]
      refine tail_4var_hit_le hX env hm_lo hm_hi _ ?_ (Or.inr (Or.inl ?_))
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have h := hpr w hw
        exact ⟨h.1.one_le, h.2.2.2.2.1, h.2.1.one_le, h.2.2.2.2.2.1,
               h.2.2.1.one_le, h.2.2.2.2.2.2.1, h.2.2.2.1.one_le, h.2.2.2.2.2.2.2⟩
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have h := hpr w hw; have hm' := heq_m w hw
        exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨(e w).2.1 * (e w).2.2.1, by rw [← hm']; ring⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨(e w).1 * (e w).2.2.1, by rw [← hm']; ring⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.2.1, ⟨(e w).1 * (e w).2.1, by rw [← hm']; ring⟩, hm0⟩, hm'⟩
    let e1234 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) := Equiv.refl _
    let e1324 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.1, w.2.2.1, w.2.1, w.2.2.2), fun w => (w.1, w.2.2.1, w.2.1, w.2.2.2),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e1423 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.1, w.2.2.2, w.2.1, w.2.2.1), fun w => (w.1, w.2.2.1, w.2.2.2, w.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e2314 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.2.1, w.2.2.1, w.1, w.2.2.2), fun w => (w.2.2.1, w.1, w.2.1, w.2.2.2),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e2413 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.2.1, w.2.2.2, w.1, w.2.2.1), fun w => (w.2.2.1, w.1, w.2.2.2, w.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e3412 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.2.2.1, w.2.2.2, w.1, w.2.1), fun w => (w.2.2.1, w.2.2.2, w.1, w.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e1243 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.1, w.2.1, w.2.2.2, w.2.2.1), fun w => (w.1, w.2.1, w.2.2.2, w.2.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e1342 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.1, w.2.2.1, w.2.2.2, w.2.1), fun w => (w.1, w.2.2.2, w.2.1, w.2.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    let e2341 : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
      ⟨fun w => (w.2.1, w.2.2.1, w.2.2.2, w.1), fun w => (w.2.2.2, w.1, w.2.1, w.2.2.1),
       fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩
    have h1 := hb2 e1234 (fun w => w.1 * w.2.1 = m) (fun _ => rfl)
      (fun w hw => hS w (Finset.mem_filter.mp hw).1) (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h2 := hb2 e1324 (fun w => w.1 * w.2.2.1 = m) (fun w => by dsimp [e1324]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h3 := hb2 e1423 (fun w => w.1 * w.2.2.2 = m) (fun w => by dsimp [e1423]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h4 := hb2 e2314 (fun w => w.2.1 * w.2.2.1 = m) (fun w => by dsimp [e2314]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h5 := hb2 e2413 (fun w => w.2.1 * w.2.2.2 = m) (fun w => by dsimp [e2413]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.2.1, h.2.2.2.1, h.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h6 := hb2 e3412 (fun w => w.2.2.1 * w.2.2.2 = m) (fun w => by dsimp [e3412]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h7 := hb3 e1234 (fun w => w.1 * w.2.1 * w.2.2.1 = m) (fun _ => rfl)
      (fun w hw => hS w (Finset.mem_filter.mp hw).1) (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h8 := hb3 e1243 (fun w => w.1 * w.2.1 * w.2.2.2 = m) (fun w => by dsimp [e1243]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h9 := hb3 e1342 (fun w => w.1 * w.2.2.1 * w.2.2.2 = m) (fun w => by dsimp [e1342]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h10 := hb3 e2341 (fun w => w.2.1 * w.2.2.1 * w.2.2.2 = m) (fun w => by dsimp [e2341]; ring)
      (fun w hw => by have h := hS w (Finset.mem_filter.mp hw).1; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.1⟩)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
    have h11 : ∑ w ∈ S.filter (fun w => w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
        η * (X : ℝ) / Real.log (X : ℝ) := by
      refine tail_4var_hit_le hX env hm_lo hm_hi _ ?_ (Or.inr (Or.inr ?_))
      · intro w hw; have h := hS w (Finset.mem_filter.mp hw).1
        exact ⟨h.1.one_le, h.2.2.2.2.1, h.2.1.one_le, h.2.2.2.2.2.1,
               h.2.2.1.one_le, h.2.2.2.2.2.2.1, h.2.2.2.1.one_le, h.2.2.2.2.2.2.2⟩
      · intro w hw; have h := hS w (Finset.mem_filter.mp hw).1; have hm' := (Finset.mem_filter.mp hw).2
        exact ⟨Nat.mem_primeFactors.mpr ⟨h.1, ⟨w.2.1 * w.2.2.1 * w.2.2.2, by rw [← hm']; ring⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.1, ⟨w.1 * w.2.2.1 * w.2.2.2, by rw [← hm']; ring⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.2.1, ⟨w.1 * w.2.1 * w.2.2.2, by rw [← hm']; ring⟩, hm0⟩,
               Nat.mem_primeFactors.mpr ⟨h.2.2.2.1, ⟨w.1 * w.2.1 * w.2.2.1, by rw [← hm']; ring⟩, hm0⟩, hm'⟩
    have hs1 := hsplit (fun w => w.1 * w.2.1 = m)
      (fun w => w.1 * w.2.2.1 = m ∨ w.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 = m ∨ w.2.1 * w.2.2.2 = m ∨
        w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs2 := hsplit (fun w => w.1 * w.2.2.1 = m)
      (fun w => w.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 = m ∨ w.2.1 * w.2.2.2 = m ∨
        w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs3 := hsplit (fun w => w.1 * w.2.2.2 = m)
      (fun w => w.2.1 * w.2.2.1 = m ∨ w.2.1 * w.2.2.2 = m ∨
        w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs4 := hsplit (fun w => w.2.1 * w.2.2.1 = m)
      (fun w => w.2.1 * w.2.2.2 = m ∨
        w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs5 := hsplit (fun w => w.2.1 * w.2.2.2 = m)
      (fun w => w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs6 := hsplit (fun w => w.2.2.1 * w.2.2.2 = m)
      (fun w => w.1 * w.2.1 * w.2.2.1 = m ∨ w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs7 := hsplit (fun w => w.1 * w.2.1 * w.2.2.1 = m)
      (fun w => w.1 * w.2.1 * w.2.2.2 = m ∨
        w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs8 := hsplit (fun w => w.1 * w.2.1 * w.2.2.2 = m)
      (fun w => w.1 * w.2.2.1 * w.2.2.2 = m ∨ w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs9 := hsplit (fun w => w.1 * w.2.2.1 * w.2.2.2 = m)
      (fun w => w.2.1 * w.2.2.1 * w.2.2.2 = m ∨ w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    have hs10 := hsplit (fun w => w.2.1 * w.2.2.1 * w.2.2.2 = m) (fun w => w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = m)
    linarith
  have hsub : S.filter (fun w => ¬ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2) ⊆
      S.filter (fun w => w.1 * w.2.1 = C.z₃ ∨ w.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.2.2 = C.z₃ ∨
          w.2.1 * w.2.2.1 = C.z₃ ∨ w.2.1 * w.2.2.2 = C.z₃ ∨ w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃) ∪
      S.filter (fun w => w.1 * w.2.1 = C.z₆ ∨ w.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.2.2 = C.z₆ ∨
          w.2.1 * w.2.2.1 = C.z₆ ∨ w.2.1 * w.2.2.2 = C.z₆ ∨ w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆) := by
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hnot
    exact hw'.2 ⟨
      fun h => hnot (Or.inl ⟨hw'.1, Or.inl h⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inl h)⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inl h))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))⟩),
      fun h => hnot (Or.inl ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inl h⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inl h)⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inl h))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))⟩),
      fun h => hnot (Or.inr ⟨hw'.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))⟩)⟩
  have hle : ∑ w ∈ S.filter (fun w => ¬ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (∑ w ∈ S.filter (fun w => w.1 * w.2.1 = C.z₃ ∨ w.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.2.2 = C.z₃ ∨
          w.2.1 * w.2.2.1 = C.z₃ ∨ w.2.1 * w.2.2.2 = C.z₃ ∨ w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S.filter (fun w => w.1 * w.2.1 = C.z₆ ∨ w.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.2.2 = C.z₆ ∨
          w.2.1 * w.2.2.1 = C.z₆ ∨ w.2.1 * w.2.2.2 = C.z₆ ∨ w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w) ?_
    let A := S.filter (fun w => w.1 * w.2.1 = C.z₃ ∨ w.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.2.2 = C.z₃ ∨
          w.2.1 * w.2.2.1 = C.z₃ ∨ w.2.1 * w.2.2.2 = C.z₃ ∨ w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₃ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₃)
    let B := S.filter (fun w => w.1 * w.2.1 = C.z₆ ∨ w.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.2.2 = C.z₆ ∨
          w.2.1 * w.2.2.1 = C.z₆ ∨ w.2.1 * w.2.2.2 = C.z₆ ∨ w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 = C.z₆ ∨ w.1 * w.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨ w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆ ∨
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 = C.z₆)
    have hun := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
    have hinter : 0 ≤ ∑ w ∈ A ∩ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
      Finset.sum_nonneg fun w _ => hnn w
    linarith
  have hz3_lo : natPowX X DropCert.TH2 ≤ C.z₃ := by rw [maynardDecimalCutoffs_z3]
  have hz6_lo : natPowX X DropCert.TH2 ≤ C.z₆ := by
    rw [maynardDecimalCutoffs_z6]; exact natPowX_mono hX1 (by unfold DropCert.TH2 DropCert.Z6; norm_num)
  have hz3_hi : C.z₃ ≤ X := le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X))
  have hz6_hi : C.z₆ ≤ X := C.h6X
  linarith [hone C.z₃ hz3_lo hz3_hi, hone C.z₆ hz6_lo hz6_hi]

end MultiVarHelpers

end Maynard2019PrimesMissingDecimalDigit

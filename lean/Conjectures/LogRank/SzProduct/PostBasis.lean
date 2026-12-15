import Conjectures.LogRank.SzProduct.Base

/- Song–Zhang, Lemma 3.11. Instead of taking a union of majority-vote
failures, filter on the sum of squared prediction errors over a row basis. -/

namespace SZC.Post
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma keep {p : X → ℝ} (hp : Law p) (G : Finset X) (r : X → ℝ) (h : ∀ i, 0 ≤ r i) :
    (∑ i ∈ G, p i) - (∑ i ∈ G, p i * r i) ≤ ∑ i ∈ G.filter (fun i => r i < 1), p i := by
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · exact sub_le_self _ (mul_nonneg (hp.1 i) (h i))
  · exact sub_nonpos.mpr (le_mul_of_one_le_right (hp.1 i) (by linarith))

lemma sign_unique {x y b : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hx' : (x - b)^2 < 1) (hy' : (y - b)^2 < 1) : x = y := by
  rcases sq_eq_one_iff.mp hx with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hy with rfl|rfl <;>
    first | rfl | nlinarith only [hx',hy',sq_nonneg b]

lemma fiber {S : Matrix X Y ℝ} {d : ℕ} {ρ : Y → ℝ}
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d) (hρ : Law ρ)
    (H : Finset X) (b : X → ℝ)
    (he : ∀ i ∈ H, 4 * (d:ℝ) * (∑ j, ρ j * (S i j - b i)^2) < 1) :
    ∃ B : Finset Y, 3/4 ≤ ∑ j ∈ B, ρ j ∧
      ∀ i ∈ H, ∀ j ∈ B, ∀ l ∈ B, S i j = S i l := by
  let U := S.row '' (H : Set X)
  let k := Module.finrank ℝ (Submodule.span ℝ U)
  have hk : k ≤ d := by
    apply le_trans _ hr
    rw [S.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
  obtain ⟨u,hu,hsu,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ U
  have hx (t : Fin k) : ∃ i ∈ H, S.row i = u t := hu t
  choose g hg hrow using hx
  let r (j : Y) := ∑ t : Fin k, (S (g t) j - b (g t))^2
  have hn (j : Y) : 0 ≤ r j := sum_nonneg fun t _ => sq_nonneg _
  have he' : 4 * (d:ℝ) * (∑ j, ρ j * r j) ≤ (d : ℝ) := by
    calc
      _ = ∑ t : Fin k, 4 * (d:ℝ) * (∑ j, ρ j * (S (g t) j - b (g t))^2) := by
        simp only [r, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _ : Fin k, (1 : ℝ) := sum_le_sum fun t _ => (he (g t) (hg t)).le
      _ = k := by simp
      _ ≤ _ := by exact_mod_cast hk
  have herr : (∑ j, ρ j * r j) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * d by positivity)
    linarith only [he']
  let B := univ.filter (fun j => r j < 1)
  have hB : 3/4 ≤ ∑ j ∈ B, ρ j := by
    apply le_trans _ (keep hρ univ r hn)
    rw [hρ.2]
    linarith only [herr]
  have herr' (t : Fin k) {j : Y} (hj : j ∈ B) : (S (g t) j - b (g t))^2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun l : Fin k => (S (g l) j - b (g l))^2)
      (fun _ _ => sq_nonneg _) (mem_univ t)) (mem_filter.mp hj).2
  refine ⟨B,hB,?_⟩
  intro i hi j hj l hl
  have hv (v : Y → ℝ) (hm : v ∈ Submodule.span ℝ (Set.range u)) : v j = v l := by
    induction hm using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t,rfl⟩ := hv
      rw [← hrow t]
      exact sign_unique (hs _ _) (hs _ _) (herr' t hj) (herr' t hl)
    | zero => rfl
    | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
    | smul c x _ hx => simp only [Pi.smul_apply, hx]
  refine hv (S.row i) ?_
  rw [hsu]
  exact Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype X] [Fintype Y] in
lemma mono_color {S : Matrix X Y ℝ} {p : X → ℝ} {ρ : Y → ℝ}
    (hs : ∀ i j, S i j ^ 2 = 1)
    (H : Finset X) (B : Finset Y) (hH : 1/4 ≤ ∑ i ∈ H, p i)
    (hB : 3/4 ≤ ∑ j ∈ B, ρ j)
    (hr : ∀ i ∈ H, ∀ j ∈ B, ∀ l ∈ B, S i j = S i l) :
    ∃ A : Finset X, 1/8 ≤ ∑ i ∈ A, p i ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, S i j = a := by
  have hne : B.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hB
    norm_num at hB
  obtain ⟨l,hl⟩ := hne
  have hh := sum_filter_add_sum_filter_not H (fun i => S i l = 1) p
  by_cases h : 1/8 ≤ ∑ i ∈ H.filter (fun i => S i l = 1), p i
  · refine ⟨_,h,1,?_⟩
    intro i hi j hj
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact (hr i hi j hj l hl).trans hv
  · refine ⟨H.filter (fun i => ¬ S i l = 1),by linarith only [h,hH,hh],-1,?_⟩
    intro i hi j hj
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact (hr i hi j hj l hl).trans ((sq_eq_one_iff.mp (hs i l)).resolve_left hv)

theorem clean {S : Matrix X Y ℝ} {d : ℕ} {p : X → ℝ} {ρ : Y → ℝ}
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp : Law p) (hρ : Law ρ) (G : Finset X) (b : X → ℝ)
    (hG : 1/2 ≤ ∑ i ∈ G, p i)
    (he : 4 * (d:ℝ) * (∑ i ∈ G, p i * ∑ j, ρ j * (S i j - b i)^2) ≤ 1/16) :
    ∃ (A : Finset X) (B : Finset Y),
      1/8 ≤ ∑ i ∈ A, p i ∧ 3/4 ≤ ∑ j ∈ B, ρ j ∧
      ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, S i j = a := by
  let r (i : X) := 4 * (d:ℝ) * (∑ j, ρ j * (S i j - b i)^2)
  let H := G.filter (fun i => r i < 1)
  have hn (i : X) : 0 ≤ r i :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (hρ.1 j) (sq_nonneg _))
  have hH : 1/4 ≤ ∑ i ∈ H, p i := by
    have hsum : ∑ i ∈ G, p i * r i ≤ 1/16 := by
      apply le_trans _ he
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)
    apply le_trans _ (keep hp G r hn)
    linarith only [hG,hsum]
  obtain ⟨B,hB,hrow⟩ := fiber hs hd hr hρ H b fun _ hi => (mem_filter.mp hi).2
  obtain ⟨A,hA,ha⟩ := mono_color hs H B hH hB hrow
  exact ⟨A,B,hA,hB,ha⟩

end SZC.Post

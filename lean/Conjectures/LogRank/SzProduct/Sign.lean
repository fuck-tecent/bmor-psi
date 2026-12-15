import Conjectures.LogRank.SzProduct.Orientation

/-! Replace a binary matrix by its sign matrix, prepare the two marginals,
and return the extracted rectangle to the original row and column sets. -/
namespace SZC
open Matrix Finset
open scoped Classical
noncomputable section

def Prepare (n k a : ℝ) : Prop :=
  ∀ {m l : ℕ} (S : Matrix (Fin m) (Fin l) ℝ), (∀ i j, S i j ^ 2 = 1) →
    (S.rank : ℝ) ≤ n + 1 → ∀ p, Full p →
    ∃ (r : ℕ) (f : Fin r → Fin m) (w : Fin r → ℝ),
      Function.Injective f ∧ (∀ i, w i ≤ Real.exp a * p (f i)) ∧
        Adapted n k w (S.submatrix f id)

def Anchored (n : ℕ) (k b : ℝ) : Prop :=
  ∀ {m l d : ℕ} {p : Fin m → ℝ} {q : Fin l → ℝ}
    {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
    {W J : Matrix (Fin d) (Fin d) ℝ},
    m ≤ 2^n → l ≤ 2^n → d ≤ n+1 →
    Anchors n k p q s v σ W J → HasRect (paired s v) p q (Real.exp (-b))

variable {m l n r t : ℕ} {k a b : ℝ}

def toSign (M : Matrix (Fin m) (Fin l) ℝ) : Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i j => 2 * M i j - 1

lemma toSign_rank (M : Matrix (Fin m) (Fin l) ℝ) : (toSign M).rank ≤ M.rank + 1 := by
  let e := (1 : Fin m → ℝ)
  have he : Module.finrank ℝ (Submodule.span ℝ ({e} : Set (Fin m → ℝ))) ≤ 1 := by
    by_cases h : e = 0
    · rw [Submodule.span_singleton_eq_bot.mpr h]; simp
    · exact (finrank_span_singleton h).le
  have hh : Submodule.span ℝ (Set.range (toSign M).col) ≤
      Submodule.span ℝ (Set.range M.col) ⊔ Submodule.span ℝ ({e} : Set (Fin m → ℝ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h : (toSign M).col j = (2:ℝ) • M.col j - e := by
      funext i
      rfl
    rw [h]
    exact sub_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩))) (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton e)))
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hh).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left he _))

lemma Adapted.cols {A : Matrix (Fin m) (Fin l) ℝ} {p : Fin m → ℝ} {n : ℝ}
    (ha : Adapted n k p A) (g : Fin t → Fin l) :
    Adapted n k p (A.submatrix id g) := by
  refine ⟨ha.full, fun u hu hs => ha.control u hu ?_⟩
  have sub : Set.range (A.submatrix id g).col ⊆ Set.range A.col := by
    rintro _ ⟨j, rfl⟩
    exact ⟨g j, rfl⟩
  exact fun i => Submodule.span_mono sub (hs i)

private lemma sign_pull (M : Matrix (Fin m) (Fin l) ℝ)
    {p : Fin m → ℝ} {q : Fin l → ℝ} (hp : Full p)
    {f : Fin r → Fin m} {g : Fin t → Fin l} {w : Fin r → ℝ} {v : Fin t → ℝ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hw : ∀ i, w i ≤ Real.exp a * p (f i)) (hv : ∀ i, v i ≤ Real.exp a * q (g i))
    (hq' : Full v)
    (h : HasRect ((toSign M).submatrix f g) w v (Real.exp (-b) / 2)) :
    HasRect M p q (Real.exp (-(2*a+b+Real.log 2))) := by
  obtain ⟨A,B,hm,c,hc⟩ := h
  refine ⟨A.image f,B.image g,?_,(c+1)/2,?_⟩
  · have hh : ∑ i ∈ A, w i ≤ Real.exp a * ∑ i ∈ A.image f, p i := by
      rw [sum_image hf.injOn, mul_sum]
      exact sum_le_sum fun i _ => hw i
    have ht : ∑ j ∈ B, v j ≤ Real.exp a * ∑ j ∈ B.image g, q j := by
      rw [sum_image hg.injOn, mul_sum]
      exact sum_le_sum fun i _ => hv i
    have ep : 0 ≤ Real.exp a * ∑ i ∈ A.image f, p i :=
      mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (hp.1 _).le)
    have eb := hm.trans (mul_le_mul hh ht (sum_nonneg fun _ _ => (hq'.1 _).le) ep)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (2*a))
    rw [← Real.exp_add, show 2*a + -(2*a+b+Real.log 2) = -b - Real.log 2 by ring,
      Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact eb.trans_eq (by rw [two_mul, Real.exp_add]; ring)
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have he : 2 * M (f x) (g y) - 1 = c := hc x hx y hy
    linarith only [he]

lemma from_sign {m l n : ℕ} {k a b : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hp : Prepare n k a) (hb : Anchored n k b)
    (M : Matrix (Fin m) (Fin l) ℝ) (hM : Bit M) (hr : M.rank ≤ n)
    (hm : m ≤ 2^n) (hl : l ≤ 2^n)
    (p : Fin m → ℝ) (q : Fin l → ℝ) (hp' : Full p) (hq' : Full q) :
    HasRect M p q (Real.exp (-(2*a+b+Real.log 2))) := by
  let S := toSign M
  have hs (i j) : S i j ^ 2 = 1 := by
    rcases hM i j with h|h <;> norm_num [S, toSign, h]
  have hdr : S.rank ≤ n + 1 := (toSign_rank M).trans (Nat.add_le_add_right hr 1)
  have hd : (S.rank : ℝ) ≤ (n:ℝ) + 1 := by exact_mod_cast hdr
  obtain ⟨r,f,w,hf,hw,hw'⟩ := hp S hs hd p hp'
  obtain ⟨t,g,v,hg,hv,hv'⟩ := hp Sᵀ (fun i j => hs j i) (by rwa [rank_transpose]) q hq'
  let A := S.submatrix f g
  have hA : Adapted n k w A := hw'.cols g
  have hB : Adapted n k v Aᵀ := hv'.cols f
  have hr' : r ≤ 2^n := (show r ≤ m by simpa using Fintype.card_le_of_injective f hf).trans hm
  have ht' : t ≤ 2^n := (show t ≤ l by simpa using Fintype.card_le_of_injective g hg).trans hl
  have hD : A.rank ≤ n+1 := (rank_submatrix_le S f g).trans hdr
  apply sign_pull M hp' hf hg hw hv hB.full
  obtain ⟨σ,u,z,ha|ha⟩ := orient (by exact_mod_cast hn) hk
    (fun i j => hs (f i) (g j)) hA hB
  · obtain ⟨s,μ,X,W,J,hs',he,he'⟩ := ha.extract
    exact he' _ (hb (hs'.trans hr') ht' hD he)
  · obtain ⟨s,μ,X,W,J,hs',he,he'⟩ := ha.extract
    exact HasRect.flip (he' _ (hb (hs'.trans ht') hr' hD he))

end
end SZC

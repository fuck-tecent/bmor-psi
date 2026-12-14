import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev002
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev003
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev006
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev007
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev008
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev009
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.RemovableSingularity

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.InterpFormula -/
section
open Finset Metric Complex

namespace Matveev

namespace InterpFormula

section Residue

variable {ι : Type*} [Fintype ι]

noncomputable def W (a : ι → ℂ) (l : List ι) (ζ : ℂ) : ℂ := (l.map fun i ↦ ζ - a i).prod

omit [Fintype ι] in
lemma W_cons (a : ι → ℂ) (i : ι) (l : List ι) (ζ : ℂ) :
    W a (i :: l) ζ = (ζ - a i) * W a l ζ := by simp [W]

omit [Fintype ι] in
lemma W_perm (a : ι → ℂ) {l l' : List ι} (h : l.Perm l') (ζ : ℂ) : W a l ζ = W a l' ζ :=
  (h.map _).prod_eq

omit [Fintype ι] in
lemma W_ne_zero (a : ι → ℂ) (l : List ι) {ζ : ℂ} (h : ∀ i, ζ ≠ a i) : W a l ζ ≠ 0 := by
  unfold W
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h0
  exact h i (sub_eq_zero.mp hi)

omit [Fintype ι] in
lemma differentiable_W (a : ι → ℂ) (l : List ι) : Differentiable ℂ (W a l) := by
  induction l with
  | nil =>
    rw [show W a [] = fun _ ↦ (1 : ℂ) from funext fun ζ ↦ by simp [W]]
    exact differentiable_const _
  | cons i l ih =>
    rw [show W a (i :: l) = fun ζ ↦ (ζ - a i) * W a l ζ from funext fun ζ ↦ W_cons a i l ζ]
    exact (differentiable_id.sub_const _).mul ih

theorem circle_eq_sum (a : ι → ℂ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R) (hsep : ∀ i j, i ≠ j → a j ∉ closedBall (a i) r)
    (l : List ι) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∮ ζ in C(0, R), F ζ / W a l ζ) = ∑ i, ∮ ζ in C(a i, r), F ζ / W a l ζ := by
  classical
  have hb : ∀ ζ ∈ sphere (0 : ℂ) R, ∀ i, ζ ≠ a i := fun ζ hζ i h ↦ by
    have := ha i
    rw [← h, mem_ball, mem_sphere.mp hζ] at this
    exact lt_irrefl _ this
  have hs : ∀ j, ∀ ζ ∈ sphere (a j) r, ∀ i, ζ ≠ a i := fun j ζ hζ i h ↦ by
    by_cases hij : j = i
    · subst hij
      rw [h, mem_sphere, dist_self] at hζ
      exact hr.ne hζ
    · exact hsep j i hij (h ▸ sphere_subset_closedBall hζ)
  have hintg : ∀ (l : List ι) (G : ℂ → ℂ), Differentiable ℂ G →
      CircleIntegrable (fun ζ ↦ G ζ / W a l ζ) 0 R ∧
      ∀ j, CircleIntegrable (fun ζ ↦ G ζ / W a l ζ) (a j) r := fun l G hG ↦
    ⟨(hG.continuous.continuousOn.div (differentiable_W a l).continuous.continuousOn
        fun ζ hζ ↦ W_ne_zero a l (hb ζ hζ)).circleIntegrable hR.le,
      fun j ↦ (hG.continuous.continuousOn.div (differentiable_W a l).continuous.continuousOn
        fun ζ hζ ↦ W_ne_zero a l (hs j ζ hζ)).circleIntegrable hr.le⟩
  
  have hadd : ∀ (l l₁ l₂ : List ι) (G G₁ G₂ : ℂ → ℂ), Differentiable ℂ G₁ → Differentiable ℂ G₂ →
      (∀ ζ, (∀ i, ζ ≠ a i) → G ζ / W a l ζ = G₁ ζ / W a l₁ ζ + G₂ ζ / W a l₂ ζ) →
      ((∮ ζ in C(0, R), G₁ ζ / W a l₁ ζ) = ∑ i, ∮ ζ in C(a i, r), G₁ ζ / W a l₁ ζ) →
      ((∮ ζ in C(0, R), G₂ ζ / W a l₂ ζ) = ∑ i, ∮ ζ in C(a i, r), G₂ ζ / W a l₂ ζ) →
      (∮ ζ in C(0, R), G ζ / W a l ζ) = ∑ i, ∮ ζ in C(a i, r), G ζ / W a l ζ := by
    intro l l₁ l₂ G G₁ G₂ h₁ h₂ heq hI₁ hI₂
    rw [circleIntegral.integral_congr hR.le fun ζ hζ ↦ heq ζ (hb ζ hζ),
      circleIntegral.integral_add (hintg l₁ G₁ h₁).1 (hintg l₂ G₂ h₂).1, hI₁, hI₂,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [circleIntegral.integral_congr hr.le fun ζ hζ ↦ heq ζ (hs i ζ hζ),
      circleIntegral.integral_add ((hintg l₁ G₁ h₁).2 i) ((hintg l₂ G₂ h₂).2 i)]
  induction hN : l.length generalizing l F with
  | zero =>
    rw [List.length_eq_zero_iff] at hN
    subst hN
    simp only [W, List.map_nil, List.prod_nil, div_one]
    rw [hF.diffContOnCl.circleIntegral_eq_zero hR.le,
      sum_eq_zero fun i _ ↦ hF.diffContOnCl.circleIntegral_eq_zero hr.le]
  | succ N ih =>
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hN
    have ht : t.length = N := by simpa using hN
    
    have hconst : ∀ c : ℂ, (∮ ζ in C(0, R), c / W a (i :: t) ζ) =
        ∑ j, ∮ ζ in C(a j, r), c / W a (i :: t) ζ := by
      intro c
      by_cases hall : ∀ j ∈ t, j = i
      · 
        have hW : ∀ ζ, c / W a (i :: t) ζ = c * (ζ - a i) ^ (-((N : ℤ) + 1)) := fun ζ ↦ by
          rw [List.eq_replicate_of_mem hall, ht, W_cons, W, List.map_replicate,
            List.prod_replicate, ← pow_succ', div_eq_mul_inv, zpow_neg]
          norm_cast
        simp only [hW, circleIntegral.integral_const_mul]
        rw [← mul_sum]
        congr 1
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · subst h0
          simp only [Nat.cast_zero, zero_add, zpow_neg_one]
          rw [circleIntegral.integral_sub_inv_of_mem_ball (ha i), sum_eq_single i]
          · rw [circleIntegral.integral_sub_center_inv _ hr.ne']
          · intro j _ hj
            refine DiffContOnCl.circleIntegral_eq_zero hr.le
              (DifferentiableOn.diffContOnCl fun ζ hζ ↦ ?_)
            refine ((differentiableAt_id.sub_const _).inv ?_).differentiableWithinAt
            rw [closure_ball _ hr.ne'] at hζ
            exact sub_ne_zero.mpr fun h ↦ hsep j i hj (h ▸ hζ)
          · exact fun h ↦ absurd (mem_univ i) h
        · have hne : -((N : ℤ) + 1) ≠ -1 := by omega
          rw [circleIntegral.integral_sub_zpow_of_ne hne,
            sum_eq_zero fun j _ ↦ circleIntegral.integral_sub_zpow_of_ne hne _ _ _]
      · 
        push Not at hall
        obtain ⟨j, hj, hji⟩ := hall
        have hperm : t.Perm (j :: t.erase j) := List.perm_cons_erase hj
        have hlen : (t.erase j).length + 1 = N := by
          rw [← ht, hperm.length_eq, List.length_cons]
        have haij : a i - a j ≠ 0 := sub_ne_zero.mpr fun h ↦
          hsep j i hji (by rw [h]; exact mem_closedBall_self hr.le)
        refine hadd _ (i :: t.erase j) (j :: t.erase j) (fun _ ↦ c) (fun _ ↦ c / (a i - a j))
          (fun _ ↦ -(c / (a i - a j))) (differentiable_const _) (differentiable_const _) ?_
          (ih _ (differentiable_const _) (by simpa using hlen))
          (ih _ (differentiable_const _) (by simpa using hlen))
        intro ζ hζ
        have e1 : ζ - a i ≠ 0 := sub_ne_zero.mpr (hζ i)
        have e2 : ζ - a j ≠ 0 := sub_ne_zero.mpr (hζ j)
        have e3 := W_ne_zero a (t.erase j) hζ
        rw [W_cons, W_perm a hperm, W_cons, W_cons]
        field_simp
        ring
    
    have hd : Differentiable ℂ (dslope F (a i)) := by
      rw [← differentiableOn_univ] at hF ⊢
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hF
    refine hadd _ (i :: t) t F (fun _ ↦ F (a i)) (dslope F (a i)) (differentiable_const _) hd ?_
      (hconst _) (ih t hd ht)
    intro ζ hζ
    have e1 : ζ - a i ≠ 0 := sub_ne_zero.mpr (hζ i)
    have e3 := W_ne_zero a t hζ
    have h := sub_smul_dslope F (a i) ζ
    rw [smul_eq_mul] at h
    rw [W_cons, show F ζ = F (a i) + (ζ - a i) * dslope F (a i) ζ by rw [h]; ring]
    field_simp

end Residue

lemma exists_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ ζ, f ζ =
      (∑ τ ∈ range n, iteratedDeriv τ f a / τ.factorial * (ζ - a) ^ τ) + (ζ - a) ^ n * g ζ := by
  have hd : Differentiable ℂ fun ζ ↦ f ζ - (taylorPoly f a n).eval (ζ - a) :=
    hf.sub ((taylorPoly f a n).differentiable.comp (differentiable_id.sub_const a))
  obtain ⟨g, hg, h⟩ := exists_eq_pow_mul hd (a := a) (n := n)
    (natCast_le_analyticOrderAt_of_iteratedDeriv' hd fun k hk ↦
      iteratedDeriv_sub_taylorPoly_eq_zero (hf.analyticAt a) hk)
  refine ⟨g, hg, fun ζ ↦ ?_⟩
  have e : (taylorPoly f a n).eval (ζ - a) =
      ∑ τ ∈ range n, iteratedDeriv τ f a / τ.factorial * (ζ - a) ^ τ := by
    simp [taylorPoly, Polynomial.eval_finsetSum]
  rw [← h ζ, e]
  ring

theorem interp_bound' {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {r R B₁ B₂ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 2) (hzR : ‖z‖ < R)
    (hdisc : ∀ k < X, |apPt X δ k| + r < R) (hz : ∀ k < X, 2 * r ≤ ‖z - (apPt X δ k : ℂ)‖)
    (hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖)
    (hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖) :
    ‖f z‖ ≤ R / (R - ‖z‖) * B₁ +
      ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ := by
  classical
  have hR : 0 < R := (norm_nonneg z).trans_lt hzR
  set x : ℕ → ℂ := fun k ↦ (apPt X δ k : ℂ) with hx
  set Q : ℂ → ℂ := fun ζ ↦ apPc X δ ζ ^ (T + 1) with hQdef
  
  set a : Option (Fin X) → ℂ := fun o ↦ o.elim z fun k ↦ x k with ha
  have hxsep : ∀ j k : ℕ, j ≠ k → r < ‖x k - x j‖ := by
    intro j k hjk
    have h1 : x k - x j = ((((k : ℝ) - j) * δ : ℝ) : ℂ) := by
      simp only [hx, apPt]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    have h2 : (1 : ℝ) ≤ |(k : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (by omega)
      exact_mod_cast this
    nlinarith
  have haball : ∀ i, a i ∈ ball (0 : ℂ) R := by
    rintro (_ | k)
    · exact mem_ball_zero_iff.mpr hzR
    · refine mem_ball_zero_iff.mpr ?_
      change ‖((apPt X δ k : ℝ) : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hdisc k k.2]
  have hsep : ∀ i j, i ≠ j → a j ∉ closedBall (a i) r := by
    rintro (_ | i) (_ | j) hij h <;> rw [mem_closedBall, dist_eq_norm] at h
    · exact hij rfl
    · have h1 := hz j j.2
      rw [← norm_sub_rev] at h1
      change ‖x j - z‖ ≤ r at h
      change 2 * r ≤ ‖x j - z‖ at h1
      linarith
    · have h1 := hz i i.2
      change ‖z - x i‖ ≤ r at h
      change 2 * r ≤ ‖z - x i‖ at h1
      linarith
    · have h1 := hxsep i j fun h' ↦ hij (congrArg some (Fin.ext h'))
      change ‖x j - x i‖ ≤ r at h
      linarith
  set l : List (Option (Fin X)) :=
    none :: (List.replicate (T + 1) ((List.finRange X).map some)).flatten with hl
  have hWl : ∀ ζ, W a l ζ = (ζ - z) * Q ζ := by
    intro ζ
    rw [hl, W_cons]
    congr 1
    simp only [W, List.map_flatten, List.prod_flatten, List.map_replicate, List.prod_replicate,
      List.map_map]
    rw [hQdef]
    congr 1
    rw [apPc, Finset.prod_range, Fin.prod_univ_def]
    rfl
  have hQ0 : ∀ ζ, (∀ k < X, ζ ≠ x k) → Q ζ ≠ 0 := fun ζ h ↦
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (h k (mem_range.mp hk)))
  have hPd : Differentiable ℂ (apPc X δ) := by
    unfold apPc
    exact Differentiable.fun_finsetProd fun k _ ↦ differentiable_id.sub_const _
  have hQd : Differentiable ℂ Q := hPd.pow _
  have hzx : ∀ k < X, z ≠ x k := fun k hk h ↦ by
    have := hz k hk
    rw [show z = (apPt X δ k : ℂ) from h, sub_self, norm_zero] at this
    linarith
  have hq : 0 < ‖Q z‖ := norm_pos_iff.mpr (hQ0 z hzx)
  have key := circle_eq_sum a hR hr haball hsep l hf
  simp only [hWl] at key
  rw [Fintype.sum_option] at key
  
  have hzint : (∮ ζ in C(a none, r), f ζ / ((ζ - z) * Q ζ)) = 2 * Real.pi * I * (f z / Q z) := by
    have hd : DifferentiableOn ℂ (fun ζ ↦ f ζ / Q ζ) (closedBall z r) := fun ζ hζ ↦ by
      refine ((hf ζ).div (hQd ζ) (hQ0 ζ fun k hk h ↦ ?_)).differentiableWithinAt
      have h1 := hz k hk
      rw [mem_closedBall, dist_eq_norm, h, norm_sub_rev] at hζ
      change 2 * r ≤ ‖z - x k‖ at h1
      linarith
    have h := hd.circleIntegral_sub_inv_smul (mem_ball_self hr)
    simp only [smul_eq_mul] at h
    rw [← h]
    refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
    rw [div_mul_eq_div_div, div_right_comm, div_eq_inv_mul]
  
  have hbig : ‖∮ ζ in C(0, R), f ζ / ((ζ - z) * Q ζ)‖ ≤
      2 * Real.pi * R * (B₁ / ((R - ‖z‖) * ‖Q z‖)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ ↦ ?_
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hQζ : 0 < ‖Q ζ‖ := norm_pos_iff.mpr (hQ0 ζ fun k hk h ↦ by
      have h1 := hdisc k hk
      rw [h] at hζR
      change ‖((apPt X δ k : ℝ) : ℂ)‖ = R at hζR
      rw [Complex.norm_real, Real.norm_eq_abs] at hζR
      linarith)
    have h1 : R - ‖z‖ ≤ ‖ζ - z‖ := hζR ▸ norm_sub_norm_le ζ z
    have h0 : 0 < R - ‖z‖ := by linarith
    have h2 : ‖Q z‖ * ‖f ζ‖ ≤ B₁ * ‖Q ζ‖ := hB₁ ζ hζR
    rw [norm_div, norm_mul]
    calc ‖f ζ‖ / (‖ζ - z‖ * ‖Q ζ‖) ≤ ‖f ζ‖ / ((R - ‖z‖) * ‖Q ζ‖) := by gcongr
      _ ≤ B₁ / ((R - ‖z‖) * ‖Q z‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  
  have hsmall : ∀ k : Fin X, ‖∮ ζ in C(a (some k), r), f ζ / ((ζ - z) * Q ζ)‖ ≤
      2 * Real.pi * ((∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ) * B₂ / ‖Q z‖) := by
    intro k
    change ‖∮ ζ in C(x k, r), f ζ / ((ζ - z) * Q ζ)‖ ≤ _
    obtain ⟨g, hg, hfg⟩ := exists_taylor hf (x k) (T + 1)
    set p : ℂ → ℂ := fun ζ ↦
      ∑ τ ∈ range (T + 1), iteratedDeriv τ f (x k) / τ.factorial * (ζ - x k) ^ τ with hp
    set P' : ℂ → ℂ := fun ζ ↦ ∏ j ∈ (range X).erase k, (ζ - x j) with hP'
    have hP'd : Differentiable ℂ P' :=
      Differentiable.fun_finsetProd fun j _ ↦ differentiable_id.sub_const _
    have hQP : ∀ ζ, Q ζ = (ζ - x k) ^ (T + 1) * P' ζ ^ (T + 1) := fun ζ ↦ by
      rw [← mul_pow]
      change apPc X δ ζ ^ (T + 1) = ((ζ - x k) * ∏ j ∈ (range X).erase k, (ζ - x j)) ^ (T + 1)
      rw [mul_prod_erase (range X) (fun j ↦ ζ - x j) (mem_range.mpr k.2)]
      rfl
    have hzin : ∀ ζ ∈ closedBall (x k) r, r ≤ ‖ζ - z‖ := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ
      have h1 : 2 * r ≤ ‖z - x k‖ := hz k k.2
      have h2 : ‖z - x k‖ ≤ ‖ζ - z‖ + ‖ζ - x k‖ := by
        rw [norm_sub_rev ζ z]
        exact norm_sub_le_norm_sub_add_norm_sub z ζ (x k)
      linarith
    have hP'0 : ∀ ζ ∈ closedBall (x k) r, P' ζ ≠ 0 := fun ζ hζ ↦
      prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦ by
        have h1 := hxsep k j (mem_erase.mp hj).1.symm
        rw [mem_closedBall, dist_eq_norm, h] at hζ
        linarith
    have hne : ∀ ζ ∈ sphere (x k) r, ζ - x k ≠ 0 := fun ζ hζ h ↦ by
      rw [mem_sphere, dist_eq_norm, h, norm_zero] at hζ
      exact hr.ne hζ
    have hz0 : ∀ ζ ∈ closedBall (x k) r, ζ - z ≠ 0 := fun ζ hζ ↦
      norm_pos_iff.mp (hr.trans_le (hzin ζ hζ))
    have hQs : ∀ ζ ∈ sphere (x k) r, Q ζ ≠ 0 := fun ζ hζ ↦ by
      rw [hQP]
      exact mul_ne_zero (pow_ne_zero _ (hne ζ hζ))
        (pow_ne_zero _ (hP'0 ζ (sphere_subset_closedBall hζ)))
    have hpd : Differentiable ℂ p := Differentiable.fun_sum fun τ _ ↦
      ((differentiable_id.sub_const _).pow _).const_mul _
    
    have hrem : DifferentiableOn ℂ (fun ζ ↦ g ζ / ((ζ - z) * P' ζ ^ (T + 1)))
        (closedBall (x k) r) := fun ζ hζ ↦
      ((hg ζ).div ((differentiableAt_id.sub_const z).mul ((hP'd ζ).pow _))
        (mul_ne_zero (hz0 ζ hζ) (pow_ne_zero _ (hP'0 ζ hζ)))).differentiableWithinAt
    have hsplit : (∮ ζ in C(x k, r), f ζ / ((ζ - z) * Q ζ)) =
        ∮ ζ in C(x k, r), p ζ / ((ζ - z) * Q ζ) := by
      have h0 : (∮ ζ in C(x k, r), g ζ / ((ζ - z) * P' ζ ^ (T + 1))) = 0 :=
        (hrem.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
      have h1 : CircleIntegrable (fun ζ ↦ p ζ / ((ζ - z) * Q ζ)) (x k) r :=
        (hpd.continuous.continuousOn.div
          ((differentiable_id.sub_const z).mul hQd).continuous.continuousOn fun ζ hζ ↦
            mul_ne_zero (hz0 ζ (sphere_subset_closedBall hζ)) (hQs ζ hζ)).circleIntegrable hr.le
      have h2 : CircleIntegrable (fun ζ ↦ g ζ / ((ζ - z) * P' ζ ^ (T + 1))) (x k) r :=
        (hrem.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
      rw [← add_zero (∮ ζ in C(x k, r), p ζ / ((ζ - z) * Q ζ)), ← h0,
        ← circleIntegral.integral_add h1 h2]
      refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
      have e1 := hz0 ζ (sphere_subset_closedBall hζ)
      have e2 := pow_ne_zero (T + 1) (hne ζ hζ)
      have e3 := pow_ne_zero (T + 1) (hP'0 ζ (sphere_subset_closedBall hζ))
      change f ζ / ((ζ - z) * Q ζ) = p ζ / ((ζ - z) * Q ζ) + g ζ / ((ζ - z) * P' ζ ^ (T + 1))
      rw [hfg ζ, hQP, add_div]
      congr 1
      field_simp
    rw [hsplit]
    set S := ∑ τ ∈ range (T + 1), ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ with hS
    have hS0 : 0 ≤ S := sum_nonneg fun τ _ ↦ by positivity
    refine (circleIntegral.norm_integral_le_of_norm_le_const (C := S * B₂ / (r * ‖Q z‖)) hr.le
      fun ζ hζ ↦ ?_).trans (le_of_eq (by field_simp))
    have hζr : ‖ζ - x k‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hζ
    have hpS : ‖p ζ‖ ≤ S := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun τ _ ↦ by
      rw [norm_mul, norm_div, norm_pow, hζr, Complex.norm_natCast]))
    have h1 := hzin ζ (sphere_subset_closedBall hζ)
    have hQζ : 0 < ‖Q ζ‖ := norm_pos_iff.mpr (hQs ζ hζ)
    have h2 : ‖Q z‖ ≤ B₂ * ‖Q ζ‖ := hB₂ k k.2 ζ hζr
    rw [norm_div, norm_mul]
    calc ‖p ζ‖ / (‖ζ - z‖ * ‖Q ζ‖) ≤ S / (r * ‖Q ζ‖) := by gcongr
      _ ≤ S * B₂ / (r * ‖Q z‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hS0 hr.le)
        nlinarith
  
  rw [hzint] at key
  have hfz : 2 * Real.pi * (‖f z‖ / ‖Q z‖) ≤ 2 * Real.pi * R * (B₁ / ((R - ‖z‖) * ‖Q z‖)) +
      ∑ k : Fin X, 2 * Real.pi * ((∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (x k)‖ / τ.factorial * r ^ τ) * B₂ / ‖Q z‖) := by
    have e : 2 * Real.pi * (‖f z‖ / ‖Q z‖) = ‖2 * Real.pi * I * (f z / Q z)‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      simp
    rw [e, eq_sub_of_add_eq key.symm]
    exact (norm_sub_le _ _).trans (add_le_add hbig
      ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ hsmall k)))
  have h0 : 0 < R - ‖z‖ := by linarith
  rw [← mul_sum, mul_assoc (2 * Real.pi), ← mul_add, mul_le_mul_iff_right₀ (by positivity),
    div_le_iff₀ hq, add_mul, sum_mul] at hfz
  refine hfz.trans (le_of_eq ?_)
  rw [Finset.sum_range]
  congr 1
  · field_simp
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_cancel₀ _ hq.ne', sum_mul]

end InterpFormula

end Matveev
end

/- Matveev.LiouvilleForm -/
section
open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

lemma pow_card_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, c ≤ f x) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ hc) h

lemma log_exp_one_mul {x : ℝ} (hx : 0 < x) : log (exp 1 * x) = 1 + log x := by
  rw [log_mul (exp_pos 1).ne' hx.ne', log_exp]

theorem liouville_form (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(((Module.finrank ℚ K : ℝ) + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j)
      ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set Λ := ∑ j, (b j : ℂ) * ℓ j with hΛdef
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (zero_le_logHeight₁ _).trans (hA j)
  have hS0 : 0 ≤ ∑ j, |(b j : ℝ)| * A j := sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hA0 j)
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD0 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hDl : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 := mul_nonneg hD0 hl2.le
  by_cases hbig : 1 / 2 ≤ ‖Λ‖
  · have h := log_le_log (by norm_num) hbig
    rw [one_div, log_inv] at h
    nlinarith
  push Not at hbig
  have hexp : Complex.exp Λ = σ (∏ j, α j ^ b j) := by
    rw [hΛdef, Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_int_mul, hℓ j, map_zpow₀]
  have hne : Complex.exp Λ ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hk0 : k ≠ 0 := by rintro rfl; apply hΛ; rw [hk]; simp
    have : 2 * π ≤ ‖Λ‖ := by
      rw [hk, norm_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos pi_pos, Complex.norm_ofNat, mul_one]
      rw [h2]; nlinarith [pi_pos]
    have := pi_gt_three
    linarith
  have hle : ‖Complex.exp Λ - 1‖ ≤ 2 * ‖Λ‖ := Complex.norm_exp_sub_one_le (by linarith)
  have hpos : 0 < ‖Complex.exp Λ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have htriv := trivial_lower_bound σ (univ : Finset ι) α b
  rw [← hexp] at htriv
  have hsum : ∑ j, ((b j).natAbs : ℝ) * logHeight₁ (α j) ≤ ∑ j, |(b j : ℝ)| * A j :=
    sum_le_sum fun j _ ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _)
  have hlog : log ‖Complex.exp Λ - 1‖ ≤ log 2 + log ‖Λ‖ := by
    rw [← log_mul (by norm_num) (norm_pos_iff.mpr hΛ).ne']
    exact log_le_log hpos hle
  linarith

lemma A_mul_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j)
    (j : ι) : A j * 0.16 ^ (Fintype.card ι - 1) ≤ ∏ i, A i := by
  rw [← mul_prod_erase univ A (mem_univ j)]
  have hA0 : 0 ≤ A j := (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA j)
  refine mul_le_mul_of_nonneg_left ?_ hA0
  have := pow_card_le_prod_real (univ.erase j) A (by norm_num) (fun i _ ↦ hA i)
  rwa [card_erase_of_mem (mem_univ j), card_univ] at this

lemma sum_le_prod {ι : Type*} [Fintype ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j) :
    ∑ j, A j ≤ Fintype.card ι * 6.25 ^ Fintype.card ι * ∏ i, A i := by
  classical
  have hP0 : 0 ≤ ∏ i, A i := prod_nonneg fun i _ ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have h1 : ∀ j, A j ≤ 6.25 ^ Fintype.card ι * ∏ i, A i := by
    intro j
    have h := A_mul_le_prod A hA j
    have hc : (0.16 : ℝ) ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h625 : (6.25 : ℝ) ^ (Fintype.card ι - 1) ≤ 6.25 ^ Fintype.card ι :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc A j = A j * 0.16 ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) := by
          rw [mul_assoc, hc, mul_one]
      _ ≤ (∏ i, A i) * 6.25 ^ (Fintype.card ι - 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (∏ i, A i) * 6.25 ^ Fintype.card ι := mul_le_mul_of_nonneg_left h625 hP0
      _ = _ := by ring
  calc ∑ j, A j ≤ ∑ _j : ι, 6.25 ^ Fintype.card ι * ∏ i, A i := sum_le_sum fun j _ ↦ h1 j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Matveev
end

/- Matveev.RS12Weights -/
/-
The list of weights in this file is
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the list: Akula, PNT+ contributors

Source: https://github.com/teorth/IEANTN, commit 6664139ccebea21ecdb9bd94539fc75d77564794,
`Solutions/RosserSchoenfeld1962.v1/RS12/Weights.lean` (`factorialWeights`), a port of hakonlonmo's
fork of PrimeNumberTheoremAnd.
Changes: the list is split by sign, into `(d, |weight|)`. The rest of this file is new.
-/
section
namespace Matveev

namespace RS12

open PackedCheck

def neg : List (ℕ × ℕ) := [
  (2, 1000000), (3, 1000000), (5, 1000000), (7, 1000000), (11, 1000000), (13, 1000000),
  (18, 1000000), (20, 1000000), (24, 1000000), (30, 2000000), (42, 2000000), (44, 1000000),
  (63, 1000000), (70, 2000000), (78, 205578), (84, 277734), (104, 794422), (105, 2205578),
  (110, 2402378), (130, 2000000), (154, 219841), (156, 574581), (165, 1000000), (180, 483312),
  (182, 2000000), (195, 394321), (198, 1811257), (231, 2000000), (234, 196800), (252, 2722266),
  (273, 2205578), (286, 987431), (360, 1402378), (385, 718645), (420, 108788), (429, 819056),
  (440, 3277734), (455, 2000000), (495, 75412), (616, 1466477), (630, 4296847), (660, 2519652),
  (840, 2562012), (1001, 3172687), (1092, 1939152), (1540, 2707420), (1560, 1955096),
  (1638, 523470), (2145, 701158), (2310, 597013), (2730, 3063059), (2772, 43821), (3640, 2616536),
  (3960, 1589734), (4095, 298593), (4290, 1006349), (6006, 1836980), (6435, 234346),
  (6552, 434282), (12870, 428428), (18018, 870478), (20020, 587950), (27720, 1220010),
  (40040, 1327486), (45045, 1373945), (72072, 1595971), (120120, 1522774), (180180, 1088091),
  (360360, 3387801)]

def pos : List (ℕ × ℕ) := [
  (1, 1000000), (6, 1000000), (10, 1000000), (14, 1000000), (15, 1000000), (21, 1000000),
  (22, 1000000), (26, 1000000), (35, 1000000), (36, 1000000), (39, 205578), (40, 794422),
  (55, 1000000), (65, 1000000), (88, 483312), (90, 1000000), (91, 2000000), (99, 1000000),
  (117, 311110), (120, 1091269), (126, 3000000), (140, 386522), (143, 1613478), (168, 1277734),
  (210, 5205578), (220, 3402378), (260, 1000000), (264, 516688), (280, 193009), (308, 219841),
  (312, 1369003), (315, 1205578), (330, 2607957), (390, 732601), (396, 191622), (462, 2588360),
  (468, 1000000), (504, 487053), (520, 1000000), (546, 4234004), (572, 373953), (585, 155368),
  (693, 1000000), (728, 1794422), (770, 1066094), (780, 1236301), (792, 619635), (819, 894468),
  (910, 1101056), (924, 264640), (1155, 633527), (1260, 1502425), (1287, 1063371), (1320, 929259),
  (1365, 1805477), (1386, 45745), (1430, 848487), (1980, 73427), (2002, 3207271), (2520, 218627),
  (2574, 91909), (3080, 1167780), (3465, 427269), (8008, 177542), (10920, 2466174)]

theorem check_weights : check 29 360360 60 1000000 neg pos = true := by decide +kernel

theorem E_nonneg (n : ℕ) : 0 ≤ E (weights neg pos) n := check_nonneg check_weights n

theorem le_E {n : ℕ} (h1 : 1 ≤ n) (h60 : n < 60) : 1000000 ≤ E (weights neg pos) n := by
  have h := check_sound check_weights (show n < 360360 by omega)
  rw [ite_eq_left ⟨h1, h60⟩] at h
  exact_mod_cast h

end RS12

end Matveev
end

/- Matveev.SiegelBV -/
section
open NumberField Module Matrix Finset
open scoped ComplexConjugate

namespace Matveev.SiegelBV

open DiscHeight NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

section Coordinates

noncomputable def bd (t : ℝ) : index K → ℝ := Sum.elim (fun _ ↦ t) (fun _ ↦ t / √2)

noncomputable def coord (y : index K) : ((K →+* ℂ) → ℂ) →ₗ[ℝ] ℝ where
  toFun c := (mixedEmbedding.stdBasis K).repr (commMap K c) y
  map_add' c d := by simp
  map_smul' r c := by simp

open scoped Classical in
lemma norm_le_of_coord (c : (K →+* ℂ) → ℂ)
    (hc : ∀ σ, conj (c σ) = c (ComplexEmbedding.conjugate σ)) {t : ℝ} (ht : 0 < t)
    (h : ∀ y, |coord y c| < bd t y) (σ : K →+* ℂ) : ‖c σ‖ ≤ t := by
  obtain ⟨y, rfl⟩ := (indexEquiv K).surjective σ
  have hcomplex : ∀ w : {w : InfinitePlace K // w.IsComplex}, ‖c w.val.embedding‖ ≤ t := fun w ↦ by
    have h0 : |(c w.val.embedding).re| < t / √2 := h (Sum.inr (w, 0))
    have h1 : |(c w.val.embedding).im| < t / √2 := h (Sum.inr (w, 1))
    have h2 : (0 : ℝ) < √2 := by positivity
    have hs : (t / √2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    have h3 : ‖c w.val.embedding‖ ^ 2 ≤ t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← sq_abs, ← sq_abs (Complex.im _)]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h0.le 2
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) ht.le).mp h3
  rcases y with w | ⟨w, j⟩
  · have h0 : |(c w.val.embedding).re| < t := h (Sum.inl w)
    have hreal : conj (c w.val.embedding) = c w.val.embedding := by
      rw [hc, InfinitePlace.conjugate_embedding_eq_of_isReal w.prop]
    have him : (c w.val.embedding).im = 0 := Complex.conj_eq_iff_im.mp hreal
    rw [indexEquiv_apply_isReal, ← Complex.re_add_im (c w.val.embedding), him]
    simpa using h0.le
  · fin_cases j
    · exact hcomplex w
    · have : ‖c (ComplexEmbedding.conjugate w.val.embedding)‖ ≤ t := by
        rw [← hc, RCLike.norm_conj]; exact hcomplex w
      exact this

open scoped Classical in
lemma prod_bd (t : ℝ) :
    ∏ y : index K, bd t y = t ^ finrank ℚ K * (2⁻¹) ^ InfinitePlace.nrComplexPlaces K := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Fintype.prod_sum_type]
  simp only [bd, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin]
  rw [← h, pow_add, mul_assoc]
  congr 1
  rw [mul_comm _ 2, pow_mul, pow_mul, div_pow, Real.sq_sqrt (by norm_num), div_eq_mul_inv, mul_pow]

open scoped Classical in
 
noncomputable def TT : Matrix (K →+* ℂ) (K →+* ℂ) ℂ :=
  (matrixToStdBasis K).submatrix (indexEquiv K).symm (indexEquiv K).symm

open scoped Classical in
lemma norm_det_TT : ‖(TT (K := K)).det‖ = (2⁻¹) ^ InfinitePlace.nrComplexPlaces K := by
  rw [TT, det_submatrix_equiv_self, det_matrixToStdBasis, norm_pow]
  congr 1
  simp

lemma TT_sum (c : (K →+* ℂ) → ℂ) (hc : ∀ σ, conj (c σ) = c (ComplexEmbedding.conjugate σ))
    (x : K →+* ℂ) : ∑ σ, TT x σ * c σ = ((coord ((indexEquiv K).symm x) c : ℝ) : ℂ) := by
  classical
  have h := stdBasis_repr_eq_matrixToStdBasis_mul K c hc ((indexEquiv K).symm x)
  change _ = (((mixedEmbedding.stdBasis K).repr (commMap K c) ((indexEquiv K).symm x) : ℝ) : ℂ)
  rw [h, mulVec, dotProduct, ← (indexEquiv K).symm.sum_comp]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp [TT]

end Coordinates

section Length

variable {J : Type*} [Fintype J]

lemma wLen_eq (q : J → ℝ) (a : J → 𝓞 K) (ha : a ≠ 0) :
    wLen q (fun j ↦ (a j : K)) =
      (∏ σ : K →+* ℂ, √(∑ j, ‖σ (a j) * (q j : ℂ)‖ ^ 2)) *
        ((Ideal.span (Set.range a)).absNorm : ℝ)⁻¹ := by
  classical
  have hf := absNorm_mul_finprod_finitePlace_eq_one ha
  unfold wLen
  congr 1
  · rw [NumberField.prod_archAbsVal_eq,
      ← prod_fiberwise univ InfinitePlace.mk (fun σ : K →+* ℂ ↦ √(∑ j, ‖σ (a j) * (q j : ℂ)‖ ^ 2))]
    refine prod_congr rfl fun v _ ↦ ?_
    have h : ∀ σ ∈ univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = v),
        √(∑ j, ‖σ (a j) * (q j : ℂ)‖ ^ 2) = wArch q v.val (fun j ↦ (a j : K)) := fun σ hσ ↦ by
      rw [← (mem_filter.mp hσ).2, wArch]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      have h1 : (InfinitePlace.mk σ).val (a j : K) = ‖σ (a j)‖ := InfinitePlace.apply σ _
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    rw [prod_congr rfl h, prod_const, InfinitePlace.card_filter_mk_eq]
  · exact eq_inv_of_mul_eq_one_right hf

end Length

section Core

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {M : ℕ}

theorem exists_solution (e : J ≃ I ⊕ Fin M) (a : I → J → 𝓞 K) (B : J → I → K)
    (hB : ∀ i i', ∑ j, (a i j : K) * B j i' = if i = i' then 1 else 0) [Nonempty J]
    (q : J → ℝ) (hq : ∀ j, 0 < q j) {t : ℝ} (ht : 0 < t)
    (hlt : √|(discr K : ℝ)| ^ M * ((∏ j, q j)⁻¹) ^ finrank ℚ K *
      ∏ i, wLen q (fun j ↦ (a i j : K)) < (t ^ finrank ℚ K) ^ M) :
    ∃ p : J → 𝓞 K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      ∀ σ : K →+* ℂ, ∑ j, ‖σ (p j) / (q j : ℂ)‖ ^ 2 ≤ M * t ^ 2 := by
  classical
  obtain ⟨E, hEc, hEd, hE0, hEk⟩ := exists_efam e (fun i j ↦ (a i j : K)) B hB q hq
  have hZ : 0 < √|(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
  set Z := √|(discr K : ℝ)| with hZdef
  set D := finrank ℚ K with hD
  have hcard : Fintype.card (K →+* ℂ) = D := Embeddings.card K ℂ
  
  have ha0 : ∀ i, a i ≠ 0 := fun i h ↦ by
    have := hB i i
    simp [h] at this
  let 𝔞 : I → Ideal (𝓞 K) := fun i ↦ Ideal.span (Set.range (a i))
  have h𝔞 : ∀ i, 𝔞 i ≠ ⊥ := fun i h ↦ ha0 i <| by
    funext j
    have : a i j ∈ 𝔞 i := Ideal.subset_span ⟨j, rfl⟩
    rw [h] at this
    simpa using this
  let b := basisH K
  let bI : ∀ i, Basis (K →+* ℂ) ℤ (𝔞 i) := fun i ↦ Ideal.selfBasis b (𝔞 i) (h𝔞 i)
  have hmem : ∀ i j (x : 𝓞 K), a i j * x ∈ 𝔞 i := fun i j x ↦
    Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hN : ∀ i, 0 < ((𝔞 i).absNorm : ℝ) := fun i ↦ by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (h𝔞 i))
  
  let Φ : (K →+* ℂ) → Matrix J J ℂ := fun σ ↦
    of fun r j ↦ ((q j)⁻¹ : ℂ) * stack e (wMat (fun i j ↦ (a i j : K)) q σ) (E σ) r j
  let R : J → Matrix (K →+* ℂ) (K →+* ℂ) ℂ := fun r ↦
    Sum.elim (fun i ↦ (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K))⁻¹) (fun _ ↦ TT) (e r)
  let MR : Matrix ((K →+* ℂ) × J) ((K →+* ℂ) × J) ℂ := blockDiagonal R
  let MΦ : Matrix ((K →+* ℂ) × J) ((K →+* ℂ) × J) ℂ :=
    (blockDiagonal Φ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  let MB : Matrix ((K →+* ℂ) × J) ((K →+* ℂ) × J) ℂ :=
    blockDiagonal fun _ ↦ emb fun ρ ↦ ((b ρ : 𝓞 K) : K)
  
  let Lr : Matrix ((K →+* ℂ) × J) ((K →+* ℂ) × J) ℝ := of fun y z ↦
    Sum.elim (fun i ↦ (((bI i).repr ⟨a i z.2 * b z.1, hmem i z.2 _⟩ y.1 : ℤ) : ℝ))
      (fun m ↦ coord ((indexEquiv K).symm y.1)
        fun σ ↦ E σ m z.2 * (σ ((b z.1 : 𝓞 K) : K) / (q z.2 : ℂ))) (e y.2)
  have hq0 : ∀ j, (q j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hq j).ne'
  have hbI0 : ∀ i, (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K)).det ≠ 0 := fun i ↦ by
    rw [← norm_pos_iff, norm_det_ideal (𝔞 i) (h𝔞 i)]
    exact mul_pos hZ (hN i)
  have hLr : Lr.map (fun x ↦ (x : ℂ)) = MR * (MΦ * MB) := by
    have h1 : ∀ σ r k j, (MΦ * MB) (σ, r) (k, j) = Φ σ r j * σ ((b k : 𝓞 K) : K) := by
      intro σ r k j
      simp only [MΦ, MB, Matrix.mul_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        blockDiagonal_apply, Fintype.sum_prod_type, emb, of_apply, ite_mul, zero_mul, mul_ite,
        mul_zero]
      rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · simp
      · intro σ' _ hσ'
        simp [hσ'.symm]
      · simp
    have h2 : ∀ x r k j, (MR * (MΦ * MB)) (x, r) (k, j) =
        ∑ σ, R r x σ * (Φ σ r j * σ ((b k : 𝓞 K) : K)) := by
      intro x r k j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp only [MR, blockDiagonal_apply, ite_true]
        rw [h1]
      · intro r' _ hr'
        simp only [MR, blockDiagonal_apply]
        rw [ite_eq_right hr'.symm, zero_mul]
      · simp
    ext ⟨x, r⟩ ⟨k, j⟩
    rw [h2, map_apply]
    rcases hr : e r with i | m
    · 
      have hΦ : ∀ σ : K →+* ℂ, Φ σ r j * σ ((b k : 𝓞 K) : K) = σ ((a i j * b k : 𝓞 K) : K) := by
        intro σ
        simp only [Φ, of_apply, stack, hr, Sum.elim_inl, wMat]
        have hmul : σ ((a i j * b k : 𝓞 K) : K) =
            σ ((a i j : 𝓞 K) : K) * σ ((b k : 𝓞 K) : K) :=
          map_mul σ ((a i j : 𝓞 K) : K) ((b k : 𝓞 K) : K)
        rw [hmul, mul_comm (σ ((a i j : 𝓞 K) : K)), ← mul_assoc]
        have hj : ((q j)⁻¹ : ℂ) * ((q j : ℝ) : ℂ) = 1 := inv_mul_cancel₀ (hq0 j)
        exact congrArg (· * σ ((b k : 𝓞 K) : K)) ((congrArg (· * σ ((a i j : 𝓞 K) : K)) hj).trans
          (one_mul _))
      have hrep : ∀ σ : K →+* ℂ, σ ((a i j * b k : 𝓞 K) : K) =
          ∑ ρ, (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K)) σ ρ *
            (((bI i).repr ⟨a i j * b k, hmem i j _⟩ ρ : ℤ) : ℂ) := by
        intro σ
        have h := (bI i).sum_repr ⟨a i j * b k, hmem i j _⟩
        have h' := congrArg (fun x : 𝔞 i ↦ σ ((x : 𝓞 K) : K)) h
        simp only [Submodule.coe_sum, map_sum] at h'
        rw [← h']
        refine sum_congr rfl fun ρ _ ↦ ?_
        simp [emb, mul_comm]
      simp only [hΦ]
      have hR : R r = (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K))⁻¹ := by simp only [R, hr, Sum.elim_inl]
      have hinv := nonsing_inv_mul (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K)) (hbI0 i).isUnit
      have hv : (fun σ : K →+* ℂ ↦ σ ((a i j * b k : 𝓞 K) : K)) =
          (emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K)) *ᵥ
            fun ρ ↦ (((bI i).repr ⟨a i j * b k, hmem i j _⟩ ρ : ℤ) : ℂ) := by
        funext σ
        rw [hrep]
        rfl
      have hfin : ∑ σ, R r x σ * σ ((a i j * b k : 𝓞 K) : K) =
          ((emb fun ρ ↦ ((bI i ρ : 𝓞 K) : K))⁻¹ *ᵥ
            fun σ : K →+* ℂ ↦ σ ((a i j * b k : 𝓞 K) : K)) x := by
        rw [hR]; rfl
      rw [hfin, hv, mulVec_mulVec, hinv, one_mulVec]
      simp only [Lr, of_apply, hr, Sum.elim_inl]
      push_cast
      rfl
    · 
      have hΦ : ∀ σ : K →+* ℂ, Φ σ r j * σ ((b k : 𝓞 K) : K) =
          E σ m j * (σ ((b k : 𝓞 K) : K) / (q j : ℂ)) := by
        intro σ
        simp only [Φ, of_apply, stack, hr, Sum.elim_inr]
        ring
      simp only [hΦ]
      have hR : R r = TT := by simp only [R, hr, Sum.elim_inr]
      rw [hR, TT_sum (fun σ ↦ E σ m j * (σ ((b k : 𝓞 K) : K) / (q j : ℂ)))]
      · simp only [Lr, of_apply, hr, Sum.elim_inr]
      · intro σ
        rw [map_mul, hEc, map_div₀, Complex.conj_ofReal, ComplexEmbedding.conjugate_coe_eq]
  
  have hdet : ‖(MR * (MΦ * MB)).det‖ = |Lr.det| := by
    rw [← hLr]
    have : (Lr.map (fun x ↦ (x : ℂ))).det = ((Lr.det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom Lr).symm
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hdR : ‖MR.det‖ = (∏ i, (Z * ((𝔞 i).absNorm : ℝ))⁻¹) *
      ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K) ^ M := by
    rw [det_blockDiagonal, norm_prod, ← e.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine prod_congr rfl fun i _ ↦ ?_
      simp only [R, Equiv.apply_symm_apply, Sum.elim_inl]
      rw [det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, norm_det_ideal]
    · simp only [R, Equiv.apply_symm_apply, Sum.elim_inr, norm_det_TT, prod_const, card_univ,
        Fintype.card_fin]
  have hΦdet : ∀ σ, (Φ σ).det = (∏ j, ((q j)⁻¹ : ℂ)) *
      (stack e (wMat (fun i j ↦ (a i j : K)) q σ) (E σ)).det := fun σ ↦ det_mul_row _ _
  have hnq : ‖∏ j, ((q j)⁻¹ : ℂ)‖ = (∏ j, q j)⁻¹ := by
    rw [norm_prod, ← prod_inv_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hq j)]
  have hQ : 0 < (∏ j, q j)⁻¹ := inv_pos.mpr (prod_pos fun j _ ↦ hq j)
  have hdΦ : ‖MΦ.det‖ ≤ ((∏ j, q j)⁻¹) ^ D *
      ∏ i, ∏ σ : K →+* ℂ, √(∑ j, ‖σ ((a i j : 𝓞 K) : K) * (q j : ℂ)‖ ^ 2) := by
    rw [det_submatrix_equiv_self, det_blockDiagonal, norm_prod, prod_comm, ← hcard, ← card_univ,
      ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun σ _ ↦ norm_nonneg _) fun σ _ ↦ ?_
    rw [hΦdet, norm_mul, hnq]
    exact mul_le_mul_of_nonneg_left (hEd σ) hQ.le
  have hdB : ‖MB.det‖ = Z ^ Fintype.card J := by
    rw [det_blockDiagonal, prod_const, norm_pow, card_univ, norm_det_basisH]
  have hcJ : Fintype.card J = Fintype.card I + M := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  have hLr0 : Lr.det ≠ 0 := by
    rw [← abs_pos, ← hdet, norm_pos_iff, det_mul, det_mul]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · rw [← norm_pos_iff, hdR]
      have : ∀ i, 0 < (Z * ((𝔞 i).absNorm : ℝ))⁻¹ := fun i ↦ inv_pos.mpr (mul_pos hZ (hN i))
      exact mul_pos (prod_pos fun i _ ↦ this i) (by positivity)
    · rw [det_submatrix_equiv_self, det_blockDiagonal]
      refine prod_ne_zero_iff.mpr fun σ _ ↦ ?_
      rw [hΦdet]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (hq0 j)) (hE0 σ)
    · rw [← norm_pos_iff, hdB]
      exact pow_pos hZ _
  have hle : |Lr.det| ≤ ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K) ^ M *
      (Z ^ M * ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (fun j ↦ (a i j : K))) := by
    rw [← hdet, det_mul, det_mul, norm_mul, norm_mul, hdR, hdB, hcJ]
    have hw : ∏ i, wLen q (fun j ↦ (a i j : K)) =
        (∏ i, ∏ σ : K →+* ℂ, √(∑ j, ‖σ ((a i j : 𝓞 K) : K) * (q j : ℂ)‖ ^ 2)) *
          ∏ i, ((𝔞 i).absNorm : ℝ)⁻¹ := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ wLen_eq q (a i) (ha0 i)
    have hZi : ∏ i, (Z * ((𝔞 i).absNorm : ℝ))⁻¹ =
        (Z ^ Fintype.card I)⁻¹ * ∏ i, ((𝔞 i).absNorm : ℝ)⁻¹ := by
      rw [← card_univ, ← prod_const, ← prod_inv_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ mul_inv _ _
    have hNi : 0 ≤ ∏ i, ((𝔞 i).absNorm : ℝ)⁻¹ := prod_nonneg fun i _ ↦ (inv_pos.mpr (hN i)).le
    rw [hZi, hw]
    have hZI : Z ^ Fintype.card I ≠ 0 := (pow_pos hZ _).ne'
    calc (Z ^ Fintype.card I)⁻¹ * (∏ i, ((𝔞 i).absNorm : ℝ)⁻¹) *
          ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K) ^ M *
            (‖MΦ.det‖ * Z ^ (Fintype.card I + M))
        ≤ (Z ^ Fintype.card I)⁻¹ * (∏ i, ((𝔞 i).absNorm : ℝ)⁻¹) *
          ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K) ^ M *
            ((((∏ j, q j)⁻¹) ^ D *
              ∏ i, ∏ σ : K →+* ℂ, √(∑ j, ‖σ ((a i j : 𝓞 K) : K) * (q j : ℂ)‖ ^ 2)) *
              Z ^ (Fintype.card I + M)) := by
          gcongr
      _ = _ := by
          rw [pow_add]
          field_simp
  
  let c : (K →+* ℂ) × J → ℝ := fun y ↦
    Sum.elim (fun _ ↦ 1) (fun _ ↦ bd t ((indexEquiv K).symm y.1)) (e y.2)
  have hbd : ∀ y : index K, 0 < bd t y := by
    rintro (w | w)
    · exact ht
    · exact div_pos ht (by positivity)
  have hc : ∀ y, 0 < c y := by
    rintro ⟨x, r⟩
    rcases hr : e r with i | m
    · simp only [c, hr, Sum.elim_inl, zero_lt_one]
    · simp only [c, hr, Sum.elim_inr]
      exact hbd _
  have hcprod : ∏ y, c y =
      ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K) ^ M * (t ^ D) ^ M := by
    rw [Fintype.prod_prod_type, prod_comm, ← e.symm.prod_comp, Fintype.prod_sum_type]
    simp only [c, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, prod_const_one, one_mul]
    rw [(indexEquiv K).symm.prod_comp (fun y ↦ bd t y), prod_bd, prod_const, card_univ,
      Fintype.card_fin, mul_pow, mul_comm]
  have hdetlt : |Lr.det| < ∏ y, c y := by
    rw [hcprod]
    exact hle.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
  obtain ⟨x, hx0, hx⟩ := exists_int_vec_lt Lr hLr0 c hc hdetlt
  
  let p : J → 𝓞 K := fun j ↦ ∑ k, x (k, j) • b k
  have hpσ : ∀ (σ : K →+* ℂ) j, σ ((p j : 𝓞 K) : K) =
      ∑ k, (x (k, j) : ℂ) * σ ((b k : 𝓞 K) : K) := fun σ j ↦ by
    simp only [p, map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp
  have hsol : ∀ i, ∑ j, a i j * p j = 0 := by
    intro i
    have hmem' : ∑ j, a i j * p j ∈ 𝔞 i := Ideal.sum_mem _ fun j _ ↦ hmem i j _
    have hrepr : ∀ y, ((bI i).repr ⟨∑ j, a i j * p j, hmem'⟩ y : ℤ) =
        ∑ z : (K →+* ℂ) × J, x z * (bI i).repr ⟨a i z.2 * b z.1, hmem i z.2 _⟩ y := by
      intro y
      have : (⟨∑ j, a i j * p j, hmem'⟩ : 𝔞 i) =
          ∑ z : (K →+* ℂ) × J, x z • ⟨a i z.2 * b z.1, hmem i z.2 _⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum]
        rw [Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [p, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul_comm]
        rfl
      rw [this, map_sum, Finsupp.finsetSum_apply]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hzero : ∀ y, (bI i).repr ⟨∑ j, a i j * p j, hmem'⟩ y = 0 := by
      intro y
      have h := hx (y, e.symm (Sum.inl i))
      simp only [Lr, c, of_apply, Equiv.apply_symm_apply, Sum.elim_inl] at h
      have h' : ((∑ z : (K →+* ℂ) × J, x z * (bI i).repr ⟨a i z.2 * b z.1, hmem i z.2 _⟩ y : ℤ) : ℝ)
          = ∑ z : (K →+* ℂ) × J,
            (((bI i).repr ⟨a i z.2 * b z.1, hmem i z.2 _⟩ y : ℤ) : ℝ) * (x z : ℝ) := by
        push_cast
        exact sum_congr rfl fun z _ ↦ mul_comm _ _
      rw [← h', ← hrepr] at h
      have h2 : |((bI i).repr ⟨∑ j, a i j * p j, hmem'⟩ y)| < 1 := by exact_mod_cast h
      exact Int.abs_lt_one_iff.mp h2
    have : (⟨∑ j, a i j * p j, hmem'⟩ : 𝔞 i) = 0 := by
      rw [← (bI i).repr.map_eq_zero_iff]
      ext y
      exact hzero y
    exact congrArg Subtype.val this
  refine ⟨p, ?_, hsol, ?_⟩
  · intro hp0
    apply hx0
    funext ⟨k, j⟩
    have h : ∑ k, x (k, j) • b k = 0 := congrFun hp0 j
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h k
  · intro σ
    have hcomp : ∀ m, ‖∑ j, E σ m j * (σ ((p j : 𝓞 K) : K) / (q j : ℂ))‖ ≤ t := by
      intro m
      refine norm_le_of_coord (fun σ ↦ ∑ j, E σ m j * (σ ((p j : 𝓞 K) : K) / (q j : ℂ)))
        (fun σ ↦ ?_) ht (fun y ↦ ?_) σ
      · rw [map_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, hEc, map_div₀, Complex.conj_ofReal, ComplexEmbedding.conjugate_coe_eq]
      · have h := hx (indexEquiv K y, e.symm (Sum.inr m))
        simp only [Lr, c, of_apply, Equiv.apply_symm_apply, Sum.elim_inr,
          Equiv.symm_apply_apply] at h
        have hlin : (fun σ : K →+* ℂ ↦ ∑ j, E σ m j * (σ ((p j : 𝓞 K) : K) / (q j : ℂ))) =
            ∑ z : (K →+* ℂ) × J, (x z : ℝ) •
              fun σ : K →+* ℂ ↦ E σ m z.2 * (σ ((b z.1 : 𝓞 K) : K) / (q z.2 : ℂ)) := by
          funext σ
          rw [Finset.sum_apply, Fintype.sum_prod_type, sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [hpσ, sum_div, mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [Pi.smul_apply, Complex.real_smul]
          push_cast
          ring
        rw [hlin, map_sum]
        simp only [map_smul, smul_eq_mul]
        convert h using 2
        exact sum_congr rfl fun z _ ↦ mul_comm _ _
    have hker := hEk σ (fun j ↦ ((p j : 𝓞 K) : K)) fun i ↦ by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) (hsol i)
      simpa using this
    rw [hker]
    calc ∑ m, ‖∑ j, E σ m j * (σ ((p j : 𝓞 K) : K) / (q j : ℂ))‖ ^ 2
        ≤ ∑ _m : Fin M, t ^ 2 := by
          refine sum_le_sum fun m _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hcomp m) 2
      _ = M * t ^ 2 := by simp

end Core

end Matveev.SiegelBV
end

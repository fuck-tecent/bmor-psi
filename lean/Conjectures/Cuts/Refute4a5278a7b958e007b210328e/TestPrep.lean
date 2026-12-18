import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View
import Conjectures.TriangleLogSaving.SM12.Weight

/- We use the fixed-scale theorem Mesh12.weight from
   Conjectures.TriangleLogSaving.SM12.Weight on two coordinate lines. -/
noncomputable section
namespace Shift18.TestPrep
open Complex (I)
open Set Metric

structure Bnd (f : ℂ → ℂ) (A B C : ℝ) : Prop where
  nzA : 0 ≤ A
  nzB : 0 ≤ B
  nzC : 0 ≤ C
  bd : ∀ z : ℂ, ‖f z‖ ≤ A
  lip : ∀ z u : ℂ, ‖f (z+u) - f z‖ ≤ B*‖u‖
  cen : ∀ z u : ℂ, ‖f (z+u)+f (z-u)-2*f z‖ ≤ C*‖u‖^2

lemma mul_bnd {f g : ℂ → ℂ} {A B C P Q R : ℝ}
    (hf : Bnd f A B C) (hg : Bnd g P Q R) :
    Bnd (fun z => f z * g z) (A*P) (B*P + A*Q) (C*P + A*R + 2*B*Q) := by
  have hA := hf.nzA
  have hB := hf.nzB
  have hC := hf.nzC
  have hP := hg.nzA
  have hQ := hg.nzB
  have hR := hg.nzC
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro z
    rw [norm_mul]
    exact mul_le_mul (hf.bd z) (hg.bd z) (norm_nonneg _) hA
  · intro z u
    calc
      _ = ‖(f (z+u)-f z)*g (z+u) + f z*(g (z+u)-g z)‖ := by congr 1; ring
      _ ≤ (B*‖u‖)*P + A*(Q*‖u‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact mul_le_mul (hf.lip _ _) (hg.bd _) (norm_nonneg _) (by positivity)
        · exact mul_le_mul (hf.bd _) (hg.lip _ _) (norm_nonneg _) hA
      _ = _ := by ring
  · intro z u
    have hm (v : ℂ) :
        ‖(f (z+v)-f z)*(g (z+v)-g z)‖ ≤ B*Q*‖v‖^2 := by
      rw [norm_mul]
      exact (mul_le_mul (hf.lip z v) (hg.lip z v) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hn : ‖(f (z-u)-f z)*(g (z-u)-g z)‖ ≤ B*Q*‖u‖^2 := by
      simpa only [sub_eq_add_neg, norm_neg] using hm (-u)
    calc
      _ = ‖((f (z+u)+f (z-u)-2*f z)*g z + f z*(g (z+u)+g (z-u)-2*g z)) +
        ((f (z+u)-f z)*(g (z+u)-g z) + (f (z-u)-f z)*(g (z-u)-g z))‖ := by
          congr 1
          ring
      _ ≤ ((C*‖u‖^2)*P + A*(R*‖u‖^2)) + (B*Q*‖u‖^2 + B*Q*‖u‖^2) := by
          refine (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            ((norm_add_le _ _).trans (add_le_add (hm u) hn))) <;> rw [norm_mul]
          · exact mul_le_mul (hf.cen z u) (hg.bd z) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (hf.bd z) (hg.cen z u) (norm_nonneg _) hA
      _ = _ := by ring

lemma comp_bnd {f : ℂ → ℂ} {A B C : ℝ}
    (hf : Bnd f A B C) (z₀ : ℂ) (L : ℝ) (hL : 0 ≤ L) (g : ℂ → ℂ)
    (hadd : ∀ z u, g (z+u) = g z + g u)
    (hsub : ∀ z u, g (z-u) = g z - g u)
    (hbd : ∀ u, ‖g u‖ ≤ L * ‖u‖) :
    Bnd (fun z => f (z₀ + g z)) A (B*L) (C*L^2) := by
  refine ⟨hf.nzA, mul_nonneg hf.nzB hL, mul_nonneg hf.nzC (sq_nonneg _),
    fun _ => hf.bd _, ?_, ?_⟩
  · intro z u
    rw [hadd, ← add_assoc, mul_assoc]
    exact (hf.lip _ _).trans (mul_le_mul_of_nonneg_left (hbd u) hf.nzB)
  · intro z u
    rw [hadd, hsub, ← add_assoc, ← add_sub_assoc, mul_assoc, ← mul_pow]
    exact (hf.cen _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd u) 2) hf.nzC)

def base (z : ℂ) := Mesh12.w a 0 1 z

lemma base_bounded : ∃ A B C : ℝ, Bnd base A B C := by
  obtain ⟨hcont,hout,C,hC,hcen⟩ := Mesh12.weight a 0 1 a_pos (by norm_num)
  have hcomp : HasCompactSupport base := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:ℂ) (a+1)) ?_
    intro z hz
    have h₁ : |z.re| ≤ a := le_of_not_gt (fun h => hz
      (hout z (Or.inl (by simpa using h))))
    have h₂ : |z.im| ≤ 1 := le_of_not_gt (fun h => hz
      (hout z (Or.inr (by simpa using h))))
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h₁ h₂)
  obtain ⟨A,hA⟩ := hcomp.exists_bound_of_continuous hcont
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let R := C + 4*A
  have hR : 0 ≤ R := by unfold R; positivity
  have H (z u : ℂ) : ‖base (z+u) + base (z-u) - 2*base z‖ ≤ R*‖u‖^2 := by
    by_cases hu : ‖u‖ ≤ 1
    · exact (hcen z u hu).trans (mul_le_mul_of_nonneg_right
        (by unfold R; linarith) (sq_nonneg _))
    · have hh : ‖2*base z‖ ≤ 2*A := by
        rw [norm_mul, Complex.norm_two]
        exact mul_le_mul_of_nonneg_left (hA z) (by norm_num)
      have h2 := le_mul_of_one_le_right hR (one_le_pow₀ (le_of_not_ge hu : 1 ≤ ‖u‖) (n:=2))
      refine le_trans ?_ h2
      unfold R
      linarith [norm_sub_le (base (z+u)+base (z-u)) (2*base z),
        norm_add_le (base (z+u)) (base (z-u)), hA (z+u), hA (z-u)]
  let B := 2*A + 2*R
  have hb : 0 ≤ B := by unfold B; positivity
  have step (k : ℕ) (z u : ℂ) (hu : 1 ≤ 2^k * ‖u‖) (h₀ : ‖u‖ ≤ 2) :
      ‖base (z+u) - base z‖ ≤ B*‖u‖ - R*‖u‖^2 := by
    induction k generalizing u with
    | zero =>
      simp at hu
      have h : R*‖u‖^2 ≤ 2*R*‖u‖ := by
        nlinarith [mul_nonneg (mul_nonneg hR (norm_nonneg u)) (sub_nonneg.mpr h₀)]
      unfold B
      linarith [norm_sub_le (base (z+u)) (base z), hA (z+u), hA z,
        le_mul_of_one_le_right ha hu]
    | succ k ih =>
      by_cases h : 1 ≤ ‖u‖
      · have h₂ : R*‖u‖^2 ≤ 2*R*‖u‖ := by
          nlinarith [mul_nonneg (mul_nonneg hR (norm_nonneg u)) (sub_nonneg.mpr h₀)]
        unfold B
        linarith [norm_sub_le (base (z+u)) (base z), hA (z+u), hA z,
          le_mul_of_one_le_right ha h]
      have he : ‖u+u‖ = 2*‖u‖ := by rw [← two_mul, norm_mul, Complex.norm_two]
      have h₁ := ih (u+u) (by rw [he]; rw [pow_succ] at hu; linarith)
        (by rw [he]; linarith)
      rw [he] at h₁
      have h₂ := H (z+u) u
      rw [add_sub_cancel_right, add_assoc] at h₂
      have h₃ : ‖2*(base (z+u)-base z)‖ ≤
          ‖base (z+(u+u))-base z‖ +
            ‖base (z+(u+u))+base z-2*base (z+u)‖ := by
        convert norm_sub_le (base (z+(u+u))-base z)
          (base (z+(u+u))+base z-2*base (z+u)) using 2
        ring
      rw [norm_mul, Complex.norm_two] at h₃
      linarith [mul_nonneg hR (sq_nonneg ‖u‖)]
  refine ⟨A,B,R,ha,hb,hR,hA,?_,H⟩
  intro z u
  by_cases h : u = 0
  · simp [h]
  by_cases hu : 1 ≤ ‖u‖
  · exact (norm_sub_le _ _).trans ((add_le_add (hA _) (hA _)).trans
      (by unfold B; nlinarith [le_mul_of_one_le_right ha hu, mul_nonneg hR (norm_nonneg u)]))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/‖u‖) (by norm_num : (1:ℝ)<2)
  exact (step k z u ((div_lt_iff₀ (norm_pos_iff.mpr h)).mp hk).le
    (by linarith)).trans (sub_le_self _ (mul_nonneg hR (sq_nonneg _)))

def phase (z : ℂ) := e z.re

private lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e, mul_add, Complex.exp_add]

private lemma e_lip (x : ℝ) : ‖e x - 1‖ ≤ |x| := by
  simpa only [e, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

lemma phase_bounded : Bnd phase 1 1 1 := by
  refine ⟨le_of_lt zero_lt_one, le_of_lt zero_lt_one, le_of_lt zero_lt_one,
    fun _ => (e_norm _).le,?_,?_⟩
  · intro z u
    simp only [phase, Complex.add_re, e_add]
    rw [← mul_sub_one, norm_mul, e_norm]
    exact mul_le_mul_of_nonneg_left ((e_lip _).trans (Complex.abs_re_le_norm _)) zero_le_one
  · intro z u
    have h₀ : e u.re * e (-u.re) = 1 := by rw [← e_add]; simp [e]
    have h₁ : ‖e u.re - 1‖ ≤ ‖u‖ := (e_lip _).trans (Complex.abs_re_le_norm _)
    have h₂ : ‖e (-u.re) - 1‖ ≤ ‖u‖ := by
      simpa using (e_lip (-u.re)).trans (by simpa using Complex.abs_re_le_norm u)
    have he : phase (z+u) + phase (z-u) - 2 * phase z =
        -(e z.re * ((e u.re - 1) * (e (-u.re) - 1))) := by
      simp only [phase, Complex.add_re, sub_eq_add_neg, e_add]
      linear_combination (e z.re) * h₀
    rw [he, norm_neg, norm_mul, e_norm, norm_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)) zero_le_one

def horizontal (z : ℂ) := (g z.re : ℂ)
def vertical (z : ℂ) := phase z * base (I * z.im)

private lemma base_re (z : ℂ) : base (z.re:ℂ) = horizontal z * phase z := by
  have he : g z.re = Mesh12.g (z.re/a) := rfl
  simp [base, horizontal, he, phase, e, Mesh12.w,
    show Mesh12.h 0 = 1 by simp [Mesh12.h, Mesh12.g]]

lemma horizontal_bounded : ∃ A B C : ℝ, Bnd horizontal A B C := by
  obtain ⟨A,B,C,h⟩ := base_bounded
  have h' := comp_bnd h 0 1 zero_le_one (fun z => (z.re:ℂ)) (by simp) (by simp)
    (fun u => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm u)
  have he := comp_bnd phase_bounded 0 1 zero_le_one (fun z => -z) (by
    intro z u; abel) (by intro z u; abel) (by simp)
  have hp := mul_bnd h' he
  have hq : (fun z : ℂ => base (0+↑z.re) * phase (0 + -z)) = horizontal := by
    ext z : 1
    rw [zero_add, zero_add, base_re, mul_assoc]
    simp only [phase, Complex.neg_re, ← e_add, add_neg_cancel]
    simp [e]
  rw [hq] at hp
  exact ⟨_,_,_,hp⟩

lemma vertical_bounded : ∃ A B C : ℝ, Bnd vertical A B C := by
  obtain ⟨A,B,C,h⟩ := base_bounded
  have h' := comp_bnd h 0 1 zero_le_one (fun z => I * z.im)
    (by simp [mul_add]) (by simp [mul_sub])
    (fun u => by simpa [norm_mul,Real.norm_eq_abs] using Complex.abs_im_le_norm u)
  simp only [zero_add] at h'
  exact ⟨_,_,_,mul_bnd phase_bounded h'⟩

lemma factor (L h : ℝ) (z : ℂ) : w L h z =
    horizontal ((h:ℂ)+z) * vertical ((L:ℂ) * z) := by
  have hv : Mesh12.g 0 = 1 := by simp [Mesh12.g]
  have he : g (z.re + h) = Mesh12.g ((z.re + h)/a) := rfl
  simp [w, horizontal, vertical, phase, base, Mesh12.w, e, he,
    Complex.mul_im, Complex.mul_re, hv, add_comm h z.re, sub_eq_add_neg]
  ring

lemma difference_bnd {A B C : ℝ} {f : ℂ → ℂ} (hf : Bnd f A B C) (h : ℝ) :
    Bnd (fun z => f ((h:ℂ)+z) - f z) (B*|h|) (2*B) (2*C) := by
  refine ⟨mul_nonneg hf.nzB (abs_nonneg _), mul_nonneg (by norm_num) hf.nzB,
    mul_nonneg (by norm_num) hf.nzC, ?_, ?_, ?_⟩
  · intro z
    simpa [add_comm, Real.norm_eq_abs] using hf.lip z (h:ℂ)
  · intro z u
    rw [← add_assoc, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hf.lip _ _) (hf.lip _ _)).trans_eq (by ring))
  · intro z u
    calc
      _ = ‖(f ((h:ℂ)+z+u)+f ((h:ℂ)+z-u)-2*f ((h:ℂ)+z)) -
        (f (z+u)+f (z-u)-2*f z)‖ := by rw [← add_assoc, ← add_sub_assoc]; congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans
        ((add_le_add (hf.cen _ _) (hf.cen _ _)).trans_eq (by ring))

end Shift18.TestPrep

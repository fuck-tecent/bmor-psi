import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.CutBound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualWedge

/- A second test function detects a strict error in Cauchy's inequality.
   Based on the finite transforms of @zhengjieji (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset CMGold Seven
open scoped Classical BigOperators ComplexConjugate
namespace Twenty.WedgeGrid
noncomputable section
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma projected_inner (π : O →+ Γ) (z : O) (m T : ℕ) (U : Γ → ℝ)
    (θ : ℝ) (f : Γ → ℂ)
    (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      θ < cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ)) :
    (∑ x, U x * (f x).re)^2 ≤ (𝔼 ξ, globalProjection π z m T U θ ξ) * ∑ x, ‖f x‖^2 := by
  let c (ξ : AddChar Γ ℂ) := if θ < cost6 (edgeSymbol π z (positions realPeriod)
      (unitPool m T) ξ) then ‖realTransform U ξ‖ else 0
  have he := paired_parseval (fun x => (U x:ℂ)) f
  have h : |∑ x, U x * (f x).re| ≤ 𝔼 ξ, c ξ * ‖fiberFourier f ξ‖ := by
    have hre := congrArg Complex.re he
    rw [Complex.re_sum] at hre
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re (U _ : ℂ),
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans ((RCLike.norm_expect_le (K:=ℂ)).trans ?_)
    refine expect_le_expect fun ξ _ => ?_
    by_cases he' : fiberFourier f ξ = 0
    · simp [he']
    simp only [c,ite_eq_left (hf ξ he'),norm_mul,Complex.norm_conj]
    exact le_rfl
  have h' : ∀ ξ, c ξ^2 = globalProjection π z m T U θ ξ := by
    intro ξ
    unfold c globalProjection
    split <;> simp
  have hh := expect_mul_sq_le_sq_mul_sq univ c fun ξ => ‖fiberFourier f ξ‖
  simp_rw [h', fiber_fourier_parseval] at hh
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2).trans hh

lemma removed_inner (U : Γ → ℝ) (f : Γ → ℂ) (T : Finset Γ) (a : Γ)
    {B M ν : ℝ} (hb : (T.card:ℝ) ≤ B) (hM : 0 ≤ M) (hn : 0 ≤ ν)
    (h₁ : B * (∑ x, U x^4) * M^2 ≤ ν^4) (h₂ : ∑ x, ‖f x‖^2 ≤ M) :
    |∑ x ∈ T, U (x+a) * (f (x+a)).re| ≤ ν := by
  have shift (g : Γ → ℝ) (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ T, g (x+a) ≤ ∑ x, g x :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg (x+a))).trans_eq
      (Equiv.sum_comp (Equiv.addRight a) g)
  have hf : (∑ x ∈ T, (f (x+a)).re^2) ≤ M := by
    refine le_trans (sum_le_sum fun x _ => ?_) ((shift (fun x => ‖f x‖^2)
      (fun _ => by positivity)).trans h₂)
    exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))
  have hu : (∑ x ∈ T, U (x+a)^2)^2 ≤ B * ∑ x, U x^4 := by
    have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun x => U (x+a)^2)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul, show 2*2=4 by rfl] at h
    exact h.trans (mul_le_mul hb (shift (fun x => U x^4) (fun _ => by positivity))
      (sum_nonneg fun _ _ => by positivity) ((Nat.cast_nonneg _).trans hb))
  have h := (sum_mul_sq_le_sq_mul_sq T (fun x => U (x+a)) (fun x => (f (x+a)).re)).trans
    (mul_le_mul_of_nonneg_left hf (sum_nonneg fun _ _ => by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hn
  rw [sq_abs]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg _)
  rw [← pow_mul ν,show 2*2=4 by rfl]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) h 2)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans h₁

variable {m k N D : ℕ} [NeZero k] {γ C : ℝ} (G : WedgeGrid m k N γ C)

def Witness (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (f : Fin D → Γ → ℂ)
    (P w U : Γ → ℝ) (u : Γ → G.V → Fin D → ℝ) (S : Finset Γ)
    (B M K ν : ℝ) : Prop :=
  (∀ y, P y ≠ 0 → U y = 1) ∧
  (∀ y, U y ≠ 0 → w y = 1) ∧
  (∀ x ∉ S, ∀ v, U (x + G.axis π z g v) = 0) ∧
  (∑ y, U y ^ 2) ≤ K * M ∧
  ∀ i, ∃ W : Γ → ℝ, (∀ x v, W (x + G.axis π z g v) = U (x + G.axis π z g v) * u x v i) ∧
    (∑ x, W x * (f i x).re)^2 ≤ ν^2 ∧
    ((D:ℝ)^2*B) * (∑ x, W x ^ 4) * M^2 ≤ ν^4

lemma point_dual {t P w a U : ℝ} (u : Fin D → ℝ) (f : Fin D → ℂ)
    (hw : 0 ≤ w) (hu : U ≠ 0 → w = 1) :
    2*a*(t*(U*P) - (∑ i, U*u i*(f i).re)) - a^2*U^2 ≤ pointError t P w u f := by
  by_cases he : U = 0
  · simp [he]
    exact mul_nonneg hw (sq_nonneg _)
  simp only [pointError,hu he,one_mul,Complex.re_sum,Complex.mul_re (u _ : ℂ),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h : ∑ i, U*u i*(f i).re = U * ∑ i, u i * (f i).re := by
    simp only [mul_assoc,mul_sum]
  rw [h]
  linarith only [sq_nonneg (t*P - (∑ i, u i*(f i).re) - a*U)]

variable {π : O →+ Γ} {z : O} {g : ℤ × ℤ} {f : Fin D → Γ → ℂ}
    {P w U : Γ → ℝ} {u : Γ → G.V → Fin D → ℝ} {S : Finset Γ}
    {B M K ν p : ℝ}

set_option maxHeartbeats 700000 in
lemma test_bound (h : G.Witness π z g f P w U u S B M K ν)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, P x = 0 ∨ P x = 1)
    (hM : 0 ≤ M) (hn : 0 ≤ ν) (hf : ∀ i, ∑ x, ‖f i x‖^2 ≤ M)
    (T : Finset Γ) (hT : (T.card:ℝ) ≤ (D:ℝ)^2*B)
    {τ a : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a) (v : G.V) :
    2*a*(τ*((∑ x, P x^2) - T.card) - D*(2*ν)) - a^2*(K*M) ≤
      ∑ x ∈ S \ T, G.scanError π z g f P w u τ x v := by
  obtain ⟨hprime,hu,hs,hl,hdual⟩ := h
  let y := G.axis π z g v
  let J := S \ T
  have eq (x : Γ) : U x * P x = P x^2 := by
    rcases hp x with h₀|h₁
    · simp [h₀]
    rw [hprime x (by simp [h₁]),h₁]
    simp
  have shift (F : Γ → ℝ) : (∑ x, F (x+y)) = ∑ x, F x := Equiv.sum_comp (Equiv.addRight _) _
  have restrict (F : Γ → ℝ) (hz : ∀ x ∉ S, F (x+y) = 0) :
      ∑ x ∈ J, F (x+y) = (∑ x, F x) - ∑ x ∈ T, F (x+y) := by
    rw [← shift F,← sum_sdiff_eq_sub (subset_univ T)]
    refine (sum_subset (show J ⊆ univ \ T from sdiff_subset_sdiff (subset_univ S) (Subset.refl _))
      (fun x hx hx' => hz _ fun h' => hx' (mem_sdiff.mpr ⟨h',(mem_sdiff.mp hx).2⟩)))
  have hP : (∑ x, P x^2) - T.card ≤ ∑ x ∈ J, U (x+y) * P (x+y) := by
    rw [restrict (fun x => U x * P x) (fun x hx => by dsimp only [y]; rw [hs _ hx,zero_mul])]
    simp_rw [eq]
    refine sub_le_sub_left ?_ _
    exact (sum_le_sum (s:=T) (g:=fun _ => (1:ℝ))
      fun x _ => by rcases hp (x+y) with hx|hx <;> simp [hx]).trans_eq (by simp)
  have hsum : (∑ x ∈ J, ∑ i, U (x+y) * u x v i * (f i (x+y)).re) ≤ D*(2*ν) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (g:=fun _ => 2*ν) fun i _ => ?_) (by simp)
    obtain ⟨W,hW,h1,h2⟩ := hdual i
    let F (x : Γ) := W x * (f i x).re
    have hF (x : Γ) (hx : x ∉ S) : F (x+y) = 0 := by
      unfold F y
      rw [hW,hs _ hx,zero_mul,zero_mul]
    have ha' := restrict F hF
    have h' := removed_inner W (f i) T y hT hM hn h2 (hf i)
    have h'' := le_of_sq_le_sq h1 hn
    apply le_trans (le_of_eq (b := ∑ x ∈ J, F (x+y)) ?_)
    · rw [ha']
      unfold F
      linarith only [h'',(abs_le.mp h').1]
    exact sum_congr rfl fun x _ => by unfold F y; rw [hW]
  have hU : (∑ x ∈ J, U (x+y)^2) ≤ K*M := by
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun _ _ _ => by positivity)).trans ((shift (fun x => U x^2)).le.trans hl)
  have he := sum_le_sum (s:=J) fun x _ =>
    point_dual (t:=τ) (P:=P (x+y)) (a:=a) (U:=U (x+y)) (u x v)
      (fun i => f i (x+y)) (hw _) (hu _)
  simp only [sum_sub_distrib,← mul_sum] at he
  refine le_trans ?_ he
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hP ht)
    hsum) (by positivity)) (mul_le_mul_of_nonneg_left hU (sq_nonneg a))

lemma test_scalars (r : Margin) {X Y : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hx : 0 ≤ X) (hy : Y ≤ M/100) (hν : D*(2*ν) ≤ p*M/50)
    (hk : K*r.u ≤ 1/10000) :
    (4+66*r.u)*p * (200*r.u*p*(X-M/8)) ≤
      2*(400*r.u*p)*((4+66*r.u)*p*(X-Y)-D*(2*ν)) - (400*r.u*p)^2*(K*M) := by
  have hu := r.pos
  have h₀ : 0 ≤ r.u*p^2*M := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hk h₀
  have h₂ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (4+66*r.u)*r.u*p^2)
  have h₃ := mul_le_mul_of_nonneg_left hν (by positivity : 0 ≤ r.u*p)
  have h₄ : 0 ≤ (4+66*r.u)*r.u*p^2*X := by positivity
  have h₅ : 0 ≤ r.u^2*p^2*M := by positivity
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

theorem escape_of_witness (r : Margin) (h : G.Witness π z g f P w U u S B M K ν)
    (hw : ∀ x, 0 ≤ w x) (hP : ∀ x, P x = 0 ∨ P x = 1)
    (hM : 0 ≤ M) (hn : 0 ≤ ν) (hf : ∀ i, ∑ x, ‖f i x‖^2 ≤ M)
    (hp : 0 < p) (hB : (D:ℝ)^2*B ≤ M/100) (hν : D*(2*ν) ≤ p*M/50)
    (hk : K*r.u ≤ 1/10000) :
    G.Escape π z g f P w u S ((4+66*r.u)*p) B
      (((4+66*r.u)*p) * (200*r.u*p*((∑ x, P x^2)-M/8))) := by
  have hu := r.pos
  intro T hT
  rw [Fintype.card_fin] at hT
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) fun v _ =>
    (test_scalars r hp hM (sum_nonneg fun x _ => sq_nonneg (P x)) (hT.trans hB) hν hk).trans
      (G.test_bound h hw hP hM hn hf T hT (by positivity) (by positivity) v))
  simp

end
end Twenty.WedgeGrid

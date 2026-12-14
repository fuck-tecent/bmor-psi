import Conjectures.Goldbach.Ogp02GowersShort.Faces

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def mark (A a : ℕ) : Prop := a.Prime ∧ A ≤ a ∧ a < 2*A

def meanA (A : ℕ) (F : ℕ → ℝ) := 𝔼 a ∈ range (2*A), (if mark A a then F a else 0)

theorem meanA_mono {A : ℕ} {F G : ℕ → ℝ} (h : ∀ a, mark A a → F a ≤ G a) :
    meanA A F ≤ meanA A G := by
  refine expect_le_expect fun a _ => ?_
  split
  · exact h _ (by assumption)
  · exact le_rfl

theorem meanA_nonneg {A : ℕ} {F : ℕ → ℝ} (h : ∀ a, 0 ≤ F a) :
    0 ≤ meanA A F := by
  apply expect_nonneg
  intro i _
  split
  · exact h _
  · exact le_rfl

theorem meanA_le {A : ℕ} {F : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, mark A a → F a ≤ c) : meanA A F ≤ c := by
  by_cases hA : A = 0
  · simpa [meanA,hA] using hc
  refine expect_le (nonempty_range_iff.mpr (by omega)) (fun i _ => ?_)
  split
  · exact h _ (by assumption)
  · exact hc

theorem meanA_sq (A : ℕ) (F : ℕ → ℝ) :
    (meanA A F)^2 ≤ meanA A (fun a => (F a)^2) := by
  refine (sq_av _ _).trans (expect_le_expect fun a _ => ?_)
  split <;> simp

theorem meanA_comm {I : Type} (A : ℕ) (S : Finset I) (f : ℕ → I → ℝ) :
    meanA A (fun a => 𝔼 i ∈ S, f a i) = 𝔼 i ∈ S, meanA A (fun a => f a i) := by
  unfold meanA
  rw [expect_comm S]
  refine expect_congr rfl (fun a _ => ?_)
  by_cases h : mark A a <;> simp [h]

theorem meanA_mul (A : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    meanA A (fun a => c * f a) = c * meanA A f := by
  rw [meanA,meanA,mul_expect]
  refine expect_congr rfl (fun a _ => ?_)
  split <;> simp

theorem meanA_add (A : ℕ) (f g : ℕ → ℝ) :
    meanA A (fun a => f a + g a) = meanA A f + meanA A g := by
  rw [meanA,meanA,meanA,← expect_add_distrib]
  refine expect_congr rfl (fun a _ => ?_)
  split <;> simp

def nextB (B : ℕ) (β : ℕ → ℂ) (r b : ℕ) : ℂ :=
  if B ≤ b+r ∧ b+r < 2*B then β b * star (β (b+r-B)) else 0

theorem nextB_one {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (B r b : ℕ) :
    ‖nextB B β r b‖ ≤ 1 := by
  unfold nextB
  split
  · exact bound_mul (hb _) (by rw [norm_star]; exact hb _)
  · simp

theorem recast {B b : ℕ} (hb : b < B) (f : ℕ → ℂ) :
    (𝔼 b' ∈ range B, f b') =
    2 * 𝔼 r ∈ range (2*B), (if B ≤ b+r ∧ b+r < 2*B then f (b+r-B) else 0) := by
  have he : (∑ b' ∈ range B, f b') =
      ∑ r ∈ (range (2*B)).filter (fun r => B ≤ b+r ∧ b+r < 2*B), f (b+r-B) := by
    refine sum_bij' (fun i _ => i+B-b) (fun j _ => b+j-B) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; simp only [mem_range] at *; omega
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; congr 1; omega
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_range,← sum_filter,he,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {N : ℕ} [NeZero N]

def stepB (N B r : ℕ) : ZMod N := (r:ZMod N) - B

def innerBi (B s a : ℕ) (f : ZMod N → ℂ) (β : ℕ → ℂ) :=
  𝔼 b ∈ range B, β b * dual s f (a*b)

def bi (A B s : ℕ) (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ) :=
  meanA A fun a => ‖innerBi B s a (V a) β‖

theorem inner_step (B s a : ℕ) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (β : ℕ → ℂ) :
    ‖innerBi B (s+1) a f β‖^2 ≤
      2 * 𝔼 r ∈ range (2*B), ‖innerBi B s a (delta (a • stepB N B r) f) (nextB B β r)‖ := by
  let T := range B
  let X := (univ : Finset (Fin s → ZMod N))
  let c := fun h : Fin s → ZMod N => star (𝔼 y, full s f y h)
  let F := fun b : ℕ => fun h : Fin s → ZMod N => β b * face s f (a*b) h
  have he (b : ℕ) : β b * dual (s+1) f (a*b) = 𝔼 h ∈ X, c h * F b h := by
    rw [dual_step,mul_expect]
    exact expect_congr rfl fun h _ => by unfold F c; ring
  have h₁ : ‖innerBi B (s+1) a f β‖^2 ≤ 𝔼 h ∈ X, ‖𝔼 b ∈ T, F b h‖^2 := by
    unfold innerBi
    simp_rw [he]
    rw [expect_comm]
    simp_rw [← mul_expect]
    refine cs_weight X _ c (fun h _ => ?_)
    rw [show c h = _ from rfl]
    unfold c
    rw [norm_star]
    exact av_one fun _ _ => full_one hf _ _ _
  let H := fun b b' : ℕ => β b * star (β b') *
    dual s (delta ((a:ZMod N)*(b'-b : ZMod N)) f) (a*b)
  have h₂ (b b' : ℕ) : (𝔼 h ∈ X, F b h * star (F b' h)) = H b b' := by
    unfold H dual
    rw [mul_expect]
    refine expect_congr rfl (fun h _ => ?_)
    unfold F
    rw [face_delta,show (a:ZMod N)*b + a*(b'-b : ZMod N) = a*b' by ring,star_mul]
    ring
  have h₃ : ((𝔼 h ∈ X, ‖𝔼 b ∈ T, F b h‖^2 : ℝ):ℂ) = 𝔼 b ∈ T, 𝔼 b' ∈ T, H b b' := by
    rw [Complex.ofReal_expect]
    simp_rw [expand_sq]
    rw [expect_comm]
    refine expect_congr rfl (fun b _ => ?_)
    rw [expect_comm]
    simp_rw [h₂]
  let I := fun r b : ℕ => nextB B β r b * dual s (delta (a • stepB N B r) f) (a*b)
  have h₄ (b) (hb : b ∈ T) : (𝔼 b' ∈ T, H b b') = 2 * 𝔼 r ∈ range (2*B), I r b := by
    rw [recast (mem_range.mp hb)]
    congr 1
    refine expect_congr rfl (fun r _ => ?_)
    unfold I nextB
    split
    · rename_i h
      unfold H stepB
      rw [Nat.cast_sub h.1,Nat.cast_add,nsmul_eq_mul]
      rw [show (b:ZMod N)+r-B-b = r-B by ring]
    · rw [zero_mul]
  refine h₁.trans ?_
  rw [← Complex.norm_of_nonneg (expect_nonneg (fun _ _ => sq_nonneg _)),h₃,
    expect_congr rfl h₄,← mul_expect,expect_comm,norm_mul]
  have ht : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [ht]
  exact mul_le_mul_of_nonneg_left (tri _ _) (by norm_num)

theorem bi_step (A B s : ℕ) {V : ℕ → ZMod N → ℂ} (hf : ∀ a x, ‖V a x‖ ≤ 1) (β : ℕ → ℂ) :
    (bi A B (s+1) V β)^2 ≤ 2 * 𝔼 r ∈ range (2*B),
      bi A B s (fun a => delta (a • stepB N B r) (V a)) (nextB B β r) := by
  refine (meanA_sq A _).trans ?_
  unfold bi
  rw [← meanA_comm,← meanA_mul]
  exact meanA_mono (fun a _ => inner_step B s a (hf a) β)

end OGPWindow.High

import Mathlib

open Finset

namespace BilateralAnchor

/-- Weighted Cauchy-Schwarz with the second copy of the inner sum expanded. -/
theorem block_weighted_cs {U V : Type*} (s : Finset U) (t : Finset V)
    (F M : U → ℝ) (g : U → V → ℝ) (h : ∀ u ∈ s, |F u| ≤ M u) :
    |∑ u ∈ s, F u * (∑ v ∈ t, g u v)|^2 ≤ (∑ u ∈ s, M u) *
      (∑ u ∈ s, ∑ v ∈ t, ∑ w ∈ t, M u * g u v * g u w) := by
  have hm (u : U) (hu : u ∈ s) : 0 ≤ M u := (abs_nonneg _).trans (h u hu)
  have heq (u : U) : (∑ v ∈ t, ∑ w ∈ t, M u * g u v * g u w) =
      M u * (∑ v ∈ t, g u v)^2 := by
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum, sq, mul_assoc]
  simp_rw [heq, sq_abs]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hm
    (fun u hu => mul_nonneg (hm u hu) (sq_nonneg _)) ?_
  intro u hu
  have hu2 := pow_le_pow_left₀ (abs_nonneg _) (h u hu) 2
  rw [sq_abs] at hu2
  rw [mul_pow, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)

/-- Three Cauchy-Schwarz steps retain the last correlation with exponent one. -/
theorem block_cs_three (S₀ S₁ S₂ S₃ A₁ A₂ A₃ : ℝ)
    (h₁ : |S₀|^2 ≤ A₁ * S₁) (h₂ : |S₁|^2 ≤ A₂ * S₂) (h₃ : |S₂|^2 ≤ A₃ * S₃) :
    |S₀|^8 ≤ A₁^4 * A₂^2 * A₃ * S₃ := by
  rw [sq_abs] at h₂ h₃
  calc
    |S₀|^8 = (|S₀|^2)^4 := by ring
    _ ≤ (A₁ * S₁)^4 := pow_le_pow_left₀ (sq_nonneg _) h₁ 4
    _ = A₁^4 * (S₁^2)^2 := by ring
    _ ≤ A₁^4 * (A₂ * S₂)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) h₂ 2) (by positivity)
    _ = (A₁^4 * A₂^2) * S₂^2 := by ring
    _ ≤ (A₁^4 * A₂^2) * (A₃ * S₃) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {U V W : Type*}

noncomputable def weightedBoxSum (X : Finset U) (Y : Finset V) (Z : Finset W)
    (f : V → W → ℝ) (g : W → U → ℝ) (h : U → V → ℝ) (k : U → V → W → ℝ) :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, f y z * g z x * h x y * k x y z

noncomputable def boxL (f : U → V → ℝ) (x : U × U) (y : V) :=
  f x.1 y * f x.2 y

noncomputable def boxR (f : U → V → ℝ) (x : U) (y : V × V) :=
  f x y.1 * f x y.2

noncomputable def boxK (k : U → V → W → ℝ) (y : V) (z : W) (x : U × U) :=
  k x.1 y z * k x.2 y z

noncomputable def boxMass (X : Finset U) (Y : Finset V) (f : U → V → ℝ) :=
  ∑ x ∈ X, ∑ y ∈ Y, f x y

theorem box_step (X : Finset U) (Y : Finset V) (Z : Finset W)
    (f M : V → W → ℝ) (g : W → U → ℝ) (h : U → V → ℝ) (k : U → V → W → ℝ)
    (hf : ∀ y ∈ Y, ∀ z ∈ Z, |f y z| ≤ M y z) :
    |weightedBoxSum X Y Z f g h k|^2 ≤ boxMass Y Z M *
      weightedBoxSum Y Z (X ×ˢ X) (boxR g) (boxL h) M (boxK k) := by
  let G := fun (p : V × W) (x : U) => g p.2 x * h x p.1 * k x p.1 p.2
  have hs := block_weighted_cs (Y ×ˢ Z) X (fun p => f p.1 p.2)
    (fun p => M p.1 p.2) G (fun p hp => hf _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)
  simp only [sum_product] at hs
  have he : weightedBoxSum X Y Z f g h k =
      ∑ y ∈ Y, ∑ z ∈ Z, f y z * ∑ x ∈ X, G (y,z) x := by
    unfold weightedBoxSum
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [G, mul_assoc]
  rw [he]
  refine hs.trans_eq ?_
  unfold boxMass weightedBoxSum
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  simp only [G,boxK,boxL,boxR]
  ring

private theorem boxL_le {X : Finset U} {Y : Finset V} {f M : U → V → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, |f x y| ≤ M x y) :
    ∀ x ∈ X ×ˢ X, ∀ y ∈ Y, |boxL f x y| ≤ boxL M x y := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  simp only [boxL,abs_mul]
  exact mul_le_mul (h _ h₁ _ hy) (h _ h₂ _ hy) (abs_nonneg _)
    ((abs_nonneg _).trans (h _ h₁ _ hy))

private theorem boxR_le {X : Finset U} {Y : Finset V} {f M : U → V → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, |f x y| ≤ M x y) :
    ∀ x ∈ X, ∀ y ∈ Y ×ˢ Y, |boxR f x y| ≤ boxR M x y := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hy
  simp only [boxR,abs_mul]
  exact mul_le_mul (h _ hx _ h₁) (h _ hx _ h₂) (abs_nonneg _)
    ((abs_nonneg _).trans (h _ hx _ h₁))

/-- The last average contains twelve majorant factors and eight copies
of the signed step test. All six coordinates range independently. -/
theorem box_cube (X : Finset U) (Y : Finset V) (Z : Finset W)
    (f M : V → W → ℝ) (g N : W → U → ℝ) (h P : U → V → ℝ) (k : U → V → W → ℝ)
    (hf : ∀ y ∈ Y, ∀ z ∈ Z, |f y z| ≤ M y z)
    (hg : ∀ z ∈ Z, ∀ x ∈ X, |g z x| ≤ N z x)
    (hh : ∀ x ∈ X, ∀ y ∈ Y, |h x y| ≤ P x y) :
    |weightedBoxSum X Y Z f g h k|^8 ≤
      boxMass Y Z M ^ 4 * boxMass Z (X ×ˢ X) (boxR N) ^ 2 *
        boxMass (X ×ˢ X) (Y ×ˢ Y) (boxR (boxL P)) *
        weightedBoxSum (X ×ˢ X) (Y ×ˢ Y) (Z ×ˢ Z) (boxR (boxL M)) (boxL (boxR N))
          (boxR (boxL P)) (boxK (boxK (boxK k))) :=
  block_cs_three _ _ _ _ _ _ _ (box_step X Y Z f M g h k hf)
    (box_step _ _ _ _ _ _ _ _ (boxR_le hg))
    (box_step _ _ _ _ _ _ _ _ (boxR_le (boxL_le hh)))

end BilateralAnchor

open Finset

namespace BilateralAnchor

def boxParamJ (C H : ℕ) : Finset ℤ :=
  Icc (-((C + 5 : ℕ) : ℤ) * H) (((C + 5 : ℕ) : ℤ) * H)

theorem box_param_forms (u a b c : ℤ) :
    (u + 6*a - 6*b) - 6*(a+b+c) = u - 12*b - 6*c ∧
    (u + 6*a - 6*b) + 6*(a+b+c) = u + 12*a + 6*c := by
  constructor <;> ring

private theorem box_param_one (C H : ℕ) (s t : Finset ℤ)
    (hs : s ⊆ Icc (-(C : ℤ)*H) ((C : ℤ)*H)) (ht : t ⊆ Icc (H : ℤ) (2*(H : ℤ)))
    (F : ℤ → ℤ → ℝ) (hF : ∀ x v, F x v ≠ 0 → x ∈ s ∧ v ∈ t)
    (a : ℤ) (ha : a ∈ Icc (1 : ℤ) H) :
    (∑ u ∈ Icc (0 : ℤ) 5, ∑ b ∈ boxParamJ C H, ∑ c ∈ boxParamJ C H,
      F (u+6*a-6*b) (a+b+c)) = ∑ x ∈ s, ∑ v ∈ t, F x v := by
  let S := Icc (0 : ℤ) 5 ×ˢ (boxParamJ C H ×ˢ boxParamJ C H)
  let g (p : ℤ × ℤ × ℤ) := (p.1 + 6*a - 6*p.2.1, a + p.2.1 + p.2.2)
  have hinj : Set.InjOn g S := by
    rintro ⟨u,b,c⟩ h ⟨u',b',c'⟩ h' he
    simp only [S, mem_coe, mem_product, mem_Icc] at h h'
    simp only [g, Prod.mk.injEq] at he ⊢
    omega
  have hsub : s ×ˢ t ⊆ S.image g := by
    rintro ⟨x,v⟩ hp
    obtain ⟨hx,hv⟩ := mem_product.mp hp
    have hx' := mem_Icc.mp (hs hx)
    have hv' := mem_Icc.mp (ht hv)
    have ha' := mem_Icc.mp ha
    simp only [neg_mul] at hx'
    let b := a - x/6
    refine mem_image.mpr ⟨(x % 6, b, v-a-b), ?_, ?_⟩
    · simp only [S, boxParamJ, b, mem_product, mem_Icc, Nat.cast_add,
        Nat.cast_ofNat, neg_mul, add_mul]
      omega
    · simp only [g, b, Prod.mk.injEq]
      omega
  calc
    _ = ∑ z ∈ S.image g, F z.1 z.2 := by
      rw [sum_image hinj]
      simp only [S, g, sum_product]
    _ = ∑ z ∈ s ×ˢ t, F z.1 z.2 := by
      symm
      refine sum_subset hsub fun z _ hz => ?_
      exact by_contra fun hne => hz (mem_product.mpr (hF z.1 z.2 hne))
    _ = _ := by rw [sum_product]

/-- Each point in the support has exactly one representation per choice of a,
including points with a negative first coordinate. -/
theorem box_param (C H : ℕ) (s t : Finset ℤ)
    (hs : s ⊆ Icc (-(C : ℤ)*H) ((C : ℤ)*H)) (ht : t ⊆ Icc (H : ℤ) (2*(H : ℤ)))
    (F : ℤ → ℤ → ℝ) (hF : ∀ x v, F x v ≠ 0 → x ∈ s ∧ v ∈ t) :
    (∑ u ∈ Icc (0 : ℤ) 5, ∑ a ∈ Icc (1 : ℤ) H, ∑ b ∈ boxParamJ C H,
      ∑ c ∈ boxParamJ C H, F (u+6*a-6*b) (a+b+c)) =
        (H : ℝ) * ∑ x ∈ s, ∑ v ∈ t, F x v := by
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ Icc (1 : ℤ) H, ∑ x ∈ s, ∑ v ∈ t, F x v :=
      sum_congr rfl (box_param_one C H s t hs ht F hF)
    _ = _ := by
      have hcard : (Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
      rw [sum_const, hcard, nsmul_eq_mul]

end BilateralAnchor

open Finset
namespace BilateralAnchor

def boxLeft (f : ℤ → ℝ) (u b c : ℤ) := f (u - 12*b - 6*c)
def boxRight (g : ℤ → ℝ) (u c a : ℤ) := g (u + 12*a + 6*c)
def boxCentre (h : ℤ → ℝ) (u a b : ℤ) := h (u + 6*a - 6*b)
def boxStep (k : ℤ → ℝ) (a b c : ℤ) := k (a+b+c)

def boxBounds (C H : ℕ) (M N P k : ℤ → ℝ) (K ε : ℝ) : Prop :=
  let X := Icc (1:ℤ) H
  let J := boxParamJ C H
  ∀ u ∈ Icc (0:ℤ) 5,
    let A := boxLeft M u
    let B := boxRight N u
    let D := boxCentre P u
    boxMass J J A ≤ K*(H:ℝ)^2 ∧
    boxMass J (X ×ˢ X) (boxR B) ≤ K*(H:ℝ)^3 ∧
    boxMass (X ×ˢ X) (J ×ˢ J) (boxR (boxL D)) ≤ K*(H:ℝ)^4 ∧
    weightedBoxSum (X ×ˢ X) (J ×ˢ J) (J ×ˢ J)
      (boxR (boxL A)) (boxL (boxR B)) (boxR (boxL D))
      (boxK (boxK (boxK (boxStep k)))) ≤ ε*(H:ℝ)^6

private theorem box_estimate {S A B D T K ε δ H : ℝ}
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hh : 0 ≤ H)
    (hr : K^7 * ε ≤ δ^8)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ D)
    (h : |S|^8 ≤ A^4 * B^2 * D * T)
    (h₁ : A ≤ K*H^2) (h₂ : B ≤ K*H^3) (h₃ : D ≤ K*H^4) (h₄ : T ≤ ε*H^6) :
    |S| ≤ δ*H^3 := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  refine h.trans ?_
  calc
    _ ≤ A^4 * B^2 * D * (ε*H^6) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ ≤ (K*H^2)^4 * (K*H^3)^2 * (K*H^4) * (ε*H^6) := by gcongr
    _ = K^7 * ε * H^24 := by ring
    _ ≤ δ^8 * H^24 := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by ring

theorem box_transfer (C H : ℕ) (hH : 0 < H) (s t : Finset ℤ)
    (hs : s ⊆ Icc (-(C:ℤ)*H) ((C:ℤ)*H)) (ht : t ⊆ Icc (H:ℤ) (2*(H:ℤ)))
    (f g h k M N P : ℤ → ℝ)
    (hf : ∀ n, |f n| ≤ M n) (hg : ∀ n, |g n| ≤ N n) (hp : ∀ n, |h n| ≤ P n)
    (hc : ∀ n, h n ≠ 0 → n ∈ s) (hv : ∀ n, k n ≠ 0 → n ∈ t)
    {K ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hr : K^7 * ε ≤ δ^8) (hb : boxBounds C H M N P k K ε) :
    |∑ x ∈ s, ∑ v ∈ t, f (x-6*v) * g (x+6*v) * h x * k v| ≤ 6*δ*(H:ℝ)^2 := by
  let X := Icc (1:ℤ) H
  let J := boxParamJ C H
  let F := fun x v : ℤ => f (x-6*v) * g (x+6*v) * h x * k v
  have hF (x v : ℤ) (h' : F x v ≠ 0) : x ∈ s ∧ v ∈ t := by
    exact ⟨hc _ (fun hx => h' (by simp [F,hx])),hv _ (fun hv' => h' (by simp [F,hv']))⟩
  have h₀ : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  apply le_of_mul_le_mul_left _ h₀
  rw [← abs_of_pos h₀, ← abs_mul, ← box_param C H s t hs ht F hF,abs_of_pos h₀]
  calc
    _ ≤ ∑ _u ∈ Icc (0:ℤ) 5, δ*(H:ℝ)^3 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro u hu
      have hcube := box_cube X J J (boxLeft f u) (boxLeft M u) (boxRight g u)
        (boxRight N u) (boxCentre h u) (boxCentre P u) (boxStep k)
        (fun _ _ _ _ => hf _) (fun _ _ _ _ => hg _) (fun _ _ _ _ => hp _)
      have hm (i : ℤ) := (abs_nonneg _).trans (hf i)
      have hn (i : ℤ) := (abs_nonneg _).trans (hg i)
      have hP (i : ℤ) := (abs_nonneg _).trans (hp i)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hb u hu
      have hest := box_estimate he hd h₀.le hr
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hm _)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hn _) (hn _))
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
          (mul_nonneg (hP _) (hP _)) (mul_nonneg (hP _) (hP _)))
        hcube h₁ h₂ h₃ h₄
      simp only [F,(box_param_forms _ _ _ _).1,(box_param_forms _ _ _ _).2]
      exact hest
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show (Icc (0:ℤ) 5).card = 6 by decide]
      push_cast
      ring

end BilateralAnchor

import Mathlib

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {G V : Type}

def Good : List (ℕ × G) → (ℕ → Prop) → ℕ → Prop
  | [], P, a => P a
  | u::L, P, a => Good L P a ∧ Good L P (a+u.1)

def spanD (L : List (ℕ × G)) : ℕ := (L.map Prod.fst).sum

def prodD (L : List (ℕ × G)) : ℕ := (L.map Prod.fst).prod

theorem Good.origin {P : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ}
    (h : Good L P a) : P a := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih h.1

theorem Good.top {P : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ}
    (h : Good L P a) : P (a+spanD L) := by
  induction L generalizing a with
  | nil => simpa [spanD] using (show P a from h)
  | cons u L ih =>
    simpa only [spanD,List.map_cons,List.sum_cons,add_assoc] using ih h.2

theorem Good.mono {P Q : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ} (h : Good L P a)
    (hp : ∀ b, P b → Q b) : Good L Q a := by
  induction L generalizing a with
  | nil => exact hp a h
  | cons _ _ ih => exact ⟨ih h.1,ih h.2⟩

def walk [AddCommGroup V] : List (ℕ × G) → (ℕ → V) → ℕ → V
  | [], f, a => f a
  | u::L, f, a => walk L f a - walk L f (a+u.1)

theorem walk_shift [AddCommGroup V] (L : List (ℕ × G)) (f : ℕ → V) (a b : ℕ) :
    walk L (fun n => f (n+b)) a = walk L f (a+b) := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih => rw [walk,walk,ih,ih,add_right_comm a u.1 b]

theorem walk_sub [AddCommGroup V] (L : List (ℕ × G)) (f g : ℕ → V) (a : ℕ) :
    walk L (fun n => f n - g n) a = walk L f a - walk L g a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih =>
    simp only [walk,ih]
    abel

theorem walk_front [AddCommGroup V] (L : List (ℕ × G)) (f : ℕ → V) (a : ℕ) (u : ℕ × G) :
    walk (u::L) f a = walk L (fun x => f x - f (x+u.1)) a := by
  rw [walk_sub,walk_shift,walk]

theorem walk_add (L : List (ℕ × G)) (f g : ℕ → ℝ) (a : ℕ) :
    walk L (fun n => f n + g n) a = walk L f a + walk L g a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih =>
    simp only [walk,ih]
    abel

theorem walk_mul (L : List (ℕ × G)) (f : ℕ → ℝ) (a : ℕ) (c : ℝ) :
    walk L (fun n => c * f n) a = c * walk L f a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih => rw [walk,walk,ih,ih,mul_sub]

theorem walk_congr (L : List (ℕ × G)) (f g : ℕ → ℝ) (a : ℕ)
    (h : ∀ b, a ≤ b → f b = g b) : walk L f a = walk L g a := by
  induction L generalizing a with
  | nil => exact h a le_rfl
  | cons u L ih =>
    rw [walk,walk,ih _ h,ih _ (fun b hb => h b (by omega))]

def Positive (G : Type) (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ L : List (ℕ × G), L.length ≤ m → ∀ a : ℕ, 0 < a → 0 ≤ walk L f a

theorem Positive.base {m : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (a : ℕ)
    (ha : 0 < a) : 0 ≤ f a := h [] (by simp) a ha

theorem Positive.shifting {m : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (d : ℕ) :
    Positive G m (fun n => f (n+d)) := by
  intro L hl a ha
  rw [walk_shift]
  exact h L hl _ (by omega)

theorem Positive.dec {m : ℕ} {f : ℕ → ℝ} (h : Positive G (m+1) f) (u : ℕ × G) :
    Positive G m (fun n => f n - f (n+u.1)) := by
  intro L hl a ha
  rw [← walk_front]
  exact h _ (by simpa) _ ha

theorem Positive.down {m n : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (hn : n ≤ m) :
    Positive G n f := fun L hl => h L (hl.trans hn)

theorem walk_product (L : List (ℕ × G)) {f g : ℕ → ℝ}
    (hf : Positive G L.length f) (hg : Positive G L.length g)
    (a : ℕ) (ha : 0 < a) :
    walk L f a * g (a+spanD L) ≤ walk L (fun n => f n * g n) a := by
  induction L generalizing f g with
  | nil => simp [walk,spanD]
  | cons u L ih =>
    have he (n : ℕ) : f n*g n - f (n+u.1)*g (n+u.1) =
        (f n-f (n+u.1))*g (n+u.1) + f n*(g n-g (n+u.1)) := by ring
    rw [List.length_cons] at hf hg
    rw [walk_front L f,walk_front]
    simp_rw [he]
    rw [walk_add]
    have h₁ := ih (hf.dec u) ((hg.down (Nat.le_succ _)).shifting u.1)
    have h₂ := ih (hf.down (Nat.le_succ _)) (hg.dec u)
    have ht : 0 ≤ walk L (fun n => f n * (g n - g (n+u.1))) a :=
      le_trans (mul_nonneg (hf L (Nat.le_succ _) a ha)
        ((hg.dec u).base _ (by omega))) h₂
    have hspan : a + spanD (u :: L) = a + spanD L + u.1 := by
      simp only [spanD,List.map_cons,List.sum_cons]
      omega
    rw [hspan]
    exact h₁.trans (le_add_of_nonneg_right ht)

def recip (n : ℕ) : ℝ := 1/n

theorem recip_step (L : List (ℕ × G)) (u : ℕ × G) (a : ℕ) (ha : 0 < a) :
    walk (u::L) recip a = u.1 * walk L (fun n => recip n * recip (n+u.1)) a := by
  rw [walk_front,← walk_mul]
  refine walk_congr L _ _ a ?_
  intro n hn
  have : 0 < n := by omega
  unfold recip
  have hn' : (0:ℝ) < n+ (u.1:ℝ) := by positivity
  rw [Nat.cast_add]
  field_simp
  ring

theorem recip_positive (G : Type) (m : ℕ) : Positive G m recip := by
  induction m with
  | zero =>
    intro L h a ha
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [walk,recip]
    positivity
  | succ m ih =>
    intro L h a ha
    cases L with
    | nil =>
      simp only [walk,recip]
      positivity
    | cons u L =>
      have hl : L.length ≤ m := by simpa using h
      rw [recip_step L u a ha]
      apply mul_nonneg (by positivity)
      exact le_trans (mul_nonneg (ih L hl a ha) (ih.base _ (by omega)))
        (walk_product L (ih.down hl) ((ih.down hl).shifting u.1) a ha)

theorem recip_lower (L : List (ℕ × G)) (a : ℕ) (ha : 0 < a) :
    (prodD L : ℝ) / ((a + spanD L : ℕ) : ℝ)^(L.length+1) ≤ walk L recip a := by
  induction L with
  | nil => simp [walk,recip,prodD,spanD]
  | cons u L ih =>
    have hpos := recip_positive G L.length
    have hn := walk_product L hpos (hpos.shifting u.1) a ha
    rw [recip_step L u a ha]
    have ht : (a+spanD (u::L)) = a+spanD L + u.1 := by
      simp only [spanD,List.map_cons,List.sum_cons]
      omega
    rw [ht,List.length_cons]
    have hp : ((a+spanD L:ℕ):ℝ) ≤ ((a+spanD L+u.1:ℕ):ℝ) := by
      exact_mod_cast Nat.le_add_right (a+spanD L) u.1
    have hle : (prodD L:ℝ) / ((a+spanD L+u.1:ℕ):ℝ)^(L.length+1) ≤ walk L recip a :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hp _)) ih
    have h' := (mul_le_mul_of_nonneg_right hle
      (hpos.base (a+spanD L+u.1) (by omega))).trans hn
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg u.1))
    rw [show prodD (u::L) = u.1 * prodD L by simp [prodD],Nat.cast_mul,pow_succ]
    unfold recip
    ring

end OGPWindow.High

import Conjectures.Goldbach.Ogp02GowersShort.PolyDiff
import Conjectures.Goldbach.Ogp02GowersShort.Walk

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open Polynomial
variable {G : Type}

def denD : List (ℕ × G) → ℕ → ℕ
  | [], a => a
  | u::L, a => denD L a * denD L (a+u.1)

def tailD : List (ℕ × G) → ℕ → ℕ
  | [], _ => 1
  | u::L, a => tailD L a * denD L (a+u.1)

def numerator : List (ℕ × G) → (ℕ → ℤ) → ℕ → ℤ
  | [], j, a => j a
  | u::L, j, a => numerator L j a * denD L (a+u.1) - numerator L j (a+u.1) * denD L a

def denPoly : List (ℕ × G) → ℤ[X]
  | [] => X
  | u::L => denPoly L * taylor (u.1:ℤ) (denPoly L)

def numPoly : List (ℕ × G) → ℤ[X]
  | [] => 1
  | u::L => numPoly L * taylor (u.1:ℤ) (denPoly L) -
    taylor (u.1:ℤ) (numPoly L) * denPoly L

theorem denD_eq (L : List (ℕ × G)) (a : ℕ) : denD L a = a * tailD L a := by
  induction L with
  | nil => simp [denD,tailD]
  | cons u L ih => rw [denD,tailD,ih,mul_assoc]

theorem denD_pos (L : List (ℕ × G)) {a : ℕ} (ha : 0 < a) : 0 < denD L a := by
  induction L generalizing a with
  | nil => exact ha
  | cons u L ih => exact Nat.mul_pos (ih ha) (ih (by omega))

theorem denD_bound (L : List (ℕ × G)) {a A : ℕ} (ha : a+spanD L ≤ A) :
    denD L a ≤ A^(2^L.length) := by
  induction L generalizing a with
  | nil => simpa [denD,spanD] using ha
  | cons u L ih =>
    have h : a+(u.1+spanD L) ≤ A := ha
    rw [denD,List.length_cons,pow_succ,pow_mul,sq]
    exact Nat.mul_le_mul (ih (by omega)) (ih (by omega))

theorem den_eval (L : List (ℕ × G)) (a : ℕ) : (denPoly L).eval (a:ℤ) = (denD L a:ℤ) := by
  induction L generalizing a with
  | nil => rw [denPoly,denD,eval_X]
  | cons u L ih =>
    rw [denPoly,eval_mul,taylor_eval,← Nat.cast_add,ih,ih,denD,Nat.cast_mul]

theorem num_eval (L : List (ℕ × G)) (a : ℕ) :
    (numPoly L).eval (a:ℤ) = numerator L (fun _ => 1) a := by
  induction L generalizing a with
  | nil => rw [numPoly,numerator,eval_one]
  | cons u L ih =>
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,taylor_eval,← Nat.cast_add,
      den_eval,den_eval,ih,ih,numerator]

theorem num_walk (L : List (ℕ × G)) (j : ℕ → ℤ) {a : ℕ} (ha : 0 < a) :
    (numerator L j a : ℝ) = denD L a * walk L (fun b => (j b:ℝ) / b) a := by
  induction L generalizing a with
  | nil =>
    simp only [numerator,denD,walk]
    field_simp
  | cons u L ih =>
    rw [numerator,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ih ha,ih (by omega : 0 < a+u.1),denD,Nat.cast_mul,walk]
    ring

theorem num_recip (L : List (ℕ × G)) {a : ℕ} (ha : 0 < a) :
    (((numPoly L).eval (a:ℤ) : ℤ):ℝ) = denD L a * walk L recip a := by
  simp only [num_eval,num_walk L (fun _ => 1) ha,Int.cast_one]
  rfl

theorem num_nonzero (L : List (ℕ × G)) (hp : ∀ u ∈ L, 0 < u.1) : numPoly L ≠ 0 := by
  suffices h : 0 < (numPoly L).eval 0 by intro he; simp [he] at h
  induction L with
  | nil => simp [numPoly]
  | cons u L ih =>
    have hd : 0 < (denPoly L).eval (u.1:ℤ) := by
      rw [den_eval]
      exact_mod_cast denD_pos L (hp u (List.mem_cons_self ..))
    have hz : (denPoly L).eval 0 = 0 := by simpa [denD_eq] using den_eval L 0
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,zero_add,hz,mul_zero,sub_zero]
    exact mul_pos (ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))) hd

theorem poly_degree (L : List (ℕ × G)) :
    (denPoly L).natDegree ≤ 2^L.length ∧ (numPoly L).natDegree ≤ 2^L.length := by
  induction L with
  | nil => simp [denPoly,numPoly]
  | cons u L ih =>
    rw [denPoly,numPoly,List.length_cons,pow_succ,mul_two]
    constructor
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_taylor]
      exact add_le_add ih.1 ih.1
    · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
        (natDegree_mul_le.trans ?_)) <;> rw [natDegree_taylor] <;> exact add_le_add ih.2 ih.1

theorem num_eval_bound (L : List (ℕ × G)) {a A : ℕ} (ha : a+spanD L ≤ A) :
    |(((numPoly L).eval (a:ℤ) : ℤ):ℝ)| ≤ (2*(1+(A:ℝ)))^(2^L.length) := by
  induction L generalizing a with
  | nil =>
    simp only [numPoly,eval_one,Int.cast_one,abs_one,List.length_nil,pow_zero,pow_one]
    linarith [Nat.cast_nonneg (α:=ℝ) A]
  | cons u L ih =>
    let n := 2^L.length
    let B := 1+(A:ℝ)
    have h : a+(u.1+spanD L) ≤ A := ha
    have h₁ : a + spanD L ≤ A := by omega
    have h₂ : a+u.1+spanD L ≤ A := by omega
    have hden (b : ℕ) (hb : b+spanD L ≤ A) : |((denD L b:ℤ):ℝ)| ≤ B^n := by
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      refine le_trans (b:= (A:ℝ)^n) (by exact_mod_cast denD_bound L hb) ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by unfold B; linarith) _
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,taylor_eval,← Nat.cast_add,
      den_eval,den_eval,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,List.length_cons,pow_succ,pow_mul,sq]
    have hb : 0 < B := by unfold B; positivity
    have h₃ := mul_le_mul (ih h₁) (hden _ h₂) (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (ih h₂) (hden _ h₁) (abs_nonneg _) (by positivity)
    refine (add_le_add h₃ h₄).trans ?_
    change (2*B)^n * B^n + (2*B)^n * B^n ≤ (2*B)^n * (2*B)^n
    rw [← mul_add,← two_mul]
    exact mul_le_mul_of_nonneg_left (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by unfold n; positivity))
        (by positivity)) (by positivity)

theorem span_bound (L : List (ℕ × G)) {D : ℝ} (hd : ∀ u ∈ L, (u.1:ℝ) ≤ D) :
    (spanD L:ℝ) ≤ L.length * D := by
  induction L with
  | nil => simp [spanD]
  | cons u L ih =>
    rw [show spanD (u::L) = u.1+spanD L by rfl,Nat.cast_add,List.length_cons,
      Nat.cast_succ,add_mul,one_mul,add_comm (_*D)]
    exact add_le_add (hd u (by simp)) (ih (fun v hv => hd v (List.mem_cons_of_mem _ hv)))

theorem num_tame (L : List (ℕ × G)) {D : ℝ} (hD : 16 ≤ D)
    (hl : (L.length : ℝ) ≤ D) (hd : ∀ u ∈ L, (u.1:ℝ) ≤ D) :
    tame (numPoly L) (D^4) (2^L.length) := by
  have hp : 0 < D := by linarith
  have hs : (spanD L:ℝ) ≤ D^2 := by
    rw [sq]
    exact (span_bound L hd).trans (mul_le_mul_of_nonneg_right hl hp.le)
  intro a
  refine (num_eval_bound L (le_refl (a+spanD L))).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_add]
  have h₁ : 16 ≤ D^2 := by nlinarith
  have h₂ : 16*D^2 ≤ D^4 := by nlinarith [sq_nonneg (D^2 - 16)]
  have h₃ : 2 ≤ D^4 := by linarith
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) a)]

theorem walk_error {L : List (ℕ × G)} {a : ℕ} {f g : ℕ → ℝ} {e : ℝ}
    (h : Good L (fun b => |f b - g b| ≤ e) a) :
    |walk L f a - walk L g a| ≤ 2^L.length * e := by
  induction L generalizing a with
  | nil => simpa [walk] using (show |f a-g a| ≤ e from h)
  | cons u L ih =>
    rw [walk,walk,sub_sub_sub_comm,List.length_cons,pow_succ']
    exact (abs_sub _ _).trans ((add_le_add (ih h.1) (ih h.2)).trans (le_of_eq (by ring)))

theorem walk_int {L : List (ℕ × G)} {a : ℕ} {f : ℕ → ℝ}
    (h : Good L (fun b => ∃ z : ℤ, f b = z) a) : ∃ z : ℤ, walk L f a = z := by
  induction L generalizing a with
  | nil => exact h
  | cons u L ih =>
    obtain ⟨z,hz⟩ := ih h.1
    obtain ⟨w,hw⟩ := ih h.2
    exact ⟨z-w,by rw [walk,hz,hw,Int.cast_sub]⟩

theorem near_num {L : List (ℕ × G)} {a : ℕ} {v : ℕ → ℝ} {e ψ : ℝ} (ha : 0 < a)
    (j : ℕ → ℤ)
    (hclose : Good L (fun b => |v b - ((j b:ℝ) / b + ψ * recip b)| ≤ e) a)
    (hzero : ∃ r : ℤ, walk L v a = r) :
    near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) ((denD L a:ℝ)*(2^L.length*e)) := by
  obtain ⟨r,hr⟩ := hzero
  have h := walk_error (f:=v) (g:=fun b => (j b:ℝ) / b + ψ * recip b) hclose
  rw [walk_add,walk_mul,hr] at h
  refine ⟨(denD L a:ℤ)*r - numerator L j a,?_⟩
  rw [num_recip L ha,Int.cast_sub,Int.cast_mul,Int.cast_natCast,num_walk L j ha]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have he (x y z t : ℝ) (hx : 0 ≤ x) :
      |x*y*ψ - (x*z-x*t)| = x * |z - (t + ψ*y)| := by
    rw [show x*y*ψ - (x*z-x*t) = -(x*(z-(t+ψ*y))) by ring,abs_neg,abs_mul,abs_of_nonneg hx]
  exact he _ _ _ _ (Nat.cast_nonneg _)

theorem tail_coprime {L : List (ℕ × G)} {a A : ℕ}
    (ha : a.Prime) (ha₁ : A ≤ a) (hs : ∀ u ∈ L, 0 < u.1)
    (h : Good L (fun b => b < 2*A) a) : Nat.Coprime a (tailD L a) := by
  have h' (L' : List (ℕ × G)) (b : ℕ) (hb : a < b) (hg : Good L' (fun c => c < 2*A) b) :
      Nat.Coprime a (denD L' b) := by
    induction L' generalizing b with
    | nil =>
      rw [denD,ha.coprime_iff_not_dvd]
      intro hd
      have h₂ : b < 2*A := hg
      have h₃ : a ∣ b-a := Nat.dvd_sub hd (dvd_refl _)
      have := Nat.le_of_dvd (by omega : 0 < b-a) h₃
      omega
    | cons u R ih =>
      rw [denD]
      exact (ih b hb hg.1).mul_right (ih _ (by omega) hg.2)
  induction L with
  | nil => simp [tailD]
  | cons u L ih =>
    rw [tailD]
    refine (ih (fun v hv => hs v (by simp [hv])) h.1).mul_right (h' _ _ ?_ h.2)
    exact Nat.lt_add_of_pos_right (hs u (by simp))

theorem num_dvd {L : List (ℕ × G)} (j : ℕ → ℤ) (a : ℕ) :
    (a:ℤ) ∣ numerator L j a - j a * tailD L a := by
  induction L with
  | nil => simp [numerator,tailD]
  | cons u L ih =>
    rw [numerator,tailD,Nat.cast_mul,denD_eq L a,Nat.cast_mul]
    rw [show numerator L j a * (denD L (a+u.1):ℤ) -
      numerator L j (a+u.1) * (a * (tailD L a:ℤ)) -
      j a * ((tailD L a:ℤ) * denD L (a+u.1)) =
      (numerator L j a - j a * tailD L a) * denD L (a+u.1) -
      (a:ℤ) * (numerator L j (a+u.1) * tailD L a) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

end OGPWindow.High

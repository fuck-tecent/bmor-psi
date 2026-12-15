import Mathlib

namespace SphMS
open Finset
open scoped Pointwise
noncomputable section
namespace CycleBox
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℤ

def box (L : Fin n → ℕ) (S : ℤ) (x : V n) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i < L i) ∧ ∑ i, x i = S

lemma doubleBound {L : Fin n → ℕ} {S : ℤ} {A : Finset (V n)}
    (ha : ∀ x, x ∈ A ↔ box L S x) :
    (A + A).card ≤ A.card * Fintype.card (Fin n → Fin 3) := by
  classical
  have aux : ∀ z ∈ A + A, ∃ x ∈ A, ∀ i, -1 ≤ z i - 2*x i ∧ z i - 2*x i ≤ 1 := by
    intro z hz
    obtain ⟨a,ha',b,hb',rfl⟩ := mem_add.mp hz
    obtain ⟨ea,sa⟩ := (ha a).mp ha'
    obtain ⟨eb,sb⟩ := (ha b).mp hb'
    let t := univ.filter (fun i => (a i + b i) % 2 = 1)
    let w := fun i => (a i + b i) / 2
    have ht : 2*S = 2*(∑ i, w i) + (t.card : ℤ) := by
      calc
        _ = ∑ i, (a i + b i) := by rw [sum_add_distrib,sa,sb]; ring
        _ = ∑ i, (2*w i + if (a i + b i) % 2 = 1 then (1 : ℤ) else 0) := by
          apply sum_congr rfl
          intro i _
          dsimp [w]
          split <;> omega
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_filter]; simp [t]
    obtain ⟨u,hu,cu⟩ := exists_subset_card_eq (show t.card / 2 ≤ t.card by omega)
    let x := fun i => w i + if i ∈ u then (1 : ℤ) else 0
    have hx (i : Fin n) : -1 ≤ (a+b) i - 2*x i ∧ (a+b) i - 2*x i ≤ 1 := by
      simp only [Pi.add_apply, x, w]
      split
      · rename_i h
        have := (mem_filter.mp (hu h)).2
        omega
      · omega
    refine ⟨x, (ha _).mpr ⟨fun i => ?_, ?_⟩, hx⟩
    · have h := hx i
      rw [Pi.add_apply] at h
      have := ea i
      have := eb i
      omega
    · simp only [x, sum_add_distrib, ← sum_filter, show univ.filter (fun i => i ∈ u) = u by ext; simp, sum_const, nsmul_eq_mul, mul_one]
      omega
  choose! f hf he using aux
  let g := fun z : V n => fun i : Fin n => (⟨((z i - 2*f z i + 1).toNat % 3), by omega⟩ : Fin 3)
  rw [← card_univ, ← card_product]
  apply card_le_card_of_injOn (fun z => (f z, g z))
  · exact fun z hz => mem_product.mpr ⟨hf z hz, mem_univ _⟩
  intro a ha' b hb' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  funext i
  have e := congrArg Fin.val (congrFun h₂ i)
  simp only [g] at e
  have := he a ha' i
  have := he b hb' i
  have := congrFun h₁ i
  omega

lemma diffBound {L : Fin n → ℕ} {S : ℤ} {A : Finset (V n)}
    (ha : ∀ x, x ∈ A ↔ box L S x) (hn : A.Nonempty) :
    (A - A).card ≤ A.card * (Fintype.card (Fin n → Fin 3))^2 := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hn)
  refine (ruzsa_triangle_inequality_sub_add_add A A A).trans ?_
  exact (Nat.mul_le_mul (doubleBound ha) (doubleBound ha)).trans_eq (by ring)

def mv (i j : Fin n) (d : ℤ) : V n :=
  fun k => (if k = j then d else 0) - (if k = i then d else 0)

lemma mvsum (i j : Fin n) (d : ℤ) : ∑ k, mv i j d k = 0 := by
  simp [mv,sum_sub_distrib]

variable {A : Finset (V n)} {f : V n → ℝ} {E : ℝ}

def charge (A : Finset (V n)) (f : V n → ℝ) (d x : V n) : ℝ :=
  if x+d ∈ A then (f x - f (x+d))^2 else 0

def good (A : Finset (V n)) (f : V n → ℝ) (E : ℝ) (d : V n) : Prop :=
  (∑ x ∈ A, charge A f d x) ≤ E

lemma posC (d x : V n) : 0 ≤ charge A f d x := by unfold charge; split <;> positivity

lemma shift {d e : V n} (h : good A f E d) :
    (∑ x ∈ A, if x+e ∈ A then charge A f d (x+e) else 0) ≤ E := by
  rw [← sum_filter, ← sum_image (f := charge A f d) (g := fun x => x+e)
    (fun x _ y _ h => add_right_cancel h)]
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => posC _ _)
  exact image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2

lemma joinG {d e : V n} (a : good A f E d) (b : good A f E e)
    (h : ∀ x ∈ A, x+(d+e) ∈ A → x+d ∈ A ∨ x+e ∈ A) :
    good A f (8*E) (d+e) := by
  unfold good
  have g := shift (e := e) a
  have k := shift (e := d) b
  unfold good at a b
  refine le_trans (b := ∑ x ∈ A, 2 * (charge A f d x + charge A f e x +
    (if x+e ∈ A then charge A f d (x+e) else 0) +
    (if x+d ∈ A then charge A f e (x+d) else 0))) (sum_le_sum ?_) ?_
  · intro x hx
    have hd := posC (A:=A) (f:=f) d x
    have he := posC (A:=A) (f:=f) e x
    have hi (u v : V n) : 0 ≤ if x+u ∈ A then charge A f v (x+u) else 0 := by
      split
      · exact posC _ _
      · exact le_rfl
    have hi₁ := hi d e
    have hi₂ := hi e d
    unfold charge at ⊢
    split
    · rename_i hy
      rcases h x hx hy with p|p
      · unfold charge at he hi₂
        rw [ite_eq_left p, ite_eq_left p, add_assoc x d e, ite_eq_left hy]
        nlinarith [sq_nonneg (f x + f (x+(d+e)) - 2*f (x+d))]
      · unfold charge at hd hi₁
        rw [ite_eq_left p, ite_eq_left p, add_assoc x e d, add_comm e d, ite_eq_left hy]
        nlinarith [sq_nonneg (f x + f (x+(d+e)) - 2*f (x+e))]
    · unfold charge at *
      linarith
  · rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith

end CycleBox
end

open Finset
open scoped Pointwise
noncomputable section
namespace CycleBox
variable {n : ℕ} {L : Fin n → ℕ} {S : ℤ}
variable {A : Finset (V n)} {f : V n → ℝ} {E : ℝ}

lemma good.mono {d : V n} {E' : ℝ} (h : good A f E d) (e : E ≤ E') : good A f E' d :=
  le_trans h e

lemma stepG (ha : ∀ x, x ∈ A ↔ box L S x)
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {d : ℤ} (hd : 0 ≤ d) (hk : 2*d ≤ L k)
    (a : good A f E (mv i k d)) (b : good A f E (mv k j d)) :
    good A f (8*E) (mv i j d) := by
  have eq : mv i k d + mv k j d = mv i j d := by
    funext l
    simp only [Pi.add_apply, mv]
    ring
  rw [← eq]
  apply joinG a b
  intro x hx hy
  rw [eq] at hy
  obtain ⟨hx,sx⟩ := (ha x).mp hx
  have hy := ((ha _).mp hy).1
  by_cases h : x k + d < L k
  · left
    apply (ha _).mpr
    refine ⟨fun l => ?_, by simp [Pi.add_apply,sum_add_distrib,mvsum,sx]⟩
    have h₁ := hx l
    have h₂ := hy l
    simp only [Pi.add_apply,mv] at h₂ ⊢
    split_ifs at * <;> subst_vars <;> omega
  · right
    apply (ha _).mpr
    refine ⟨fun l => ?_, by simp [Pi.add_apply,sum_add_distrib,mvsum,sx]⟩
    have h₁ := hx l
    have h₂ := hy l
    simp only [Pi.add_apply,mv] at h₂ ⊢
    split_ifs at * <;> subst_vars <;> omega

def edges (A : Finset (V n)) (f : V n → ℝ) (E : ℝ) :=
  ∀ (i j : Fin n), i.val ≤ j.val + 1 → j.val ≤ i.val + 1 →
    ∀ d : ℤ, good A f E (mv i j d)

lemma smallG (ha : ∀ x, x ∈ A ↔ box L S x) (he : 0 ≤ E) (g : edges A f E)
    {d : ℤ} (hd : 0 ≤ d) (hk : ∀ k, 2*d ≤ (L k : ℤ))
    (m : ℕ) (i j : Fin n) (hi : i.val ≤ j.val + m) (hj : j.val ≤ i.val + m) :
    good A f (8^m * E) (mv i j d) := by
  induction m generalizing i j with
  | zero => simpa using g i j (by omega) (by omega) d
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    by_cases hb : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
    · apply (g i j hb.1 hb.2 d).mono
      have h : (1 : ℝ) ≤ 8^m := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨k,hki,hkj,h₁,h₂,h₃,h₄⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧
        i.val ≤ k.val + m ∧ k.val ≤ i.val + m ∧ k.val ≤ j.val + m ∧ j.val ≤ k.val + m := by
      by_cases hl : i.val < j.val
      · refine ⟨⟨i.val+1,by omega⟩, ?_⟩
        simp only [ne_eq,Fin.ext_iff]
        omega
      · refine ⟨⟨j.val+1,by omega⟩, ?_⟩
        simp only [ne_eq,Fin.ext_iff]
        omega
    exact stepG ha (by intro h; subst j; omega) hki hkj hd (hk k) (ih i k h₁ h₂) (ih k j h₃ h₄)

lemma pairG (ha : ∀ x, x ∈ A ↔ box L S x) (he : 0 ≤ E) (g : edges A f E)
    (hl : ∀ i, 2 ≤ L i) (hl' : ∀ i j, L i ≤ L j + 1)
    (i j : Fin n) (d : ℤ) (hd : 0 ≤ d) (hd' : d < L i) :
    good A f (8^(n+2) * E) (mv i j d) := by
  have aux (m : ℕ) (t : ℤ) (ht : 0 ≤ t) (h : ∀ k, t ≤ (2^m : ℤ) * ((L k : ℤ) / 2)) :
      good A f (8^(n+m)*E) (mv i j t) := by
    induction m generalizing t with
    | zero =>
      simp only [pow_zero,one_mul] at h
      exact smallG ha he g ht (fun k => by have := h k; omega) n i j (by omega) (by omega)
    | succ m ih =>
      by_cases hh : ∀ k, 2*t ≤ (L k : ℤ)
      · apply (smallG ha he g ht hh n i j (by omega) (by omega)).mono
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) he
      push Not at hh
      obtain ⟨l,hl0⟩ := hh
      have eq : mv i j (t/2) + mv i j (t-t/2) = mv i j t := by
        funext a
        simp only [Pi.add_apply,mv]
        split_ifs <;> ring
      rw [← eq, ← Nat.add_assoc, pow_succ', mul_assoc]
      apply joinG (ih (t/2) (by omega) ?_) (ih (t-t/2) (by omega) ?_)
      · intro x hx hy
        left
        rw [eq] at hy
        obtain ⟨hx,sx⟩ := (ha x).mp hx
        have hy := ((ha _).mp hy).1
        apply (ha _).mpr
        refine ⟨fun a => ?_, by simp [Pi.add_apply,sum_add_distrib,mvsum,sx]⟩
        have h₁ := hx a
        have h₂ := hy a
        simp only [Pi.add_apply,mv] at h₂ ⊢
        split_ifs at * <;> omega
      · intro k
        have := h k
        rw [pow_succ,mul_right_comm] at this
        omega
      · intro k
        have := h k
        rw [pow_succ,mul_right_comm] at this
        omega
  apply aux 2 d hd
  intro k
  have := hl' i k
  have := hl k
  norm_num
  omega

end CycleBox
end

open Finset
open scoped Pointwise
noncomputable section
namespace CycleBox
variable {n : ℕ} {L : Fin n → ℕ} {S : ℤ}
variable {A : Finset (V n)} {f : V n → ℝ} {E : ℝ}

lemma allG (ha : ∀ x, x ∈ A ↔ box L S x) (he : 0 ≤ E) (g : edges A f E)
    (hl : ∀ i, 2 ≤ L i) (hl' : ∀ i j, L i ≤ L j + 1)
    (m : ℕ) (d : V n) (hs : ∑ i, d i = 0) (hd : (univ.filter (fun i => d i ≠ 0)).card ≤ m)
    (hb : ∀ i, -d i < L i) :
    good A f (8^m * (8^(n+2)*E)) d := by
  induction m generalizing d with
  | zero =>
    have h : d = 0 := by
      funext i
      by_contra h
      have : 0 < (univ.filter (fun i => d i ≠ 0)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      omega
    subst d
    simp [good,charge]
    positivity
  | succ m ih =>
    by_cases h : d = 0
    · subst d
      simp [good,charge]
      positivity
    obtain ⟨i,hi⟩ : ∃ i, d i < 0 := by
      by_contra! hn
      apply h
      funext i
      exact ((sum_eq_sum_iff_of_le (s:=univ) (fun j _ => hn j)).mp
        (by simp [hs]) i (mem_univ _)).symm
    obtain ⟨j,hj⟩ : ∃ j, 0 < d j := by
      by_contra! hn
      apply h
      funext i
      exact (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => hn j)).mp
        (by simp [hs]) i (mem_univ _)
    have hij : i ≠ j := by intro h; subst j; omega
    let t := min (-d i) (d j)
    let e := mv i j t
    have h₁ : good A f (8^m * (8^(n+2)*E)) e := by
      apply (pairG ha he g hl hl' i j t (by unfold t; omega) (lt_of_le_of_lt (min_le_left _ _) (hb i))).mono
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h₂ : good A f (8^m * (8^(n+2)*E)) (d-e) := by
      apply ih
      · simp [Pi.sub_apply,sum_sub_distrib,hs,e,mvsum]
      · suffices (univ.filter (fun k => (d-e) k ≠ 0)) ⊂ (univ.filter (fun k => d k ≠ 0)) by
          have := card_lt_card this
          omega
        constructor
        · intro k hk
          replace hk := (mem_filter.mp hk).2
          simp only [mem_filter,mem_univ,true_and,Pi.sub_apply,e,mv,t] at *
          split_ifs at hk <;> subst_vars <;> omega
        · intro hh
          have ai := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,ne_of_lt hi⟩))).2
          have aj := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ j,ne_of_gt hj⟩))).2
          simp [e,mv,hij,hij.symm,t] at ai aj
          omega
      · intro k
        have := hb k
        have := hl k
        simp only [Pi.sub_apply,e,mv,t]
        split_ifs <;> subst_vars <;> omega
    have eq : e + (d-e) = d := by abel
    rw [pow_succ',mul_assoc, ← eq]
    apply joinG h₁ h₂
    intro x hx hy
    left
    rw [eq] at hy
    obtain ⟨hx,sx⟩ := (ha x).mp hx
    have hy := ((ha _).mp hy).1
    apply (ha _).mpr
    refine ⟨fun k => ?_, by simp [Pi.add_apply,sum_add_distrib,e,mvsum,sx]⟩
    have hh := hx k
    have hh' := hy k
    simp only [Pi.add_apply,e,mv,t] at hh' ⊢
    split_ifs <;> subst_vars <;> omega

def constC (n : ℕ) : ℝ := (Fintype.card (Fin n → Fin 3) : ℝ)^2 * (8^n * 8^(n+2))

lemma varianceG (ha : ∀ x, x ∈ A ↔ box L S x) (he : 0 ≤ E) (g : edges A f E)
    (hl : ∀ i, 2 ≤ L i) (hl' : ∀ i j, L i ≤ L j + 1) (hz : ∑ x ∈ A, f x = 0) :
    ∑ x ∈ A, f x ^ 2 ≤ constC n * E := by
  by_cases hn : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    unfold constC
    positivity
  have est (d : V n) (hd : d ∈ A - A) : good A f (8^n * (8^(n+2)*E)) d := by
    obtain ⟨a,ha',b,hb',rfl⟩ := mem_sub.mp hd
    obtain ⟨ea,sa⟩ := (ha a).mp ha'
    obtain ⟨eb,sb⟩ := (ha b).mp hb'
    apply allG ha he g hl hl'
    · simp [Pi.sub_apply,sum_sub_distrib,sa,sb]
    · exact (card_filter_le _ _).trans (by simp)
    · intro i
      have := ea i
      have := eb i
      rw [Pi.sub_apply]
      omega
  have eq (x : V n) (hx : x ∈ A) :
      ∑ d ∈ A-A, charge A f d x = ∑ y ∈ A, (f x - f y)^2 := by
    unfold charge
    rw [← sum_filter]
    refine sum_bij (fun d _ => x+d) (fun d hd => (mem_filter.mp hd).2)
      (fun _ _ _ _ hh => add_left_cancel hh) ?_ (fun _ _ => rfl)
    intro y hy
    exact ⟨y-x,mem_filter.mpr ⟨sub_mem_sub hy hx,by simpa using hy⟩,by simp⟩
  have hc : ((A-A).card : ℝ) ≤ A.card * (Fintype.card (Fin n → Fin 3) : ℝ)^2 := by
    exact_mod_cast diffBound ha hn
  apply le_of_mul_le_mul_left _ (show 0 < (A.card : ℝ) by exact_mod_cast card_pos.mpr hn)
  calc
    _ = ∑ x ∈ A, (A.card : ℝ) * f x ^ 2 := mul_sum ..
    _ ≤ ∑ x ∈ A, ∑ d ∈ A-A, charge A f d x := by
      apply sum_le_sum
      intro x hx
      rw [eq x hx]
      simp only [sub_sq, sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,hz,mul_zero,sub_zero]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ _d ∈ A-A, 8^n * (8^(n+2)*E) := by rw [sum_comm]; exact sum_le_sum est
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (8:ℝ)^n*(8^(n+2)*E))).trans_eq
        (by unfold constC; ring)

end CycleBox
end

open Finset
noncomputable section
namespace CycleBox
variable {n : ℕ} {L : Fin n → ℕ} {S : ℤ}
variable {A : Finset (V n)} {f : V n → ℝ} {E : ℝ}

def cost {α : Type} (f g h : α → ℝ) (x : α) :=
  (f x - g x)^2 + (g x - h x)^2

lemma costpos {α : Type} (f g h : α → ℝ) (x : α) : 0 ≤ cost f g h x := by
  unfold cost
  positivity

lemma edgeG (g h : V n → ℝ)
    (he : ∀ (i j : Fin n), i.val + 1 = j.val → ∀ (d : ℤ) (x : V n), x ∈ A →
      x+mv i j d ∈ A → g x = g (x+mv i j d) ∨ h x = h (x+mv i j d)) :
    edges A f (8 * ∑ x ∈ A, cost f g h x) := by
  intro i j hi hj d
  have aux (x : V n) (hx : x ∈ A) (hy : x+mv i j d ∈ A) :
      g x = g (x+mv i j d) ∨ h x = h (x+mv i j d) := by
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact he i j (by omega) d x hx hy
    · have : i = j := Fin.ext a
      subst j
      have : mv i i d = 0 := by ext; simp [mv]
      simp [this]
    · have e : mv i j d = mv j i (-d) := by
        ext
        simp only [mv]
        split_ifs <;> ring
      rw [e] at hy ⊢
      exact he j i (by omega) (-d) x hx hy
  let v := mv i j d
  have hshift : (∑ x ∈ A, if x+v ∈ A then cost f g h (x+v) else 0) ≤ ∑ x ∈ A, cost f g h x := by
    rw [← sum_filter, ← sum_image (f := cost f g h) (g := fun x => x+v)
      (fun x _ y _ h => add_right_cancel h)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => costpos _ _ _ _)
    exact image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2
  unfold good
  refine le_trans (b := ∑ x ∈ A, 4*(cost f g h x + if x+v ∈ A then cost f g h (x+v) else 0))
    (sum_le_sum ?_) ?_
  · intro x hx
    change charge A f v x ≤ _
    unfold charge
    split
    · rename_i hy
      have hh : g x = g (x+v) ∨ h x = h (x+v) := aux x hx hy
      unfold cost
      rcases hh with hh|hh
      · rw [hh]
        nlinarith [sq_nonneg (f x + f (x+v) - 2*g (x+v)),sq_nonneg (f x - f (x+v))]
      · rw [hh]
        have z (a b c r s : ℝ) : (a-b)^2 ≤ 4*((a-c)^2+(c-s)^2+((b-r)^2+(r-s)^2)) := by
          nlinarith [sq_nonneg (a+b-2*s),sq_nonneg (a+s-2*c),sq_nonneg (b+s-2*r)]
        exact z _ _ _ _ _
    · simp only [add_zero]
      exact mul_nonneg (by norm_num) (costpos _ _ _ _)
  · rw [← mul_sum,sum_add_distrib]
    linarith

abbrev W (n : ℕ) := Fin n → ℕ
def up (x : W n) : V n := fun i => (x i : ℤ)
def dn (x : V n) : W n := fun i => (x i).toNat

lemma down (x : W n) : dn (up x) = x := by ext; simp [dn,up]

lemma natG (hl : ∀ i, 2 ≤ L i) (hl' : ∀ i j, L i ≤ L j + 1)
    (U : Finset (W n)) (hu : ∀ x, x ∈ U ↔ ∀ i, x i < L i)
    (f g h : W n → ℝ)
    (he : ∀ (i j : Fin n), i.val + 1 = j.val → ∀ (d : ℤ) (x : V n),
      (∀ k, 0 ≤ x k) → (∀ k, 0 ≤ (x+mv i j d) k) →
      g (dn x) = g (dn (x+mv i j d)) ∨ h (dn x) = h (dn (x+mv i j d)))
    (hz : ∀ s : ℕ, ∑ x ∈ U with ∑ i, x i = s, f x = 0) :
    ∑ x ∈ U, (f x)^2 ≤ constC n * (8 * ∑ x ∈ U, cost f g h x) := by
  classical
  let t := fun x : W n => ∑ i, x i
  have mu : ∀ x ∈ U, t x ∈ U.image t := fun x hx => mem_image_of_mem t hx
  rw [← sum_fiberwise_of_maps_to mu, ← sum_fiberwise_of_maps_to mu (cost f g h),
      mul_sum (U.image t), mul_sum (U.image t)]
  apply sum_le_sum
  intro s _
  let B := U.filter (fun x => t x = s)
  let A := B.image up
  have ha : ∀ x, x ∈ A ↔ box L (s:ℤ) x := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      refine ⟨fun i => ⟨by simp [up],by unfold up; exact_mod_cast (hu y).mp hy i⟩,?_⟩
      simp only [t] at hs
      simp only [up]
      exact_mod_cast hs
    · rintro ⟨hx,hs⟩
      have eq : up (dn x) = x := by ext i; exact Int.toNat_of_nonneg (hx i).1
      refine mem_image.mpr ⟨dn x,mem_filter.mpr ⟨(hu _).mpr ?_,?_⟩,eq⟩
      · intro i
        have := (hx i)
        simp only [dn]
        omega
      · rw [← eq] at hs
        simp only [up] at hs
        unfold t
        exact_mod_cast hs
  have inj : Set.InjOn (@up n) ↑B := (Function.LeftInverse.injective (@down n)).injOn
  have hz' : ∑ x ∈ A, (f ∘ dn) x = 0 := by
    unfold A
    rw [sum_image inj]
    simp only [Function.comp_apply,down]
    exact hz s
  have eh := edgeG (A:=A) (f:=f ∘ dn) (g ∘ dn) (h ∘ dn)
    (fun i j hij d x hx hy => he i j hij d x (fun k => (((ha _).mp hx).1 k).1)
      (fun k => (((ha _).mp hy).1 k).1))
  have res := varianceG ha (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => costpos _ _ _ _)))
    eh hl hl' hz'
  unfold A at res
  rw [sum_image inj,sum_image inj] at res
  simp only [cost,Function.comp_apply,down] at res
  exact res

end CycleBox
end

open Finset
noncomputable section
namespace CycleBox
variable {n r : ℕ}

def proj (U : Finset (W n)) (p : W n → Fin r → ℕ) (f : W n → ℝ) (x : W n) : ℝ :=
  let F := U.filter (fun y => ∀ i, p y i = p x i)
  ((F.card : ℝ)⁻¹) * ∑ y ∈ F, f y

lemma same (U : Finset (W n)) (p : W n → Fin r → ℕ) (f : W n → ℝ)
    (x y : W n) (h : ∀ i, p x i = p y i) : proj U p f x = proj U p f y := by
  unfold proj
  simp only [h]

lemma pyth (U : Finset (W n)) (p : W n → Fin r → ℕ) (f : W n → ℝ) :
    (∑ x ∈ U, (f x - proj U p f x)^2) + (∑ x ∈ U, proj U p f x ^ 2) =
    ∑ x ∈ U, (f x)^2 := by
  classical
  have mu : ∀ x ∈ U, p x ∈ U.image p := fun x hx => mem_image_of_mem p hx
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to mu, ← sum_fiberwise_of_maps_to mu (fun x => f x ^ 2)]
  apply sum_congr rfl
  intro z hz
  let F := U.filter (fun y => p y = z)
  let a := (F.card : ℝ)⁻¹ * ∑ x ∈ F, f x
  have hv : ∀ x ∈ F, proj U p f x = a := by
    intro x hx
    have he : U.filter (fun y => ∀ i, p y i = p x i) = F := by
      ext y
      simp [F,← funext_iff,(mem_filter.mp hx).2]
    simp only [proj,he,a]
  have hp : 0 < (F.card : ℝ) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have eq : (F.card : ℝ)*a = ∑ x ∈ F, f x := by
    unfold a
    field_simp
  change (∑ x ∈ F, ((f x - proj U p f x)^2 + proj U p f x ^ 2)) = ∑ x ∈ F, f x^2
  calc
    _ = ∑ x ∈ F, (f x ^ 2 - 2*a*f x + 2*a^2) := by
      apply sum_congr rfl
      intro x hx
      rw [hv x hx]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← eq]
      ring

lemma coord (i j a b : Fin n) (d : ℤ) (x : V n)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ (x+mv i j d) k)
    (hr : (a = i ∧ b = j) ∨ (a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j)) :
    dn x a + dn x b = dn (x+mv i j d) a + dn (x+mv i j d) b := by
  have h₁ := hx a
  have h₂ := hx b
  have h₃ := hy a
  have h₄ := hy b
  simp only [dn,Pi.add_apply,mv] at h₃ h₄ ⊢
  rcases hr with ⟨rfl,rfl⟩|⟨h,h',e,e'⟩
  · by_cases hh : a = b
    · subst b; simp
    · simp only [ite_eq_right hh,ite_eq_right (Ne.symm hh),ite_true] at h₃ h₄ ⊢
      omega
  · simp [h,h',e,e']

def first (r : ℕ) (x : W (2*r)) (i : Fin r) :=
  x ⟨2*i.val,by omega⟩ + x ⟨2*i.val+1,by omega⟩

def second (r : ℕ) (hr : 2 ≤ r) (x : W (2*r)) (i : Fin r) :=
  x ⟨2*i.val+1,by omega⟩ + x ⟨Nat.mod (2*i.val+2) (2*r),Nat.mod_lt _ (by omega)⟩

lemma adjeq (hr : 2 ≤ r) (U : Finset (W (2*r))) (f : W (2*r) → ℝ)
    (i j : Fin (2*r)) (hij : i.val+1 = j.val) (d : ℤ) (x : V (2*r))
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ (x+mv i j d) k) :
    let g := proj U (second r hr) f
    let h := proj U (first r) g
    g (dn x) = g (dn (x+mv i j d)) ∨ h (dn x) = h (dn (x+mv i j d)) := by
  dsimp only
  by_cases hp : i.val % 2 = 0
  · right
    apply same
    intro a
    unfold first
    apply coord _ _ _ _ _ _ hx hy
    simp only [ne_eq,Fin.ext_iff]
    omega
  · left
    apply same
    intro a
    unfold second
    apply coord _ _ _ _ _ _ hx hy
    simp only [ne_eq,Fin.ext_iff]
    change (2*a.val+1 = i.val ∧ (2*a.val+2) % (2*r) = j.val) ∨ _
    have eq : Nat.mod (2*a.val+2) (2*r) = if 2*a.val+2 = 2*r then 0 else 2*a.val+2 := by
      split
      · rename_i e
        rw [e]; exact Nat.mod_self _
      · exact Nat.mod_eq_of_lt (by omega)
    change (2*a.val+1 = i.val ∧ Nat.mod (2*a.val+2) (2*r) = j.val) ∨ _
    rw [eq]
    split <;> omega

end CycleBox
end

open CycleBox Finset


theorem Conjectures.Goldbach.PcEvenCycleMatchingGap : (by
  classical
  exact ∀ (r : ℕ), (hr : 2 ≤ r) → ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
    ∀ (L : Fin (2 * r) → ℕ), (∀ i, 2 ≤ L i) → (∀ i j, L i ≤ L j + 1) →
      let Ω : Finset (Fin (2 * r) → ℕ) := Fintype.piFinset (fun i => Finset.range (L i))
      let P₁ : ((Fin (2 * r) → ℕ) → ℝ) → ((Fin (2 * r) → ℕ) → ℝ) := fun f x =>
        let F := Ω.filter (fun y => ∀ i : Fin r,
          y ⟨2 * i.1, by have := i.isLt; omega⟩ + y ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ =
          x ⟨2 * i.1, by have := i.isLt; omega⟩ + x ⟨2 * i.1 + 1, by have := i.isLt; omega⟩)
        ((F.card : ℝ)⁻¹) * ∑ y ∈ F, f y
      let P₂ : ((Fin (2 * r) → ℕ) → ℝ) → ((Fin (2 * r) → ℕ) → ℝ) := fun f x =>
        let F := Ω.filter (fun y => ∀ i : Fin r,
          y ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ +
            y ⟨Nat.mod (2 * i.1 + 2) (2 * r), Nat.mod_lt _ (by omega)⟩ =
          x ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ +
            x ⟨Nat.mod (2 * i.1 + 2) (2 * r), Nat.mod_lt _ (by omega)⟩)
        ((F.card : ℝ)⁻¹) * ∑ y ∈ F, f y
      ∀ f : (Fin (2 * r) → ℕ) → ℝ,
        (∀ S : ℕ, ∑ y ∈ Ω.filter (fun y => ∑ i : Fin (2 * r), y i = S), f y = 0) →
        ∑ x ∈ Ω, (P₁ (P₂ f) x) ^ 2 ≤ lam ^ 2 * ∑ x ∈ Ω, (f x) ^ 2) := by
  classical
  intro r hr
  let K := constC (2*r) * 8 + 1
  have hk : 0 < K := by unfold K constC; positivity
  refine ⟨Real.sqrt (K/(K+1)), Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1),one_pow]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  intro L hl hl'
  let U := Fintype.piFinset (fun i => range (L i))
  have hu : ∀ x, x ∈ U ↔ ∀ i, x i < L i := by simp [U,Fintype.mem_piFinset]
  dsimp only
  intro f hz
  let g := proj U (second r hr) f
  let h := proj U (first r) g
  change ∑ x ∈ U, h x ^ 2 ≤ Real.sqrt (K/(K+1)) ^ 2 * ∑ x ∈ U, f x ^ 2
  rw [Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have bound := natG hl hl' U hu f g h (adjeq hr U f) hz
  have id₁ : (∑ x ∈ U, (f x - g x)^2) + ∑ x ∈ U, g x ^ 2 =
      ∑ x ∈ U, f x ^ 2 := pyth U (second r hr) f
  have id₂ : (∑ x ∈ U, (g x - h x)^2) + ∑ x ∈ U, h x ^ 2 =
      ∑ x ∈ U, g x ^ 2 := pyth U (first r) g
  simp only [cost,sum_add_distrib] at bound
  have nn₁ : 0 ≤ ∑ x ∈ U, (f x - g x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have nn₂ : 0 ≤ ∑ x ∈ U, (g x - h x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold K
  linarith only [bound,nn₁,nn₂,id₁,id₂,
    congrArg (fun t : ℝ => constC (2*r)*8*t) id₁,
    congrArg (fun t : ℝ => constC (2*r)*8*t) id₂]
end SphMS

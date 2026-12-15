import Mathlib

namespace EdgeTransport
open Finset
variable {n : ℕ} (c : Fin n → ℕ)
def feasible : Set (Fin n → ℝ) := {v | ∃ q : Fin n → Fin n → ℝ,
   (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j = q j i) ∧
   (∀ i j, c i = c j → q i j = 0) ∧ ∀ i, ∑ j, q i j = v i}

lemma convexF : Convex ℝ (feasible c) := by
  rintro x ⟨p,hp,sp,zp,rp⟩ y ⟨q,hq,sq,zq,rq⟩ a b ha hb _
  refine ⟨fun i j => a*p i j+b*q i j,fun i j =>
    by have := hp i j; have := hq i j; dsimp only; positivity,?_,?_,?_⟩
  · intro i j
    dsimp only
    rw [sp i j,sq i j]
  · intro i j h
    simp [zp i j h,zq i j h]
  · intro i
    simp [sum_add_distrib,← mul_sum,rp,rq]

def e (i : Fin n) : Fin n → ℝ := fun j => if i=j then 1 else 0
def edges := Set.range (fun p : {p : Fin n × Fin n // c p.1 ≠ c p.2} => e p.val.1 + e p.val.2)
lemma inside : edges c ⊆ feasible c := by
  rintro _ ⟨⟨⟨i,j⟩,h⟩,rfl⟩
  change c i ≠ c j at h
  refine ⟨fun a b => e i a * e j b + e j a * e i b,?_,?_,?_,?_⟩
  · intro a b
    dsimp only [e]
    split_ifs <;> norm_num
  · intro a b
    ring
  · intro a b eq
    dsimp only [e]
    split_ifs <;> norm_num
    all_goals grind
  · intro a
    have g (u : Fin n) : ∑ v, e u v = 1 := by simp [e]
    simp [sum_add_distrib,← mul_sum,g]

lemma dual (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (mass : ∑ i, w i = 1)
    (cap : ∀ a, ∑ i ∈ univ.filter (fun i => c i = a), w i ≤ 1/2)
    (v : Fin n → ℝ) (h : ∀ i j, c i ≠ c j → 0 ≤ v i + v j) :
    0 ≤ ∑ i, w i * v i := by
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at mass
    norm_num at mass
  obtain ⟨i,_,mi⟩ := exists_min_image univ v ne
  by_cases hn : 0 ≤ v i
  · exact sum_nonneg (fun j hj => mul_nonneg (hw j).le (hn.trans (mi j hj)))
  let A := univ.filter (fun j => c j = c i)
  have le (j : Fin n) : (if c j = c i then w j * (2*v i) else 0) - w j * v i ≤ w j * v j := by
    split
    · have := mul_le_mul_of_nonneg_left (mi j (mem_univ _)) (hw j).le
      linarith
    · rename_i e
      have := mul_nonneg (hw j).le (h j i e)
      linarith
  have g := sum_le_sum (s:=univ) (fun j _ => le j)
  rw [sum_sub_distrib,← sum_filter,← sum_mul,← sum_mul,mass] at g
  nlinarith [mul_le_mul_of_nonpos_right (cap (c i)) (le_of_not_ge hn)]

lemma existence (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (mass : ∑ i, w i = 1)
    (cap : ∀ a, ∑ i ∈ univ.filter (fun i => c i = a), w i ≤ 1/2) :
    (fun i => 2*w i) ∈ feasible c := by
  apply convexHull_min (inside c) (convexF c)
  by_contra ht
  have fin : (edges c).Finite := Set.finite_range _
  obtain ⟨f,u,lt,gt⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (edges c)) (fin.isCompact_convexHull ℝ).isClosed ht
  have g := dual c w hw mass cap (fun i => 2*f (e i)-u) (by
    intro i j hij
    have mem : e i + e j ∈ edges c := ⟨⟨(i,j),hij⟩,rfl⟩
    have a := gt _ (subset_convexHull ℝ _ mem)
    rw [map_add] at a
    linarith)
  have eq : (fun i => 2*w i) = ∑ i, (2*w i) • e i := by
    funext j
    simp [e,mul_ite]
  rw [eq,map_sum] at lt
  simp only [map_smul,smul_eq_mul] at lt
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass] at g
  simp only [← mul_assoc,mul_comm _ (2:ℝ)] at g
  linarith

lemma bound (w : Fin n → ℝ) (mass : ∑ i, w i = 1)
    (h : (fun i => 2*w i) ∈ feasible c) (a : ℕ) :
    ∑ i ∈ univ.filter (fun i => c i = a), w i ≤ 1/2 := by
  obtain ⟨q,p,s,z,r⟩ := h
  let A := univ.filter (fun i => c i = a)
  let B := univ.filter (fun i => ¬ c i = a)
  have sub (i : Fin n) (hi : i ∈ A) : ∑ j, q i j = ∑ j ∈ B, q i j := by
    symm
    apply sum_subset (subset_univ _)
    intro j hj hj'
    apply z
    simp [B] at hj'
    exact (mem_filter.mp hi).2.trans hj'.symm
  have g : ∑ i ∈ A, 2*w i ≤ ∑ j ∈ B, 2*w j := by
    simp_rw [← r]
    rw [sum_congr (rfl : A = A) sub,sum_comm]
    apply sum_le_sum
    intro j hj
    simp_rw [fun i => s i j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => p j i)
  rw [← mul_sum,← mul_sum] at g
  have t : ∑ i ∈ A, w i + ∑ i ∈ B, w i = 1 :=
    (sum_filter_add_sum_filter_not univ (fun i => c i = a) w).trans mass
  change ∑ i ∈ A, w i ≤ 1/2
  linarith
end EdgeTransport


theorem Conjectures.Erdos.Oai14EdgeMass : (by
  classical
  exact
    ∀ (n : ℕ) (c : Fin n → ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    ((∃ q : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j = q j i) ∧
     (∀ i j, c i = c j → q i j = 0) ∧ (∀ i, (∑ j, q i j) = 2*w i)) ↔
     ∀ a : ℕ, (∑ i ∈ Finset.univ.filter (fun i => c i = a), w i) ≤ 1/2)) := by
  intro n c w hw mass
  exact ⟨EdgeTransport.bound c w mass, EdgeTransport.existence c w hw mass⟩

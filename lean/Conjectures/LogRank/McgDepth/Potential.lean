import Mathlib

/- Following McGuire TR26-370, Sections 2 and 3. We use deterministic
doubling weights for all ordered differences simultaneously. -/
namespace MCdepth
open Finset
abbrev B (n : ℕ) := Finset (Fin n)
variable {n : ℕ}

def pool (G : Finset (B n)) : ℕ → Finset (B n)
  | 0 => G
  | k+1 => pool G k ∪ ((pool G k ×ˢ G).image fun p => p.1 \ p.2)

theorem poolMono (G : Finset (B n)) : Monotone (pool G) :=
  monotone_nat_of_le_succ fun k => by rw [pool]; exact subset_union_left

theorem poolCard (G : Finset (B n)) (k : ℕ) :
    (pool G k).card ≤ G.card * (G.card+1)^k := by
  induction k with
  | zero => simp [pool]
  | succ k ih =>
    rw [pool, pow_succ, ← mul_assoc]
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_left card_image_le _).trans ?_
    rw [card_product]
    exact (show _ = (pool G k).card * (G.card+1) by ring).trans_le (Nat.mul_le_mul_right _ ih)

def residual (G : Finset (B n)) (Y : B n) (k : ℕ) (D : B n) :=
  D.Nonempty ∧ ∃ S ∈ pool G k, D = S \ Y

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
open scoped Classical
theorem chooseLight (A : J → B n) (R : I → B n) (c : I → ℕ) (b : ℕ)
    (light : ∀ i, b * (univ.filter fun j => R i ⊆ A j).card ≤ Fintype.card J) :
    ∃ j, b * (∑ i, if R i ⊆ A j then 2^(c i) else 0) ≤ ∑ i, 2^(c i) := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum] at hh
  rw [sum_comm, mul_sum, mul_sum] at hh
  apply (not_le.mpr hh)
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (light i)

def freq (A : J → B n) (w : J → ℕ) (x : Fin n) :=
  ∑ j, if x ∈ A j then w j else 0

theorem evolve (G : Finset (B n)) (Y : B n) (A : J → B n)
    (ha : ∀ j, ∃ S ∈ G, A j = S \ Y) (b K : ℕ)
    (light : ∀ D, residual G Y K D →
      2*b * (univ.filter fun j => D ⊆ A j).card ≤ Fintype.card J)
    (m t : ℕ) (ht : t ≤ b) (hk : 1 + m*b + t ≤ K)
    (R : I → B n) (hr : ∀ i, residual G Y 1 (R i)) :
    ∃ (D : I → B n) (c : I → ℕ) (w : J → ℕ),
      (∀ i, residual G Y (1 + m*b + t) (D i) ∧ D i ⊆ R i ∧
        ∀ x ∈ D i, freq A w x ≤ c i) ∧
      (∑ j, w j) = m*b+t ∧
      (2*b-t) * (∑ i, 2^(c i)) ≤ 2*b * (2^m * Fintype.card I) := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m outer =>
    induction t with
    | zero =>
      cases m with
      | zero =>
        refine ⟨R,fun _ => 0,fun _ => 0,?_,by simp,by simp⟩
        intro i
        simpa [freq] using hr i
      | succ m =>
        rw [Nat.succ_mul] at hk ⊢
        obtain ⟨D,c,w,H,E,L⟩ := outer m (by omega) b le_rfl (by omega)
        refine ⟨D,c,w,?_,by simpa using E,?_⟩
        · simpa [add_assoc] using H
        · rw [show 2*b-b=b by omega] at L
          rw [Nat.sub_zero, pow_succ]
          nlinarith [Nat.mul_le_mul_left 2 L]
    | succ t ih =>
      obtain ⟨D,c,w,H,E,L⟩ := ih (by omega) (by omega)
      obtain ⟨j,hj⟩ := chooseLight A D c (2*b) (fun i => light _
        ⟨(H i).1.1,by
          obtain ⟨S,hS,e⟩ := (H i).1.2
          exact ⟨S,poolMono G (by omega : 1+m*b+t ≤ K) hS,e⟩⟩)
      let D' (i : I) := if D i ⊆ A j then D i else D i \ A j
      let c' (i : I) := if D i ⊆ A j then c i+1 else c i
      let w' (l : J) := w l + if l = j then 1 else 0
      have fw (x : Fin n) : freq A w' x = freq A w x + if x ∈ A j then 1 else 0 := by
        unfold freq w'
        have ee (l : J) : (if x ∈ A l then w l + (if l = j then 1 else 0) else 0) =
            (if x ∈ A l then w l else 0) + if l = j then (if x ∈ A j then 1 else 0) else 0 := by
          by_cases h : l = j
          · subst l; split_ifs <;> omega
          · simp [h]
        simp_rw [ee]
        rw [sum_add_distrib]
        simp
      refine ⟨D',c',w',?_,by simp [w',sum_add_distrib,E,add_assoc],?_⟩
      · intro i
        obtain ⟨⟨hne,S,hS,e⟩,hsub,hfreq⟩ := H i
        obtain ⟨T,hT,et⟩ := ha j
        dsimp [D',c']
        split_ifs with h
        · refine ⟨⟨hne,S,poolMono G (by omega : 1+m*b+t ≤ 1+m*b+(t+1)) hS,e⟩,hsub,?_⟩
          intro x hx
          rw [fw,if_pos (h hx)]
          exact Nat.succ_le_succ (hfreq x hx)
        · refine ⟨⟨sdiff_nonempty.mpr h,S \ T,?_,?_⟩,sdiff_subset.trans hsub,?_⟩
          · rw [← add_assoc,pool]
            exact mem_union_right _ (mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hS,hT⟩,rfl⟩)
          · rw [e,et];ext; simp;tauto
          · intro x hx
            rw [fw, if_neg (mem_sdiff.mp hx).2, add_zero]
            exact hfreq x (mem_sdiff.mp hx).1
      · have hc : (∑ i, 2^(c' i)) = (∑ i, 2^(c i)) +
            (∑ i, if D i ⊆ A j then 2^(c i) else 0) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          dsimp [c'];split <;> simp [pow_succ] <;> omega
        rw [hc,mul_add]
        have h1 := Nat.mul_le_mul_right (∑ i, if D i ⊆ A j then 2^(c i) else 0)
          (Nat.sub_le (2*b) (t+1))
        have h2 : 2*b-t = 2*b-(t+1)+1 := by omega
        rw [h2, add_mul,one_mul] at L
        exact (Nat.add_le_add_left (h1.trans hj) _).trans L

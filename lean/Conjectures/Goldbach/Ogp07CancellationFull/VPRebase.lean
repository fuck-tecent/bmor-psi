import Conjectures.Goldbach.Ogp07CancellationFull.VPCube

noncomputable section
open Finset
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

variable {k : ℕ}
abbrev Family (k : ℕ) := Fin (k+1) → Polynomial ℤ
def degreeMax (P : Family k) := univ.sup fun i => (P i).natDegree
def scaleK (P : Family k) (d : ℕ) : ℕ :=
  16 + 2 * ∑ i, ∑ a ∈ range (d+1), ((P i).coeff a).natAbs
def shifted (P : Family k) (σ : Equiv.Perm (Fin (k+1))) : Family k :=
  fun i => P (σ i) - P (σ 0)
def lengthAt (N X : ℕ) (i : Fin (k+1)) := if i = 0 then N else X
def arg (P : Family k) (z : ℕ × ℕ) (i : Fin (k+1)) : ℤ :=
  (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
def area (P : Family k) (N Y : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 Y).filter fun z => ∀ i, 0 < arg P z i
def amount (P : Family k) (N Y : ℕ) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ) : ℂ :=
  ∑ z ∈ area P N Y, w z.2 * ∏ i, f i (arg P z i).toNat

lemma upper_arg {P : Family k} (hP : P 0 = 0) {N Y d : ℕ}
    (hd : degreeMax P = d) (hy : Y^d ≤ N)
    {z : ℕ × ℕ} (hz : z ∈ area P N Y) (i : Fin (k+1)) :
    arg P z i ≤ (lengthAt N (scaleK P d * N) i : ℤ) := by
  have hl := mem_product.mp (mem_filter.mp hz).1
  have hn := (mem_Icc.mp hl.1).2
  have ht := mem_Icc.mp hl.2
  by_cases hi : i = 0
  · simpa [arg,hi,hP,lengthAt] using hn
  have hi' : (P i).natDegree ≤ d := hd ▸ le_sup (f := fun j => (P j).natDegree) (mem_univ i)
  let A := fun j => ∑ a ∈ range (d+1), ((P j).coeff a).natAbs
  have hA : 1 + A i ≤ scaleK P d := by
    have hiA : A i ≤ ∑ j, A j := single_le_sum (f := A) (fun j _ => Nat.zero_le _) (mem_univ i)
    change 1 + A i ≤ 16 + 2 * ∑ j, A j
    omega
  have hev : (P i).eval (z.2:ℤ) ≤ (A i : ℤ) * N := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hi')]
    unfold A
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have h₁ : z.2 ^ a ≤ N :=
      (Nat.pow_le_pow_right ht.1 (Nat.le_of_lt_succ (mem_range.mp ha))).trans
        ((Nat.pow_le_pow_left ht.2 _).trans hy)
    exact mul_le_mul Int.le_natAbs (by exact_mod_cast h₁) (by positivity) (by positivity)
  rw [lengthAt, ite_eq_right hi]
  unfold arg
  calc
    _ ≤ (N:ℤ) + (A i : ℤ)*N := add_le_add (by exact_mod_cast hn) hev
    _ = (((1 + A i)*N:ℕ):ℤ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right N hA

lemma amounts_eq {P : Family k} (hP : P 0 = 0) {N Y d : ℕ}
    (hd : degreeMax P = d) (hy : Y^d ≤ N)
    (σ : Equiv.Perm (Fin (k+1))) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ) :
    let X := scaleK P d * N
    amount P N Y f w = ∑ y ∈ Icc (1:ℤ) Y, w y.toNat *
      ∑ x ∈ Icc (1:ℤ) X, ∏ i, cut (lengthAt N X (σ i)) (f (σ i))
        (x + (shifted P σ i).eval y) := by
  intro X
  let T := Icc (1:ℤ) Y ×ˢ Icc (1:ℤ) X
  let G := fun z : ℤ × ℤ => w z.1.toNat * ∏ i, cut (lengthAt N X (σ i)) (f (σ i))
    (z.2 + (shifted P σ i).eval z.1)
  suffices amount P N Y f w = ∑ z ∈ T, G z by
    rw [this]
    simp only [T,G,sum_product,mul_sum]
  let φ := fun z : ℕ × ℕ => ((z.2 : ℤ), arg P z (σ 0))
  have eq (z) (hz : z ∈ area P N Y) :
      w z.2 * ∏ i, f i (arg P z i).toNat = G (φ z) := by
    unfold G φ
    simp only [Int.toNat_natCast]
    rw [← Equiv.prod_comp σ (fun i => f i (arg P z i).toNat)]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have he : arg P z (σ 0) + (shifted P σ i).eval (z.2:ℤ) = arg P z (σ i) := by
      simp [arg,shifted,Polynomial.eval_sub] <;> ring
    rw [he,cut,ite_eq_left ⟨(mem_filter.mp hz).2 _,upper_arg hP hd hy hz _⟩]
  unfold amount
  refine sum_bij_ne_zero (fun z _ _ => φ z) ?_ ?_ ?_ (fun z hz _ => eq z hz)
  · intro z hz _
    have hzy := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2
    have hu := upper_arg hP hd hy hz (σ 0)
    have hp := (mem_filter.mp hz).2 (σ 0)
    have hk : 1 ≤ scaleK P d := by unfold scaleK; omega
    have hnx : N ≤ X := Nat.le_mul_of_pos_left N hk
    unfold lengthAt at hu
    apply mem_product.mpr
    change (z.2:ℤ) ∈ Icc (1:ℤ) Y ∧ arg P z (σ 0) ∈ Icc (1:ℤ) X
    rw [mem_Icc,mem_Icc]
    unfold X at *
    split_ifs at hu <;> omega
  · intro a _ _ b _ _ he
    simp only [φ,arg,Prod.mk.injEq,Int.ofNat_inj] at he
    have e := he.2
    rw [he.1] at e
    exact Prod.ext (Int.ofNat_inj.mp (add_right_cancel e)) he.1
  · rintro ⟨y,x⟩ hxy hne
    have hyv := mem_Icc.mp (mem_product.mp hxy).1
    let n := x - (P (σ 0)).eval y
    have hg (j) : 1 ≤ n + (P j).eval y ∧ n + (P j).eval y ≤ lengthAt N X j := by
      obtain ⟨i,rfl⟩ := σ.surjective j
      by_contra h
      apply hne
      unfold G
      refine mul_eq_zero_of_right _ ?_
      apply prod_eq_zero (mem_univ i)
      have h' : x + (shifted P σ i).eval y = n + (P (σ i)).eval y := by
        simp [n,shifted,Polynomial.eval_sub]; ring
      change cut _ _ (x + (shifted P σ i).eval y) = _
      rw [h',cut,ite_eq_right h]
    have hn := hg 0
    simp only [hP,Polynomial.eval_zero,add_zero,lengthAt,ite_true] at hn
    have hn' : (n.toNat : ℤ) = n := by omega
    have hy' : (y.toNat : ℤ) = y := by omega
    let z := (n.toNat,y.toNat)
    have hz : z ∈ area P N Y := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,?_⟩
      · dsimp [z]; omega
      · dsimp [z]; omega
      · intro i
        simp only [arg,z,hn',hy']
        exact (hg i).1
    have hφ : φ z = (y,x) := by
      simp only [φ,z,arg,hy',hn']
      simp [n]
    exact ⟨z,hz,by rw [eq _ hz,hφ]; exact hne,hφ⟩

end Conjectures.Goldbach.Ogp07.Peluse.Varied

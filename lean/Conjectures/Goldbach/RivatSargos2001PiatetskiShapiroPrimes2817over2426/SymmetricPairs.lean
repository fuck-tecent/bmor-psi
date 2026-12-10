import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DerivativeRectangles

/-! Exact integer parametrization of the pairs in the square of a short sum. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add eK_norm)
noncomputable section
open scoped Classical

def pairLast (R s : ℕ) : ℕ := min (s/2) (R-(s/2+(Nat.mod s 2)))

def pairIndices (s k : ℕ) : ℕ × ℕ := (s/2+(Nat.mod s 2)+k,s/2-k)

def blockPairs (R s : ℕ) : Finset (ℕ × ℕ) :=
  ((range (R+1)) ×ˢ (range (R+1))).filter (fun p => p.1+p.2=s)

private theorem pair_param (R s : ℕ) (hs : s ≤ 2*R) :
    (range (pairLast R s+1)).image (pairIndices s) =
      (blockPairs R s).filter (fun p => p.2 ≤ p.1) := by
  have hParity : Nat.mod s 2 + 2*(s/2)=s := Nat.mod_add_div s 2
  ext ⟨u,v⟩
  simp only [mem_image,mem_range,mem_filter,blockPairs,mem_product,Prod.mk.injEq,pairIndices,pairLast]
  constructor
  · rintro ⟨k,hk,rfl,rfl⟩
    omega
  · rintro ⟨⟨⟨hu,hv⟩,he⟩,hle⟩
    exact ⟨s/2-v,by omega,by omega,by omega⟩

private theorem pair_orientation (R s : ℕ) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, w p.swap=w p) (hunit : ∀ p, ‖w p‖ ≤ 1) :
    ‖∑ p ∈ blockPairs R s, w p‖ ≤
      2*‖∑ p ∈ (blockPairs R s).filter (fun p => p.2 ≤ p.1), w p‖+1 := by
  let P := blockPairs R s
  let A := P.filter (fun p => p.2 ≤ p.1)
  let B := P.filter (fun p => p.1 ≤ p.2)
  have hUnion : A ∪ B=P := by
    ext p
    simp only [A,B,mem_union,mem_filter]
    by_cases hp : p ∈ P
    · simp [hp,le_total]
    · simp [hp]
  have hSwap : A.image Prod.swap=B := by
    ext ⟨u,v⟩
    simp only [A,B,P,blockPairs,mem_image,mem_filter,mem_product,mem_range]
    constructor
    · rintro ⟨⟨a,b⟩,hab,e⟩
      cases e
      dsimp only [Prod.swap] at *
      omega
    · intro h
      exact ⟨(v,u),by dsimp only; omega,rfl⟩
  have hSum : (∑ p ∈ B,w p)=∑ p ∈ A,w p := by
    rw [←hSwap,sum_image (fun p _ q _ h => Prod.swap_injective h)]
    exact sum_congr rfl (fun p _ => hw p)
  have hcard : (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
    simp only [mem_inter,mem_filter,A,B,P,blockPairs,mem_product,mem_range] at hab hcd
    apply Prod.ext <;> dsimp only <;> omega
  have hDiag : ‖∑ p ∈ A ∩ B,w p‖ ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ A ∩ B, ‖w p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ A ∩ B, (1:ℝ) := sum_le_sum (fun p _ => hunit p)
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hcard
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  rw [hUnion,hSum] at h
  have he : ∑ p ∈ P,w p=(∑ p ∈ A,w p)+(∑ p ∈ A,w p)-(∑ p ∈ A ∩ B,w p) := by rw [←h]; abel
  rw [show blockPairs R s=P from rfl,he]
  have htri := (norm_sub_le ((∑ p ∈ A,w p)+(∑ p ∈ A,w p)) (∑ p ∈ A ∩ B,w p)).trans
    (add_le_add (norm_add_le _ _) hDiag)
  simpa only [two_mul,A] using htri

/-- Each genuine ordered pair row of a progression of step two is controlled
by a single symmetric Taylor sum. Odd and even centre indices select the two
integer shift progressions, and the possible diagonal costs at most one. -/
theorem integer_block_pair_row (f : ℕ → ℝ → ℝ) (a : ℤ) (R s : ℕ) (hs : s ≤ 2*R) :
    ‖∑ p ∈ blockPairs R s,
      eK (f 0 ((a:ℝ)+2*p.1))*eK (f 0 ((a:ℝ)+2*p.2))‖ ≤
        2*‖∑ j ∈ range (pairLast R s+1),
          eK (f 0 ((a:ℝ)+s+(2*j+(Nat.mod s 2):ℕ))+f 0 ((a:ℝ)+s-(2*j+(Nat.mod s 2):ℕ)))‖+1 := by
  have hParity : Nat.mod s 2 + 2*(s/2)=s := Nat.mod_add_div s 2
  let w := fun p : ℕ × ℕ => eK (f 0 ((a:ℝ)+2*p.1))*eK (f 0 ((a:ℝ)+2*p.2))
  have hh := pair_orientation R s w (fun p => mul_comm _ _)
    (fun p => by simp only [w,norm_mul,eK_norm,mul_one,le_refl])
  rw [←pair_param R s hs,sum_image (fun i _ j _ he => by
    have h := congrArg Prod.fst he
    dsimp [pairIndices] at h
    omega)] at hh
  refine hh.trans_eq ?_
  congr 3
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h1 : s/2+(Nat.mod s 2)+j+s/2+(Nat.mod s 2)+j=s+(2*j+(Nat.mod s 2)) := by omega
  have h2 : (s/2-j)+(s/2-j)+(2*j+(Nat.mod s 2))=s := by dsimp [pairLast] at hj'; omega
  have hR1 : (2:ℝ)*((s/2+(Nat.mod s 2)+j:ℕ):ℝ) = (s:ℝ)+(2*j+(Nat.mod s 2):ℕ) := by
    have he := congrArg ((↑) : ℕ → ℝ) h1
    push_cast at he ⊢
    linarith only [he]
  have hR2 : (2:ℝ)*((s/2-j:ℕ):ℝ) = (s:ℝ)-(2*j+(Nat.mod s 2):ℕ) := by
    have he := congrArg ((↑) : ℕ → ℝ) h2
    push_cast at he ⊢
    linarith only [he]
  dsimp only [w,pairIndices]
  rw [←eK_add]
  rw [hR1,hR2,add_assoc,add_sub_assoc]

/-- The actual square of the short sum is controlled by the absolute values of
its symmetric Taylor rows at all integer centres of the block. -/
theorem integer_block_square (f : ℕ → ℝ → ℝ) (a : ℤ) (R : ℕ) :
    ‖∑ n ∈ range (R+1), eK (f 0 ((a:ℝ)+2*n))‖^2 ≤
      ∑ s ∈ range (2*R+1), (2*‖∑ j ∈ range (pairLast R s+1),
        eK (f 0 ((a:ℝ)+s+(2*j+(Nat.mod s 2):ℕ))+f 0 ((a:ℝ)+s-(2*j+(Nat.mod s 2):ℕ)))‖+1) := by
  let z := fun n : ℕ => eK (f 0 ((a:ℝ)+2*n))
  let W := fun p : ℕ × ℕ => z p.1*z p.2
  let S := range (R+1)
  have hh : (∑ n ∈ S,z n)^2 = ∑ p ∈ S ×ˢ S,W p := by
    simp only [W,pow_two,sum_product,sum_mul_sum]
  have hm (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : p.1+p.2 ∈ range (2*R+1) := by
    have h := mem_product.mp hp
    have h₁ := mem_range.mp h.1
    have h₂ := mem_range.mp h.2
    apply mem_range.mpr
    omega
  rw [← norm_pow,show (∑ n ∈ range (R+1),eK (f 0 ((a:ℝ)+2*n)))^2=∑ p ∈ S ×ˢ S,W p from hh,
    ← sum_fiberwise_of_maps_to hm W]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun s hs => integer_block_pair_row f a R s (by have := mem_range.mp hs; omega)))

def blockCentres (a : ℤ) (R : ℕ) : Finset ℤ :=
  (range (2*R+1)).image (fun s : ℕ => a+s)

private theorem validLast (R s : ℕ) (hs : s ≤ 2*R) :
    pairLast R s+1 ≤ R+1 ∧ 2*pairLast R s+1 ≤ R+1 := by
  have hParity : Nat.mod s 2 + 2*(s/2)=s := Nat.mod_add_div s 2
  dsimp only [pairLast]
  omega

/-- Squaring all genuine short sums over disjoint blocks reduces them to the
two fixed shift sequences, with one allowed end depending on each integer centre. -/
theorem blocks_square_to_rows {ι : Type*} (J : Finset ι) (a : ι → ℤ) (R : ι → ℕ)
    (hd : (↑J : Set ι).PairwiseDisjoint (fun i => blockCentres (a i) (R i)))
    (f : ℕ → ℝ → ℝ) :
    let rows := J.biUnion (fun i => blockCentres (a i) (R i))
    ∃ l : ℤ → ℕ,
      (∀ i ∈ J, ∀ s ≤ 2*R i, l (a i+s)=pairLast (R i) s) ∧
      ‖∑ i ∈ J, ∑ n ∈ range (R i+1), eK (f 0 ((a i:ℝ)+2*n))‖^2 ≤
        (J.card:ℝ)*(2*(∑ m ∈ rows,symmetricRowNorm f (fun j => 2*j) l m)+
          2*(∑ m ∈ rows,symmetricRowNorm f (fun j => 2*j+1) l m)+(rows.card:ℝ)) := by
  classical
  let rows := J.biUnion (fun i => blockCentres (a i) (R i))
  let hits := fun m : ℤ => ∃ i ∈ J, m ∈ blockCentres (a i) (R i)
  let l := fun m : ℤ => if h : hits m then pairLast (R h.choose) (m-a h.choose).toNat else 0
  have hl (i : ι) (hi : i ∈ J) (s : ℕ) (hs : s ≤ 2*R i) : l (a i+s)=pairLast (R i) s := by
    have hm : a i+s ∈ blockCentres (a i) (R i) :=
      mem_image.mpr ⟨s,mem_range.mpr (by omega),rfl⟩
    have h : hits (a i+s) := ⟨i,hi,hm⟩
    obtain ⟨hj,hjm⟩ := h.choose_spec
    have he : h.choose = i := Finset.pairwiseDisjoint_iff.mp hd hj hi
      ⟨_,mem_inter.mpr ⟨hjm,hm⟩⟩
    simp [l,h,he]
  refine ⟨l,hl,?_⟩
  let F := fun m : ℤ => 2*symmetricRowNorm f (fun j => 2*j) l m+
    2*symmetricRowNorm f (fun j => 2*j+1) l m+1
  let W := fun i => ∑ n ∈ range (R i+1),eK (f 0 ((a i:ℝ)+2*n))
  have hrow (i : ι) (hi : i ∈ J) : ‖W i‖^2 ≤ ∑ m ∈ blockCentres (a i) (R i), F m := by
    rw [blockCentres,sum_image (fun u _ v _ h => by omega)]
    apply (integer_block_square f (a i) (R i)).trans
    apply sum_le_sum
    intro s hs
    have hParity : Nat.mod s 2 + 2*(s/2)=s := Nat.mod_add_div s 2
    have hs' : s ≤ 2*R i := by have := mem_range.mp hs; omega
    dsimp only [F,symmetricRowNorm]
    rw [hl i hi s hs']
    push_cast
    rcases (show (Nat.mod s 2)=0 ∨ (Nat.mod s 2)=1 by omega) with he | he
    · simp only [he,Nat.cast_zero,add_zero]
      linarith only [norm_nonneg (∑ j ∈ range (pairLast (R i) s+1),
        eK (f 0 ((a i:ℝ)+s+(2*(j:ℝ)+1))+f 0 ((a i:ℝ)+s-(2*(j:ℝ)+1))))]
    · simp only [he,Nat.cast_one]
      linarith only [norm_nonneg (∑ j ∈ range (pairLast (R i) s+1),
        eK (f 0 ((a i:ℝ)+s+2*(j:ℝ))+f 0 ((a i:ℝ)+s-2*(j:ℝ))))]
  have hsum : ‖∑ i ∈ J,W i‖^2 ≤ (J.card:ℝ)*∑ m ∈ rows,F m := by
    calc
      _ ≤ (∑ i ∈ J,‖W i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J W) 2
      _ ≤ (J.card:ℝ)*∑ i ∈ J, ‖W i‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        rw [show rows=J.biUnion (fun i => blockCentres (a i) (R i)) from rfl,sum_biUnion hd]
        exact mul_le_mul_of_nonneg_left (sum_le_sum hrow) (Nat.cast_nonneg _)
  simpa only [F,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] using hsum


end
end RivatSargos2001
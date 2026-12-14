import Mathlib
namespace Sphere
open Finset Real
noncomputable section

abbrev F := Finset ℕ
abbrev spots (n : ℕ) := Icc 1 n
abbrev layer (n k : ℕ) := (spots n).powersetCard k
abbrev radius (n k : ℕ) : ℕ := min k (n-k)
lemma spots_card (n : ℕ) : (spots n).card = n := by simp [spots]
lemma layer_card (n k : ℕ) : (layer n k).card = n.choose k := by simp [layer]
lemma spots_mono {n h : ℕ} (hn : n ≤ h) : spots n ⊆ spots h :=
  Icc_subset_Icc_right hn

lemma sum_draw (s : F) (k : ℕ) (f : F → ℝ) :
    ∑ A ∈ s.powersetCard k, ∑ j ∈ s \ A, f (insert j A) =
      ((k:ℝ)+1) * ∑ B ∈ s.powersetCard (k+1), f B := by
  have hi : ((k:ℝ)+1) * ∑ B ∈ s.powersetCard (k+1), f B =
      ∑ B ∈ s.powersetCard (k+1), ∑ _ ∈ B, f B := by
    rw [mul_sum]
    exact sum_congr rfl fun B hB => by simp [(mem_powersetCard.mp hB).2]
  rw [hi,sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
    (fun b _ => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨A,j⟩ ha
    obtain ⟨⟨hs,hc⟩,hj,hj'⟩ := (show (A ⊆ s ∧ A.card = k) ∧ j ∈ s ∧ j ∉ A by
      simpa only [mem_sigma,mem_powersetCard,mem_sdiff] using ha)
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hj hs,
      by rw [card_insert_of_notMem hj',hc]⟩,mem_insert_self ..⟩
  · rintro ⟨B,j⟩ hb
    obtain ⟨hm,hj⟩ := mem_sigma.mp hb
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hs,
      by rw [card_erase_of_mem hj,hc]; rfl⟩,mem_sdiff.mpr ⟨hs hj,by simp⟩⟩
  · rintro ⟨A,j⟩ ha
    simp only [mem_sigma,mem_sdiff] at ha
    simp [ha.2.2]
  · rintro ⟨B,j⟩ hb
    simp only [mem_sigma] at hb
    simp [hb.2]

lemma draw_le (s : F) (k : ℕ) (f : F → ℝ) (K : ℝ)
    (h : ∀ A ∈ s.powersetCard k, ∑ j ∈ s \ A, f (insert j A) ≤
        ((s \ A).card:ℝ)*K) :
    ∑ B ∈ s.powersetCard (k+1), f B ≤ ((s.powersetCard (k+1)).card:ℝ)*K := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  have q := sum_le_sum
    (s:=s.powersetCard k) (f:=fun A => ∑ j ∈ s \ A, f (insert j A))
    (g:=fun A => ∑ _ ∈ s \ A, K) (fun A ha => by simpa using h A ha)
  rw [sum_draw, sum_draw s k (fun _ => K),sum_const,nsmul_eq_mul] at q
  exact q

lemma comp_mem {s A : F} {k : ℕ} (ha : A ∈ s.powersetCard k) :
    s \ A ∈ s.powersetCard (s.card-k) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc]⟩

lemma sum_compl (s : F) (k : ℕ) (hk : k ≤ s.card) (f : F → ℝ) :
    ∑ A ∈ s.powersetCard k, f (s \ A) =
      ∑ A ∈ s.powersetCard (s.card-k), f A := by
  refine sum_bij' (fun a _ => s \ a) (fun a _ => s \ a) (fun a ha => comp_mem ha)
    (fun a ha => by simpa only [Nat.sub_sub_self hk] using comp_mem ha)
    (fun a ha => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1)
    (fun a ha => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1) (fun _ _ => rfl)

def high (s l : F) (k : ℕ) := (s \ l).powerset.filter fun B => B.card ≤ k

lemma split_sum (s l : F) (hl : l ⊆ s) (k : ℕ) (f : F → ℝ) :
    ∑ A ∈ s.powersetCard k, f A =
      ∑ B ∈ high s l k, ∑ A ∈ l.powersetCard (k-B.card), f (B ∪ A) := by
  rw [sum_sigma']
  have hdis (B : F) (hb : B ⊆ s \ l) (A : F) (ha : A ⊆ l) : Disjoint B A :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb hx)).2 (ha hy)
  refine sum_bij' (fun A _ => ⟨A \ l,A ∩ l⟩) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    have hq := card_sdiff_add_card_inter A l
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hs Subset.rfl),
      by dsimp; omega⟩, mem_powersetCard.mpr ⟨inter_subset_right,by dsimp; omega⟩⟩
  · rintro ⟨B,A⟩ hp
    simp only [mem_sigma,high,mem_filter,mem_powerset,mem_powersetCard] at hp
    obtain ⟨⟨hb,hc⟩,ha,hd⟩ := hp
    exact mem_powersetCard.mpr ⟨union_subset (hb.trans sdiff_subset) (ha.trans hl),
      by rw [card_union_of_disjoint (hdis B hb A ha)]; omega⟩
  · exact fun a _ => sdiff_union_inter .. 
  · rintro ⟨B,A⟩ hp
    simp only [mem_sigma,high,mem_filter,mem_powerset,mem_powersetCard] at hp
    have h1 : (B ∪ A) \ l = B := by
      ext i
      simp only [mem_sdiff,mem_union]
      have Hb := fun hi : i ∈ B => (mem_sdiff.mp (hp.1.1 hi)).2
      have := fun hi : i ∈ A => hp.2.1 hi
      tauto
    have h2 : (B ∪ A) ∩ l = A := by
      ext i
      simp only [mem_inter,mem_union]
      have Hb := fun hi : i ∈ B => (mem_sdiff.mp (hp.1.1 hi)).2
      have := fun hi : i ∈ A => hp.2.1 hi
      tauto
    simp only [h1,h2]
  · intro a _
    simp only [sdiff_union_inter]
end
end Sphere

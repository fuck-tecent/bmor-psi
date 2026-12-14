import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleTriplePatterns

namespace RectangleControlCrop
open Finset

def box (B : Finset ℤ) (K j : ℤ) : Finset ℤ :=
  B.filter (fun b => b / K = j)

def witnesses (A B : Finset ℤ) (s : ℤ) : Finset ℤ :=
  B.filter (fun b => s-b∈A)

def moment (A B S : Finset ℤ) : ℕ := ∑ s∈S, ((witnesses A B s).card)^3

theorem close_boxes {K x y : ℤ} (hK : 0<K) (hxy : y-x<K) :
    y/K≤x/K+1 := by
  have hx := Int.emod_add_mul_ediv x K
  have hy := Int.emod_add_mul_ediv y K
  have hr₁ := Int.emod_lt_of_pos x hK
  have hr₂ := Int.emod_nonneg y hK.ne'
  by_contra! hq
  have hg : 2 ≤ y/K-x/K := by omega
  have hp := mul_le_mul_of_nonneg_left hg hK.le
  have hh : K*(y/K-x/K)=y-x+x % K-y % K := by linear_combination hy-hx
  rw [hh] at hp
  linarith

theorem box_width {K j : ℤ} (B : Finset ℤ) (hK : 0<K) :
    ∀ x ∈ box B K j, ∀ y ∈ box B K j, y-x<K := by
  intro x hx y hy
  have hX := Int.emod_add_mul_ediv x K
  have hY := Int.emod_add_mul_ediv y K
  rw [(Finset.mem_filter.mp hx).2] at hX
  rw [(Finset.mem_filter.mp hy).2] at hY
  have hr₁ := Int.emod_lt_of_pos y hK
  have hr₂ := Int.emod_nonneg x hK.ne'
  linarith

theorem box_card_restrict (A B : Finset ℤ) (K j s : ℤ) :
    ((witnesses A B s).filter (fun b => b/K=j)).card =
      (witnesses A (box B K j) s).card := by
  congr 1
  ext b
  simp [box,witnesses,and_left_comm,and_comm]

theorem sum_box_cards (B : Finset ℤ) (K : ℤ) :
    (∑ j∈ B.image (fun b => b/K), (box B K j).card) = B.card := by
  have h := Finset.sum_fiberwise_of_maps_to
    (fun b hb => Finset.mem_image.mpr ⟨b,hb,rfl⟩ :
      ∀ b∈B, b/K ∈ B.image (fun b => b/K)) (fun _ => (1:ℕ))
  simpa [box] using h

theorem active_box_bound (A B : Finset ℤ) (K s : ℤ) (hK : 0<K)
    (hwidth : ∀ x∈A, ∀ y∈A, y-x<K) :
    (((B.image (fun b => b/K)).filter
      (fun j => (witnesses A (box B K j) s).Nonempty)).card) ≤ 2 := by
  classical
  let J := (B.image (fun b => b/K)).filter (fun j => (witnesses A (box B K j) s).Nonempty)
  change J.card≤2
  by_cases he : J.Nonempty
  · let a := J.min' he
    have ha : a∈J := Finset.min'_mem _ _
    have near : ∀ j∈J, j≤a+1 := by
      intro j hj
      obtain ⟨b,hb⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨hb,hbA⟩ := Finset.mem_filter.mp hb
      obtain ⟨hc,hcA⟩ := Finset.mem_filter.mp hc
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := (Finset.mem_filter.mp hc).2
      have hh : c-b<K := by
        have hh := hwidth (s-c) hcA (s-b) hbA
        omega
      have r := close_boxes hK hh
      rwa [h1,h2] at r
    have hc : J⊆{a,a+1} := by
      intro j hj
      have hmin := Finset.min'_le J j hj
      have hmax := near j hj
      change a≤j at hmin
      have hj' : j=a ∨ j=a+1 := by omega
      simpa using hj'
    have hh := Finset.card_le_card hc
    exact hh.trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem local_cubic (A B : Finset ℤ) (K s : ℤ) (hK : 0<K)
    (hwidth : ∀ x∈A,∀ y∈A,y-x<K) :
    ((witnesses A B s).card)^3 ≤
      4*∑ j∈B.image (fun b => b/K), ((witnesses A (box B K j) s).card)^3 := by
  classical
  let J := B.image (fun b => b/K)
  let q (j : ℤ) := (witnesses A (box B K j) s).card
  let H := J.filter (fun j => (witnesses A (box B K j) s).Nonempty)
  have hcards : (witnesses A B s).card = ∑ j∈J,q j := by
    have h := Finset.sum_fiberwise_of_maps_to
      (fun b hb => Finset.mem_image.mpr ⟨b,(Finset.mem_filter.mp hb).1,rfl⟩ :
        ∀ b∈witnesses A B s,b/K∈J) (fun _ => (1:ℕ))
    simpa [q,box_card_restrict] using h.symm
  have hH : H.card≤2 := active_box_bound A B K s hK hwidth
  have zer (j : ℤ) (hj : j∈J) (hn : j∉H) : q j=0 := by
    have he : ¬(witnesses A (box B K j) s).Nonempty := fun e => hn (Finset.mem_filter.mpr ⟨hj,e⟩)
    simp [q,Finset.not_nonempty_iff_eq_empty.mp he]
  have he : (∑ j∈H,q j)=∑ j∈J,q j :=
    Finset.sum_subset (Finset.filter_subset _ _) zer
  have he3 : (∑ j∈H,(q j)^3)=∑ j∈J,(q j)^3 :=
    Finset.sum_subset (Finset.filter_subset _ _) (by intro j hj hn; simp [zer j hj hn])
  have h0 := RectangleTriplePatterns.sum_cubes_dominate H (fun j => (q j:ℝ)) (by intro i hi; positivity)
  have h1 : (∑ j∈H,q j)^3 ≤ H.card^2*∑ j∈H,(q j)^3 := by exact_mod_cast h0
  rw [hcards,←he] 
  refine h1.trans ?_
  rw [he3]
  exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hH 2)

theorem short_test_suffices (A B S : Finset ℤ) (K : ℤ) (L : ℕ) (hK : 0<K)
    (hwidth : ∀ x∈A,∀ y∈A,y-x<K)
    (hshort : ∀ B' : Finset ℤ, (∀ x∈B',∀ y∈B',y-x<K) →
      moment A B' S≤ L*B'.card^2) :
    moment A B S≤4*L*B.card^2 := by
  let J := B.image (fun b => b/K)
  have hsum : (∑ j∈J,(box B K j).card^2) ≤ B.card^2 := by
    have hm (j : ℤ) : (box B K j).card≤B.card := Finset.card_le_card (Finset.filter_subset _ _)
    calc
      _ ≤ ∑ j∈J,(box B K j).card*B.card := Finset.sum_le_sum (fun j _ =>
        by rw [pow_two]; exact Nat.mul_le_mul_left _ (hm j))
      _ = _ := by rw [← Finset.sum_mul,show (∑ j∈J,(box B K j).card)=B.card from sum_box_cards B K,pow_two]
  calc
    moment A B S ≤ ∑ s∈S, 4*∑ j∈J, ((witnesses A (box B K j) s).card)^3 :=
      Finset.sum_le_sum (fun s _ => local_cubic A B K s hK hwidth)
    _ = 4*∑ j∈J, moment A (box B K j) S := by
      simp only [moment,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ 4*L*B.card^2 := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ j∈J,L*(box B K j).card^2 := Finset.sum_le_sum (fun j _ => hshort _ (box_width B hK))
        _ = L*∑ j∈J,(box B K j).card^2 := by rw [Finset.mul_sum]
        _ ≤ _ := Nat.mul_le_mul_left _ hsum

end RectangleControlCrop

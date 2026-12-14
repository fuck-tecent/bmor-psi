import Mathlib

open Finset
noncomputable section
namespace MarginalWeight

variable (X : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ → ℝ)

def row (k : ℕ) (D : Finset ℕ) :=
  X.filter (fun n => (A n).card = k ∧ D ⊆ A n)
def mass (k : ℕ) (D : Finset ℕ) := ∑ n ∈ row X A k D, b n
def block (k : ℕ) (D : Finset ℕ) :=
  ((X.biUnion A).powersetCard k).filter (fun E => D ⊆ E)
def gain (k : ℕ) (D : Finset ℕ) (f : Finset ℕ → ℝ) :=
  ∑ n ∈ row X A k D, b n * (f (A n) / mass X A b k (A n))

theorem exchange (k : ℕ) (D : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ E, E.card = k → mass X A b k E = 0 → f E = 0) :
    gain X A b k D f = ∑ E ∈ block X A k D, f E := by
  have hmap : ∀ n ∈ row X A k D, A n ∈ block X A k D := by
    intro n hn
    obtain ⟨hx,hc,hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun p hp => mem_biUnion.mpr ⟨n,hx,hp⟩,hc⟩,hs⟩
  unfold gain
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro E hE
  obtain ⟨he,hs⟩ := mem_filter.mp hE
  have hc := (mem_powersetCard.mp he).2
  have hr : (row X A k D).filter (fun n => A n = E) = row X A k E := by
    ext n
    simp only [row,mem_filter]
    constructor
    · rintro ⟨⟨hx,hn,_⟩,rfl⟩
      exact ⟨hx,hn,Subset.rfl⟩
    · rintro ⟨hx,hn,h⟩
      exact ⟨⟨hx,hn,hs.trans h⟩,(eq_of_subset_of_card_le h (by omega)).symm⟩
  calc
    _ = ∑ n ∈ (row X A k D).filter (fun n => A n = E), b n * (f E / mass X A b k E) :=
      sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
    _ = mass X A b k E * (f E / mass X A b k E) := by rw [hr,← sum_mul]; rfl
    _ = f E := by
      by_cases h : mass X A b k E = 0
      · rw [hf E hc h,zero_div,mul_zero]
      · field_simp

theorem count (k j : ℕ) (D : Finset ℕ) (hD : D.card ≤ k) :
    (∑ E ∈ block X A k D, mass X A b j E) =
      ((j-D.card).choose (k-D.card):ℝ) * mass X A b j D := by
  unfold mass row
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro n hn
  have hy : A n ⊆ X.biUnion A := fun p hp => mem_biUnion.mpr ⟨n,hn,hp⟩
  by_cases hh : (A n).card = j ∧ D ⊆ A n
  · rw [ite_eq_left hh,← sum_filter]
    have he : (block X A k D).filter (fun E => (A n).card = j ∧ E ⊆ A n) =
        ((A n).powersetCard k).filter (fun E => D ⊆ E) := by
      ext E
      simp only [block,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.2.2,h.1.1.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1.trans hy,h.1.2⟩,h.2⟩,hh.1,h.1.1⟩⟩
    rw [he,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ hh.2 hD,hh.1]
  · rw [ite_eq_right hh,mul_zero]
    apply sum_eq_zero
    intro E hE
    exact ite_eq_right fun h => hh ⟨h.1,(mem_filter.mp hE).2.trans h.2⟩

theorem zero (k : ℕ) (D : Finset ℕ) (h : k < D.card) : mass X A b k D = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hn
  have := card_le_card hb
  omega

theorem first (D : Finset ℕ) (h : 1 < D.card) (f : Finset ℕ → ℝ) :
    gain X A b 1 D f = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hn
  have := card_le_card hb
  omega

def adjust (t : ℝ) (u v : Finset ℕ → ℝ) (n : ℕ) :=
  if (A n).card = 1 then b n * (1 + u (A n) / mass X A b 1 (A n))
  else if (A n).card = 2 then b n * (1 - v (A n) / mass X A b 2 (A n))
  else if (A n).card = 5 then b n * (1+t)
  else 0

theorem difference (t : ℝ) (u v : Finset ℕ → ℝ)
    (h : ∀ n ∈ X, 0 ≤ b n ∧ (A n).card ∈ ({0,1,2,3,5} : Finset ℕ))
    (D : Finset ℕ) :
    (∑ n ∈ X.filter (fun n => D ⊆ A n ∧ (D.card = 2 → (A n).card ≠ 3)),
      (adjust X A b t u v n - b n)) =
    gain X A b 1 D u - gain X A b 2 D v + t*mass X A b 5 D - mass X A b 0 D -
      (if D.card = 2 then 0 else 1) * mass X A b 3 D := by
  unfold gain mass row
  simp only [sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have ha := (h n hn).2
  simp only [mem_insert,mem_singleton] at ha
  by_cases hs : D ⊆ A n
  · rcases ha with hc|hc|hc|hc|hc <;> by_cases he : D.card = 2 <;>
      simp [adjust,hc,hs,he,mass,row,sum_filter] <;> ring
  · simp [hs]

theorem ratio {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (h : y ≤ c*x) :
    0 ≤ y/x ∧ y/x ≤ c ∧ (x = 0 → y = 0) := by
  refine ⟨div_nonneg hy hx,?_,fun he => le_antisymm (by simpa [he] using h) hy⟩
  rcases hx.eq_or_lt with he|he
  · simpa [← he] using hc
  · exact (div_le_iff₀ he).mpr h

theorem control (t : ℝ) (u v : Finset ℕ → ℝ)
    (h : ∀ n ∈ X, 0 ≤ b n ∧ (A n).card ∈ ({0,1,2,3,5} : Finset ℕ))
    (ht : 0 ≤ t) (ht' : t ≤ 2.98)
    (hu : ∀ D : Finset ℕ, D.card = 1 → 0 ≤ u D / mass X A b 1 D ∧ u D / mass X A b 1 D ≤ 2)
    (hv : ∀ D : Finset ℕ, D.card = 2 → 0 ≤ v D / mass X A b 2 D ∧ v D / mass X A b 2 D ≤ 0.95)
    (n : ℕ) (hn : n ∈ X) :
    0 ≤ adjust X A b t u v n ∧ adjust X A b t u v n ≤ max 3 (1+t) * b n ∧
    adjust X A b t u v n ≤ 3.98 * b n ∧
      (((A n).card = 0 ∨ (A n).card = 3) → adjust X A b t u v n = 0) := by
  have hb := (h n hn).1
  have h1 : 3*b n ≤ max 3 (1+t)*b n := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
  have h2 : (1+t)*b n ≤ max 3 (1+t)*b n := mul_le_mul_of_nonneg_right (le_max_right _ _) hb
  have h3 : max 3 (1+t)*b n ≤ 3.98*b n := mul_le_mul_of_nonneg_right (max_le (by norm_num) (by linarith)) hb
  suffices hs : 0 ≤ adjust X A b t u v n ∧ adjust X A b t u v n ≤ max 3 (1+t) * b n by
    exact ⟨hs.1,hs.2,hs.2.trans h3, by rintro (ha|ha) <;> simp [adjust,ha]⟩
  unfold adjust
  split
  · rename_i h₁
    obtain ⟨hl,hr⟩ := hu _ h₁
    exact ⟨by positivity, le_trans (by rw [mul_comm]; gcongr; linarith) h1⟩
  split
  · rename_i h₂
    obtain ⟨hl,hr⟩ := hv _ h₂
    exact ⟨mul_nonneg hb (by linarith),le_trans (by rw [mul_comm]; gcongr; linarith) h1⟩
  split
  · exact ⟨by positivity, by rw [mul_comm]; exact h2⟩
  · exact ⟨le_rfl,le_trans (by positivity) h1⟩

end MarginalWeight
end

open MarginalWeight

theorem Conjectures.Goldbach.FixedEvenBoundedPrimeFreeMarginalReweighting : (by
  classical
  exact ∀ (X : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ → ℝ),
    (∀ n ∈ X, 0 ≤ b n ∧ (A n).card ∈ ({0,1,2,3,5} : Finset ℕ)) →
    let B := fun (k : ℕ) (D : Finset ℕ) =>
      ∑ n ∈ X.filter (fun n => (A n).card = k ∧ D ⊆ A n), b n
    let t := (B 0 ∅ - 2 * B 3 ∅) / (6 * B 5 ∅)
    let u := fun D : Finset ℕ => B 3 D + 3 * t * B 5 D
    let v := fun D : Finset ℕ => t * B 5 D
    0 < B 5 ∅ → 0 ≤ t → t ≤ 2.98 →
    (∀ D : Finset ℕ, D.card = 1 → u D ≤ 2 * B 1 D) →
    (∀ D : Finset ℕ, D.card = 2 → v D ≤ 0.95 * B 2 D) →
    let a := fun n : ℕ =>
      let D := A n
      if D.card = 1 then b n * (1 + u D / B 1 D)
      else if D.card = 2 then b n * (1 - v D / B 2 D)
      else if D.card = 5 then b n * (1+t)
      else 0
    (∀ n ∈ X, 0 ≤ a n ∧ a n ≤ max 3 (1+t) * b n ∧ a n ≤ 3.98 * b n ∧
      (((A n).card = 0 ∨ (A n).card = 3) → a n = 0)) ∧
    (∀ D : Finset ℕ, D.card ≤ 2 →
      (∑ n ∈ X.filter (fun n => D ⊆ A n ∧ (D.card = 2 → (A n).card ≠ 3)),
        (a n - b n)) = 0)) := by
  classical
  intro X A b h B t u v h5 ht ht' hu hv a
  have hb (k : ℕ) (D : Finset ℕ) : 0 ≤ B k D :=
    sum_nonneg fun n hn => (h n (mem_filter.mp hn).1).1
  have hU (D : Finset ℕ) (hd : D.card = 1) :=
    ratio (hb 1 D) (show 0 ≤ u D from add_nonneg (hb 3 D)
      (mul_nonneg (by positivity) (hb 5 D))) (by norm_num : (0:ℝ) ≤ 2) (hu D hd)
  have hV (D : Finset ℕ) (hd : D.card = 2) :=
    ratio (hb 2 D) (show 0 ≤ v D from mul_nonneg ht (hb 5 D))
      (by norm_num : (0:ℝ) ≤ 0.95) (hv D hd)
  constructor
  · exact control X A b t u v h ht ht'
      (fun D hd => ⟨(hU D hd).1,(hU D hd).2.1⟩) (fun D hd => ⟨(hV D hd).1,(hV D hd).2.1⟩)
  intro D hd
  have h₁ (hle : D.card ≤ 1) :
      gain X A b 1 D u =
      ((3-D.card).choose (1-D.card):ℝ)*mass X A b 3 D +
      3*t*(((5-D.card).choose (1-D.card):ℝ)*mass X A b 5 D) := by
    rw [exchange X A b 1 D u (fun E he => (hU E he).2.2),
      ← count X A b 1 3 D hle,← count X A b 1 5 D hle, mul_sum, ← sum_add_distrib]
    rfl
  have h₂ : gain X A b 2 D v =
      t*(((5-D.card).choose (2-D.card):ℝ)*mass X A b 5 D) := by
    rw [exchange X A b 2 D v (fun E he => (hV E he).2.2),
      ← count X A b 2 5 D hd, mul_sum]
    rfl
  change (∑ n ∈ X.filter (fun n => D ⊆ A n ∧ (D.card = 2 → (A n).card ≠ 3)),
      (adjust X A b t u v n - b n)) = 0
  rw [difference X A b t u v h, h₂]
  have hc : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases hc with hc|hc|hc
  · rw [h₁ (by omega),hc,card_eq_zero.mp hc]
    have he : t * (6 * mass X A b 5 ∅) = mass X A b 0 ∅ - 2 * mass X A b 3 ∅ :=
      div_mul_cancel₀ _ (show 6 * B 5 ∅ ≠ 0 by positivity)
    norm_num [Nat.choose]
    linarith only [he]
  · rw [h₁ (by omega),MarginalWeight.zero X A b 0 D (by omega),hc]
    norm_num [Nat.choose]
    ring
  · rw [first X A b D (by omega),MarginalWeight.zero X A b 0 D (by omega),hc]
    norm_num [Nat.choose]

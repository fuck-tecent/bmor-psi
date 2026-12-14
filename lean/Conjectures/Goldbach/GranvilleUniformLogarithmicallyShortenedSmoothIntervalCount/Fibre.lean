import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

/-!
A short product band gives a bipartite graph whose neighbours at either
vertex are pairwise close. Counting each edge at an endpoint of smaller
degree bounds the graph by the sum of the two close-pair counts.
-/

open Finset

namespace Slim

private theorem edge_bound (A B : Finset ℕ) (E : ℕ → ℕ → Prop)
    [∀ a b, Decidable (E a b)]
    (hA : ∀ a ∈ A, ∀ b ∈ B, E a b → ∀ x ∈ A, E x b → near a x)
    (hB : ∀ a ∈ A, ∀ b ∈ B, E a b → ∀ y ∈ B, E a y → near b y) :
    ((A ×ˢ B).filter (fun z => E z.1 z.2)).card ≤
      (∑ a ∈ A, (A.filter (near a)).card) + ∑ b ∈ B, (B.filter (near b)).card := by
  let r (a : ℕ) := (B.filter (E a)).card
  let c (b : ℕ) := (A.filter (fun a => E a b)).card
  let f (a b : ℕ) : ℕ := if E a b then 1 else 0
  let row (a b : ℕ) := if r a ≤ (A.filter (near a)).card then f a b else 0
  let col (a b : ℕ) := if c b ≤ (B.filter (near b)).card then f a b else 0
  have h : ∀ a ∈ A, ∀ b ∈ B, f a b ≤ row a b + col a b := by
    intro a ha b hb
    by_cases he : E a b
    · have hca : c b ≤ (A.filter (near a)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hxb⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, hA a ha b hb he x hx hxb⟩
      have hrb : r a ≤ (B.filter (near b)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨hy,hay⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy, hB a ha b hb he y hy hay⟩
      rcases le_total (r a) (c b) with hrc | hcr
      · simp only [row, ite_eq_left (hrc.trans hca), Nat.le_add_right]
      · simp only [col, ite_eq_left (hcr.trans hrb), Nat.le_add_left]
    · simp [f, he]
  rw [card_filter, sum_product]
  refine le_trans (sum_le_sum fun a ha => sum_le_sum fun b hb => h a ha b hb) ?_
  simp_rw [sum_add_distrib]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro a _
    by_cases ha : r a ≤ (A.filter (near a)).card
    · simpa only [row, ite_eq_left ha, f, ← card_filter] using
        (show (B.filter (E a)).card ≤ (A.filter (near a)).card from ha)
    · simp [row, ha]
  · rw [sum_comm]
    apply sum_le_sum
    intro b _
    by_cases hb : c b ≤ (B.filter (near b)).card
    · simpa only [col, ite_eq_left hb, f, ← card_filter] using
        (show (A.filter (fun a => E a b)).card ≤ (B.filter (near b)).card from hb)
    · simp [col, hb]

private theorem near_of_band {M : ℝ} (hM : 0 < M) {a b d : ℕ} (hd : 0 < d)
    (ha : M ≤ (↑(a*d) : ℝ) ∧ (↑(a*d) : ℝ) ≤ 3*M/2)
    (hb : M ≤ (↑(b*d) : ℝ) ∧ (↑(b*d) : ℝ) ≤ 3*M/2) : near a b := by
  have h₁ : (↑(a*d) : ℝ) ≤ 2 * (↑(b*d) : ℝ) := by linarith
  have h₂ : (↑(b*d) : ℝ) ≤ 2 * (↑(a*d) : ℝ) := by linarith
  have h₁' : a*d ≤ 2 * (b*d) := by exact_mod_cast h₁
  have h₂' : b*d ≤ 2 * (a*d) := by exact_mod_cast h₂
  rw [← mul_assoc] at h₁' h₂'
  exact ⟨Nat.le_of_mul_le_mul_right h₁' hd, Nat.le_of_mul_le_mul_right h₂' hd⟩

private theorem band_bound (M : ℝ) (hM : 0 < M) (s t d : ℕ) (hd : 0 < d) :
    ((s.divisors ×ˢ t.divisors).filter (fun z =>
      M ≤ (↑(z.1*z.2*d) : ℝ) ∧ (↑(z.1*z.2*d) : ℝ) ≤ 3*M/2)).card ≤
        closeCount s + closeCount t := by
  apply edge_bound s.divisors t.divisors (fun a b =>
    M ≤ (↑(a*b*d) : ℝ) ∧ (↑(a*b*d) : ℝ) ≤ 3*M/2)
  · intro a _ b hb he x _ hx
    rw [mul_assoc] at he hx
    exact near_of_band hM (Nat.mul_pos (Nat.pos_of_mem_divisors hb) hd) he hx
  · intro a ha b _ he y _ hy
    rw [mul_comm a b, mul_assoc] at he
    rw [mul_comm a y, mul_assoc] at hy
    exact near_of_band hM (Nat.mul_pos (Nat.pos_of_mem_divisors ha) hd) he hy

private theorem divisor_band (M : ℝ) (hM : 0 < M) (s t s' t' : ℕ)
    (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t') :
    (((s*t)*(s'*t')).divisors.filter (fun n : ℕ =>
      M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3*M/2)).card ≤
      t.divisors.card * t'.divisors.card * (closeCount s + closeCount s') := by
  let B (d : ℕ) := (s.divisors ×ˢ s'.divisors).filter (fun z =>
    M ≤ (↑(z.1*z.2*d) : ℝ) ∧ (↑(z.1*z.2*d) : ℝ) ≤ 3*M/2)
  let V (p : ℕ × ℕ) := (B (p.1*p.2)).image (fun z => z.1*z.2*(p.1*p.2))
  let U := t.divisors ×ˢ t'.divisors
  apply le_trans (b := (U.biUnion V).card)
  · apply card_le_card
    intro n hn
    obtain ⟨hn, hnM⟩ := mem_filter.mp hn
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hn).1
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
    obtain ⟨k,l,hk,hl,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
    have hprod : i*k*(j*l) = i*j*(k*l) := by ac_rfl
    refine mem_biUnion.mpr ⟨(j,l), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hj,ht.ne'⟩,Nat.mem_divisors.mpr ⟨hl,ht'.ne'⟩⟩, ?_⟩
    refine mem_image.mpr ⟨(i,k), mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi,hs.ne'⟩,Nat.mem_divisors.mpr ⟨hk,hs'.ne'⟩⟩, ?_⟩, hprod⟩
    simpa only [hprod] using hnM
  · refine card_biUnion_le.trans ?_
    rw [← card_product, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact card_image_le.trans (band_bound M hM s s' _
      (Nat.mul_pos (Nat.pos_of_mem_divisors h₁) (Nat.pos_of_mem_divisors h₂)))

theorem fibre (M K D : ℝ) (hM : 0 < M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (u v : ℕ) (hu : Good K D u) (hv : Good K D v) :
    ((((u*v).divisors.filter (fun a : ℕ => M ≤ (a:ℝ) ∧ (a:ℝ) ≤ 3*M/2)).card) : ℝ)
      ≤ 2 * K^2 * D := by
  obtain ⟨s,t,hs,ht,rfl,htK,hsD⟩ := hu
  obtain ⟨s',t',hs',ht',rfl,htK',hsD'⟩ := hv
  refine (Nat.cast_le.mpr (divisor_band M hM s t s' t' hs ht hs' ht')).trans ?_
  push_cast
  rw [show 2 * K^2 * D = K*K * (D+D) by ring]
  exact (mul_le_mul_of_nonneg_left (add_le_add hsD hsD') (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul htK htK' (by positivity) hK) (add_nonneg hD hD))

end Slim

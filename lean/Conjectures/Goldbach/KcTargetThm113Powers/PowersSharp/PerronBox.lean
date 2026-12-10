import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronPoint

open Finset Complex KcCor28 MeasureTheory
noncomputable section
namespace GoldbachPowers113.PerronBoundary

/-- Short-height cutoff with a genuine divisor-moment bound for the exceptional product values. -/
theorem perron_box {N u v H : ℕ} (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (T B D : ℝ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ N) (hH : 1 ≤ H) (hT : 1 ≤ T) (hD : 0 ≤ D)
    (hs : ∀ m ∈ s, 1 ≤ m) (hr : ∀ n ∈ r, 1 ≤ n)
    (hprod : ∀ m ∈ s, ∀ n ∈ r, m*n ≤ N)
    (hmode : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n * ((m:ℂ)^(I*(t:ℂ))*(n:ℂ)^(I*(t:ℂ)))‖ ≤ B)
    (hf : ∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ D) :
    let α := (u:ℝ)-1/2
    let β := ((v+1:ℕ):ℝ)-1/2
    let A := Real.log (β/α)+2*Real.log T+3
    ‖∑ m ∈ s, ∑ n ∈ r, (if u ≤ m*n ∧ m*n ≤ v then f m n else 0)‖ ≤
      (A-1)*B + D*(A*Real.sqrt ((4*(H:ℝ)+2)*(∑ y ∈ Icc 1 N, (y.divisors.card:ℝ)^2)) +
        (s.card:ℝ)*r.card*(4*(N:ℝ)/(T*H))) := by
  classical
  intro α β A
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have huv' : (u:ℝ) ≤ v := by exact_mod_cast huv
  have hv' : (v:ℝ) ≤ N := by exact_mod_cast hv
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hα : 0 < α := by dsimp [α]; linarith
  have hab : α ≤ β := by dsimp [α,β]; push_cast; linarith
  have hβS : β ≤ 2*N := by dsimp [β]; push_cast; linarith
  have hA : 0 ≤ A := by
    dsimp [A]; have := Real.log_nonneg ((one_le_div hα).mpr hab)
    have := Real.log_nonneg hT; linarith
  let Z := edgeSet N u v H
  let far := 4*(N:ℝ)/(T*H)
  have hfar : 0 ≤ far := by dsimp [far]; positivity
  let err := fun y : ℕ => (if y ∈ Z then A else 0)+far
  have pt : ∀ m ∈ s, ∀ n ∈ r,
      ‖(∫ t in (-T)..T, perronKernel α β t * (((m*n:ℕ):ℝ):ℂ)^(I*(t:ℂ))) -
        (if u ≤ m*n ∧ m*n ≤ v then (1:ℂ) else 0)‖ ≤ err (m*n) := by
    intro m hm n hn
    let y := m*n
    have hy : 1 ≤ y := Nat.mul_pos (hs m hm) (hr n hn)
    have hyN : y ≤ N := hprod m hm n hn
    have hy' : (0:ℝ) < y := by exact_mod_cast hy
    have hyN' : (y:ℝ) ≤ N := by exact_mod_cast hyN
    have hneq (b : ℕ) : (y:ℝ) ≠ (b:ℝ)-1/2 := by
      intro h; have he : 2*y+1 = 2*b := by exact_mod_cast (by linarith : 2*(y:ℝ)+1=2*(b:ℝ))
      omega
    have hp := point_error hα hab hy' (hneq u) (hneq (v+1)) hT (show 0<2*(N:ℝ) by linarith)
      (show (0:ℝ)<H by linarith) hβS (by linarith : (y:ℝ) ≤ 2*N)
    have hiff : (α < y ∧ (y:ℝ) < β) ↔ (u ≤ y ∧ y ≤ v) := by
      dsimp [α,β]; push_cast
      constructor
      · rintro ⟨h1,h2⟩
        constructor
        · by_contra! hh
          have hg : (y:ℝ)+1 ≤ u := by exact_mod_cast hh
          linarith
        · by_contra! hh
          have hg : (v:ℝ)+1 ≤ y := by exact_mod_cast hh
          linarith
      · rintro ⟨h1,h2⟩
        have h1' : (u:ℝ) ≤ y := by exact_mod_cast h1
        have h2' : (y:ℝ) ≤ v := by exact_mod_cast h2
        exact ⟨by linarith, by linarith⟩
    simp only [hiff] at hp
    apply hp.trans
    by_cases ht : |(y:ℝ)-α| < H ∨ |(y:ℝ)-β| < H
    · have hz : y ∈ Z := by
        apply mem_inter.mpr
        refine ⟨mem_union.mpr ?_,mem_Icc.mpr ⟨hy,hyN⟩⟩
        rcases ht with ht | ht
        · left
          obtain ⟨hlo,hhi⟩ := abs_lt.mp ht
          dsimp [α] at hlo hhi
          have hlo' : u < y+H+1 := by exact_mod_cast (by linarith : (u:ℝ) < y+H+1)
          have hhi' : y ≤ u+H := by exact_mod_cast (by linarith : (y:ℝ) ≤ u+H)
          exact mem_Icc.mpr ⟨by omega,hhi'⟩
        · right
          obtain ⟨hlo,hhi⟩ := abs_lt.mp ht
          dsimp [β] at hlo hhi; push_cast at hlo hhi
          have hlo' : v ≤ y+H := by exact_mod_cast (by linarith : (v:ℝ) ≤ y+H)
          have hhi' : y < v+H+1 := by exact_mod_cast (by linarith : (y:ℝ) < v+H+1)
          exact mem_Icc.mpr ⟨by omega,by omega⟩
      change m*n ∈ Z at hz
      simp only [ht,ite_true,err,hz]
      change A ≤ A+far; linarith
    · rw [if_neg ht]
      have heq : 2*(2*(N:ℝ))/(T*H)=far := by dsimp [far]; ring
      rw [heq]
      dsimp [err]
      split_ifs <;> linarith
  have h := block_perron_errors s r f u v hu huv T hT B D err hs hr hmode hf pt
  have hZ := pair_count_sq N s r Z hs hr (inter_subset_right)
  have hZC : (Z.card:ℝ) ≤ 4*(H:ℝ)+2 := by exact_mod_cast edge_card N u v H
  have hsq := hZ.trans (mul_le_mul_of_nonneg_right hZC (sum_nonneg fun _ _ => sq_nonneg _))
  have hcount := Real.le_sqrt_of_sq_le hsq
  have hsum : (∑ m ∈ s, ∑ n ∈ r, err (m*n)) ≤
      A*Real.sqrt ((4*(H:ℝ)+2)*(∑ y ∈ Icc 1 N, (y.divisors.card:ℝ)^2))+(s.card:ℝ)*r.card*far := by
    rw [← sum_product']
    simp only [err,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hcount hA]
  apply h.trans
  change _ ≤ (A-1)*B+D*_
  have heq : Real.log (β/α)+2*Real.log T+2 = A-1 := by dsimp [A]; ring
  exact add_le_add (by rw [← heq]) (mul_le_mul_of_nonneg_left hsum hD)

end GoldbachPowers113.PerronBoundary

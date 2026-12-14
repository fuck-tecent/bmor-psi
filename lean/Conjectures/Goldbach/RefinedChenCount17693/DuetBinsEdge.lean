import Conjectures.Goldbach.RefinedChenCount17693.DuetPairs
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale

/-!
# Endpoint losses for the two-prime switch

SPDX-License-Identifier: Apache-2.0
The order bit still distinguishes the two factorizations of a product.
We use the same middle range and mesh as for ordered triples.
-/
noncomputable section
namespace DuetMass.Bins
open Finset
open ChenMass.Bins (Good denom R)

def value (v : ℕ × ℕ) : ℕ := v.1*v.2

def Middle (N K : ℕ) (v : ℕ × ℕ) : Prop :=
  N < value v * K ∧ value v * K + 8*N < N*K

private def key (v : ℕ × ℕ) : ℕ × Bool := (value v,decide (v.1 ≤ v.2))

private theorem value_pos {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ pool N) : 1 ≤ value v := by
  obtain ⟨hs,ht,_⟩ := (mem_filter.mp hv).2
  exact Nat.mul_pos hs.pos ht.pos

private theorem value_lt {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ pool N) : value v < N :=
  (mem_filter.mp hv).2.2.2.2.2

private theorem key_inj (N : ℕ) : Set.InjOn key (pool N) := by
  rintro ⟨s,t⟩ h ⟨x,y⟩ h' hkey
  have hv : s*t = x*y := congrArg Prod.fst hkey
  have ho : decide (s ≤ t) = decide (x ≤ y) := congrArg Prod.snd hkey
  obtain ⟨hs,ht,_⟩ := (mem_filter.mp h).2
  obtain ⟨hx,hy,_⟩ := (mem_filter.mp h').2
  have hd : s ∣ x*y := by rw [← hv]; exact Nat.dvd_mul_right _ _
  rcases hs.dvd_mul.mp hd with hsx | hsy
  · have he : s = x := (Nat.prime_dvd_prime_iff_eq hs hx).mp hsx
    subst x
    have he : t = y := Nat.eq_of_mul_eq_mul_left hs.pos hv
    subst y
    rfl
  · have he : s = y := (Nat.prime_dvd_prime_iff_eq hs hy).mp hsy
    subst y
    rw [mul_comm x] at hv
    have he : t = x := Nat.eq_of_mul_eq_mul_left hs.pos hv
    subst x
    have he : s = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with ht | ht
      · simp [ht.le, not_le.mpr ht] at ho
      · simp [ht.le, not_le.mpr ht] at ho
    subst t
    rfl

open scoped Classical in
theorem edge_count (N K : ℕ) (hK : 0 < K) :
    ((switched N).filter (fun v => ¬ Middle N K v)).card ≤
      (N / K + (8*N)/K)*2 := by
  let S := (switched N).filter (fun v => ¬ Middle N K v)
  let A := Icc 1 (N/K) ∪ Ico (N - (8*N)/K) N
  have sub : S ⊆ pool N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have map : S.image key ⊆ A ×ˢ (univ : Finset Bool) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    have hp := sub hv
    have hn := (mem_filter.mp hv).2
    by_cases h : N < value v * K
    · have hu : N*K ≤ value v*K + 8*N := not_lt.mp (fun h' => hn ⟨h,h'⟩)
      have hu' : N - value v ≤ (8*N)/K := by
        apply (Nat.le_div_iff_mul_le hK).mpr
        rw [Nat.sub_mul]
        omega
      exact mem_union.mpr (.inr (mem_Ico.mpr ⟨by change N - (8*N)/K ≤ value v; omega,
        value_lt hp⟩))
    · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨value_pos hp,
        (Nat.le_div_iff_mul_le hK).mpr (not_lt.mp h)⟩))
  have hc := card_le_card map
  rw [card_image_of_injOn ((key_inj N).mono sub), card_product, card_univ,
    Fintype.card_bool] at hc
  refine hc.trans (Nat.mul_le_mul_right _ ?_)
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Ico]
  exact Nat.add_le_add le_rfl ((show ∀ x y : ℕ, x - (x - y) ≤ y from fun x y => by omega) N ((8*N)/K))

open scoped Classical
variable {k N : ℕ}

private theorem cast_quot {K : ℕ} (h : 0 < (K:ℝ)) (n : ℕ) :
    ((n/K:ℕ):ℝ) ≤ (n:ℝ)/K :=
  (le_div_iff₀ h).mpr (by exact_mod_cast Nat.div_mul_le_self n K)

theorem edge_loss (h : Good k N) :
    (((switched N).filter (fun v => ¬ Middle N (denom k) v)).card:ℝ) ≤
      (1/50000)*(N:ℝ)/(Real.log N)^2 := by
  have hr := h.rpos
  have hl := h.logpos
  have hk : 0 < denom k := by exact_mod_cast h.dpos
  have hc := (Nat.cast_le (α := ℝ)).mpr (edge_count N (denom k) hk)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hc
  have he := cast_quot h.dpos (8*N)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  calc
    _ ≤ ((N:ℝ)/denom k + 8*N/(denom k:ℝ))*2 :=
      hc.trans (mul_le_mul_of_nonneg_right (add_le_add (cast_quot h.dpos N) he) (by norm_num))
    _ = 18*N/(denom k:ℝ) := by ring
    _ ≤ 18*N/(R k)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) h.den_ge
    _ ≤ (1/50000)*(N:ℝ)/(R k)^2 := by
      rw [pow_succ,← div_div,div_right_comm]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hr).mpr (by
        nlinarith [h.rbig,Nat.cast_nonneg (α := ℝ) N])) (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le h.log_le _)

end DuetMass.Bins
end

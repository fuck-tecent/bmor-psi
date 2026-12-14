import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenTriples

/-!
# Endpoint losses for ordered triples

SPDX-License-Identifier: Apache-2.0
This argument uses the ordered pool of ChenTriples. Record the comparison
of the last two primes as one bit. Together with the product this identifies
the whole ordered triple, including triples whose last two entries coincide.
-/

namespace ChenMass.Bins

open Finset

def Middle (N K : ℕ) (v : Triple) : Prop :=
  N < value v * K ∧ value v * K + 8*N < N*K

private def key (v : Triple) : ℕ × Bool := (value v, decide (v.2.1 ≤ v.2.2))

private theorem value_pos {N : ℕ} {v : Triple} (h : v ∈ pool N) : 1 ≤ value v := by
  obtain ⟨ha,hb,hc,_⟩ := (mem_filter.mp h).2
  exact Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos

private theorem value_lt {N : ℕ} {v : Triple} (h : v ∈ pool N) : value v < N :=
  (mem_filter.mp h).2.2.2.2.2.2.2.2

private theorem key_inj (N : ℕ) : Set.InjOn key (pool N) := by
  rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ h' hkey
  have hv : a*b*c = x*y*z := congrArg Prod.fst hkey
  have ho : decide (b ≤ c) = decide (y ≤ z) := congrArg Prod.snd hkey
  obtain ⟨ha,hb,hc,_,ha',_,_,_⟩ := (mem_filter.mp h).2
  obtain ⟨hx,hy,hz,_,_,hy',hz',_⟩ := (mem_filter.mp h').2
  have hay : a < y := by exact_mod_cast (ha'.trans_le hy')
  have haz : a < z := by exact_mod_cast (ha'.trans_le hz')
  have hax : a = x := by
    have hd : a ∣ x * y * z := by rw [← hv, mul_assoc]; exact Nat.dvd_mul_right _ _
    rcases ha.dvd_mul.mp hd with hxy | haz'
    · rcases ha.dvd_mul.mp hxy with hax | hay'
      · exact (Nat.prime_dvd_prime_iff_eq ha hx).mp hax
      · exact (hay.ne ((Nat.prime_dvd_prime_iff_eq ha hy).mp hay')).elim
    · exact (haz.ne ((Nat.prime_dvd_prime_iff_eq ha hz).mp haz')).elim
  subst x
  rw [mul_assoc, mul_assoc] at hv
  have hv : b*c = y*z := Nat.eq_of_mul_eq_mul_left ha.pos hv
  have hd : b ∣ y*z := by rw [← hv]; exact Nat.dvd_mul_right _ _
  rcases hb.dvd_mul.mp hd with hby | hbz
  · have : b = y := (Nat.prime_dvd_prime_iff_eq hb hy).mp hby
    subst y
    have : c = z := Nat.eq_of_mul_eq_mul_left hb.pos hv
    subst z
    rfl
  · have : b = z := (Nat.prime_dvd_prime_iff_eq hb hz).mp hbz
    subst z
    rw [mul_comm y] at hv
    have : c = y := Nat.eq_of_mul_eq_mul_left hb.pos hv
    subst y
    have : b = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with ht | ht
      · simp [ht.le, not_le.mpr ht] at ho
      · simp [ht.le, not_le.mpr ht] at ho
    subst c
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

end ChenMass.Bins

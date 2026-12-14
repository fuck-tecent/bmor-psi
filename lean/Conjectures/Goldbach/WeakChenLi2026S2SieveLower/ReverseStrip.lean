import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.GridStrip

/-! Real exponents for the two alternating Rosser recursions.
The level in this file is inclusive. After a prime in strip j we use
the lower endpoint to bound the new level, without rounding loss. -/

noncomputable section
namespace Wang2.Reverse

open Finset WangSieve Dyadic2k.RI

structure Window (N K i d : ℕ) (δ v : ℝ) (P : Finset ℕ) : Prop where
  pos : 0 < d
  level : (d : ℝ) ≤ (N : ℝ) ^ (v - δ)
  full : ∀ p ∈ band (δ/8) (v*K / i) N, (p : ℝ) < (N : ℝ) ^ (v*K / i) → p ∈ P

variable {N K d i j p : ℕ} {δ v : ℝ} {P : Finset ℕ}

theorem Window.small (w : Window N K i d δ v P) (hN : 1 < (N : ℝ)) : δ ≤ v := by
  have h : (N : ℝ) ^ (0:ℝ) ≤ (N : ℝ) ^ (v-δ) := by
    rw [Real.rpow_zero]
    exact le_trans (by exact_mod_cast w.pos : (1 : ℝ) ≤ d) w.level
  exact sub_nonneg.mp ((Real.rpow_le_rpow_left_iff hN).mp h)

theorem strip_antitone {a b : ℕ} (hN : 1 < (N:ℝ)) (hv : 0 ≤ v)
    (ha : 0 < a) (hab : a ≤ b) :
    (N:ℝ) ^ (v*K / b) ≤ (N:ℝ) ^ (v*K / a) := by
  apply Real.rpow_le_rpow_of_exponent_le hN.le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hab)

theorem strips_disjoint (hN : 1 < (N:ℝ)) (hv : 0 ≤ v) :
    (↑(Ioc i (8*K)) : Set ℕ).PairwiseDisjoint (fun j => strip N K j v) := by
  have aux {b c : ℕ} (hb : i < b) (hbc : b < c) : Disjoint (strip N K b v) (strip N K c v) := by
    apply disjoint_left.mpr
    intro q hx hy
    have hl := (mem_strip.mp hx).2.2.2.1
    have hu := (mem_strip.mp hy).2.2.2.2
    exact hl.not_ge (hu.le.trans (strip_antitone hN hv (by omega) (by omega)))
  intro b hb c hc hbc
  rcases hbc.lt_or_gt with h|h
  · exact aux (mem_Ioc.mp hb).1 h
  · exact (aux (mem_Ioc.mp hc).1 h).symm

theorem Window.cover (w : Window N K i d δ v P) (hN : 1 < (N:ℝ)) (hδ : 0 < δ)
    (hi : 0 < i) (hj : j ∈ Ioc i (8*K)) : strip N K j v ⊆ P := by
  obtain ⟨hij,hj⟩ := mem_Ioc.mp hj
  have hj0 : 0 < j := hi.trans hij
  have hv := w.small hN
  have huv : δ/8 ≤ v*K / j := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < j)).mpr
    have hk : (j:ℝ) ≤ 8*K := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) K)]
  intro p hp
  obtain ⟨hpr,ho,hnd,hl,hu⟩ := mem_strip.mp hp
  have he := hu.trans_le (strip_antitone hN (hδ.le.trans hv) hi (by omega))
  have hf := (Real.rpow_le_rpow_of_exponent_le hN.le huv).trans_lt hl
  exact w.full p (band_mem.mpr ⟨hpr,ho,hnd,hf,he.le⟩) he

theorem Window.child (w : Window N K i d δ v P) (hN : 1 < (N:ℝ)) (hδ : 0 < δ)
    (hK : 0 < K) (hi : K ≤ i) (hj : j ∈ Ioc i (8*K)) (hp : p ∈ strip N K j v)
    (hpd : p ≤ d) :
    Window N K (j-K) (d/p) δ (v - v*K / j) (P.filter (· < p)) := by
  have hjK := hi.trans_lt (mem_Ioc.mp hj).1
  have hp' := (mem_strip.mp hp).1.pos
  have hm := (mem_strip.mp hp).2.2.2.1
  have hj0 := hK.trans hjK
  have hn := zero_lt_one.trans hN
  refine ⟨Nat.div_pos hpd hp',?_,?_⟩
  · rw [show v - v*K/j - δ = (v-δ) - v*K/j by ring,Real.rpow_sub hn]
    apply (le_div_iff₀ (by positivity : 0 < (N:ℝ) ^ (v*K / j))).mpr
    apply le_trans (mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _))
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self d p : (↑(d / p):ℝ)*p ≤ d) w.level
  · have he : (v - v*K/j) * K / (↑(j-K) : ℝ) = v*K/j := by
      rw [Nat.cast_sub hjK.le]
      have hjne : (j:ℝ) - K ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjK.ne')
      field_simp
    rw [he]
    intro q hq hlt
    obtain ⟨hq',ho,hnd,hl,_⟩ := band_mem.mp hq
    have hv := hδ.le.trans (w.small hN)
    have hqN := hlt.trans_le (strip_antitone hN hv (hK.trans_le hi) (mem_Ioc.mp hj).1.le)
    exact mem_filter.mpr ⟨w.full q (band_mem.mpr ⟨hq',ho,hnd,hl,hqN.le⟩) hqN,
      by exact_mod_cast hlt.trans hm⟩

theorem Window.cube (w : Window N K i d δ v P) (hN : 1 < (N:ℝ)) (hδ : 0 < δ)
    (hj : j ∈ Ioc i (8*K)) (h' : j ≤ 3*K) (hp : p ∈ strip N K j v) : ¬p^3 ≤ d := by
  have hv := hδ.trans_le (w.small hN)
  have hj0 := (Nat.zero_le i).trans_lt (mem_Ioc.mp hj).1
  have he : v - δ ≤ v*K/j * (3:ℕ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < j)]
    have hj' : (j:ℝ) ≤ 3*K := by exact_mod_cast h'
    push_cast
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) j)]
  have hu := w.level.trans (Real.rpow_le_rpow_of_exponent_le hN.le he)
  rw [Real.rpow_mul_natCast (by positivity)] at hu
  have ht := hu.trans_lt (pow_lt_pow_left₀ (mem_strip.mp hp).2.2.2.1 (by positivity)
    (by decide : 3 ≠ 0))
  exact not_le_of_gt (by exact_mod_cast ht)

end Wang2.Reverse

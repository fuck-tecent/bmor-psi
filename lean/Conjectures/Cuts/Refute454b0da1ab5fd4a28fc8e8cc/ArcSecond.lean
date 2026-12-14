import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcTiles
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcBasic

/-! A uniform second moment for the number of arcs visited by a q-orbit. -/

noncomputable section
namespace TFI
open Finset
open scoped BigOperators

namespace ArcTile

variable {K q J t u : ℕ} [Fact q.Prime] [NeZero J]

private theorem t_upper (ht : t ∈ Ts K) : t ≤ 2*K^35 :=
  (mem_Icc.mp (mem_filter.mp ht).1).2

private theorem t_coprime (hk : 100 ≤ K) (hu : q ≤ 2*K^20) (ht : t ∈ Ts K) :
    q.Coprime t := by
  have hp := (mem_filter.mp ht).2
  apply (Nat.coprime_primes Fact.out hp).mpr
  apply ne_of_lt
  refine hu.trans_lt (lt_of_lt_of_le ?_ (mem_Icc.mp (mem_filter.mp ht).1).1)
  rw [show 35 = 15 + 20 by decide,pow_add]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by omega : 2 < K) (Nat.le_self_pow (by decide) _)) (pow_pos (by omega : 0 < K) _)

omit [NeZero J] in
private theorem step_length (hk : 100 ≤ K) (hu : q ≤ 2*K^20) (hJ : J = arcJ K q)
    (ht : t ∈ Ts K) :
    J = (J/(q*t)) * (q*t) ∧ width K J ≤ J/(q*t) := by
  have hp := (mem_filter.mp ht).2.pos
  have hq0 := (Fact.out : q.Prime).pos
  have hd : q*t ∣ J := by
    rw [hJ,arcJ,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_refl q) (dvd_prod_of_mem (fun t => t) ht)) _
  have hb : q*t ≤ 16*K^80 := by
    calc
      _ ≤ (2*K^20)*(2*K^35) := Nat.mul_le_mul hu (t_upper ht)
      _ = 4*K^55 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨(Nat.div_mul_cancel hd).symm, Nat.div_le_div_left hb (by positivity)⟩

private theorem overlap_bound (hk : 100 ≤ K) (hu : q ≤ 2*K^20) (hJ : J = arcJ K q)
    (ht : t ∈ Ts K) (hv : u ∈ Ts K) (hne : t ≠ u) :
    (tile J (J/(q*t)) (width K J) ∩ tile J (J/(q*u)) (width K J)).card ≤
      q * (width K J * (2*K^10)) := by
  have hk0 : 0 < K := by omega
  have hq0 := (Fact.out : q.Prime).pos
  have ht0 := (mem_filter.mp ht).2.pos
  have hu0 := (mem_filter.mp hv).2.pos
  have hco := (Nat.coprime_primes (mem_filter.mp ht).2 (mem_filter.mp hv).2).mpr hne
  have hd : q * (t*u) ∣ J := by
    rw [hJ,arcJ,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_refl q)
      (hco.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem (fun p => p) ht)
        (dvd_prod_of_mem (fun p => p) hv))) _
  let G := J/(q*(t*u))
  have hg : 0 < G := Nat.div_pos (Nat.le_of_dvd (NeZero.pos J) hd) (by positivity)
  have he : J = q * (G*(t*u)) := by
    calc
      _ = G * (q*(t*u)) := (Nat.div_mul_cancel hd).symm
      _ = _ := by ring
  have ht' : J/(q*t) = G*u := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [he]; ring)
  have hu' : J/(q*u) = G*t := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [he]; ring)
  have hsize : width K J / G + 1 ≤ 2*K^10 := by
    have hh : width K J ≤ K^10 * G := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*K^80 by positivity)
      calc
        _ ≤ J := Nat.div_mul_le_self _ _
        _ = _ := he
        _ ≤ (2*K^20)*(G*((2*K^35)*(2*K^35))) :=
          Nat.mul_le_mul hu (Nat.mul_le_mul_left _ (Nat.mul_le_mul (t_upper ht) (t_upper hv)))
        _ = 8*K^90*G := by ring
        _ ≤ 16*K^90*G := by gcongr; norm_num
        _ = _ := by ring
    have hhi := Nat.div_le_div_right hh (c:=G)
    rw [Nat.mul_div_cancel _ hg] at hhi
    have : 0 < K^10 := by positivity
    omega
  rw [ht',hu',inter_comm]
  exact (card_overlap hg hco ht0 hu0 he _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize))

theorem second_nat (hk : 100 ≤ K) (hu : q ≤ 2*K^20) (hJ : J = arcJ K q) :
    (∑ α : ZMod J, (arcOrbit K q α).card ^ 2) ≤ 100 * K^20 * J := by
  let L := width K J
  let P (t : ℕ) := tile J (J/(q*t)) L
  have hq := (Fact.out : q.Prime).pos
  have hcard : (Ts K).card ≤ 2*K^35 := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    have hkp : 0 < K^35 := pow_pos (by omega : 0 < K) _
    omega
  have hcover (α : ZMod J) : (arcOrbit K q α).card ≤ ∑ t ∈ Ts K, if α ∈ P t then 1 else 0 := by
    apply (orbit_cover K q α).trans
    refine sum_le_sum fun t ht => ?_
    obtain ⟨hj,hl⟩ := step_length hk hu hJ ht
    exact hits_card (mem_filter.mp ht).2.pos hj hl (t_coprime hk hu ht) α
  have hdiag (t : ℕ) (ht : t ∈ Ts K) : (P t).card ≤ q*(2*K^35)*L := by
    have hs := (step_length hk hu hJ ht).1
    have hd : 0 < J/(q*t) := Nat.pos_of_ne_zero fun h =>
      NeZero.ne J (hs.trans (by rw [h,zero_mul]))
    apply (card_tile hd (hs.trans (mul_comm _ _)) L).trans
    exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left q (t_upper ht))
  have hoff (t : ℕ) (ht : t ∈ Ts K) (u : ℕ) (hv : u ∈ Ts K) (hne : t ≠ u) :
      (P t ∩ P u).card ≤ q*(L*(2*K^10)) :=
    overlap_bound hk hu hJ ht hv hne
  have hs := sq_cover (Ts K) P (fun α => (arcOrbit K q α).card) _ _ hcover hdiag hoff
  have hk0 : 0 < K := by omega
  have h10 : 0 < K^10 := by positivity
  calc
    _ ≤ _ := hs
    _ ≤ (2*K^35)*((2*K^20)*(2*K^35)*L + (2*K^35)*((2*K^20)*(L*(2*K^10)))) := by
      gcongr
    _ = 8*K^90*L*(1+2*K^10) := by ring
    _ ≤ 8*K^90*L*(3*K^10) := Nat.mul_le_mul_left _ (by omega)
    _ = 24*K^100*L := by ring
    _ ≤ 1600*K^100*L := by gcongr; norm_num
    _ = 100*K^20*(L*(16*K^80)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end ArcTile

theorem arc_second (K q J : ℕ) [Fact q.Prime] [NeZero J] (hK : 100 ≤ K)
    (_hl : K^20 ≤ q) (hu : q ≤ 2*K^20) (hJ : J = arcJ K q) :
    (𝔼 α : ZMod J, cOrb K q α ^ 2) ≤ 100 * (K:ℝ)^20 := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀
    (by exact_mod_cast NeZero.pos J : (0 : ℝ) < J)]
  unfold cOrb
  exact_mod_cast ArcTile.second_nat hK hu hJ

end TFI

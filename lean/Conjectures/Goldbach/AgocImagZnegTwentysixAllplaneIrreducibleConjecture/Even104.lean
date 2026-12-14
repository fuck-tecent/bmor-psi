import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Rough104

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem slot_bound (hj : j ∈ Ico 200 799) :
    (slot j:ℝ) + 39 ≤ 615 * ((1579-(j:ℝ))/400) := by
  have h : (slot j+39) * 400 ≤ 615*(1579-j) := by
    rw [mem_Ico] at hj
    unfold slot
    omega
  have he : ((slot j:ℝ) + 39) * 400 ≤ 615 * ((1579-j:ℕ):ℝ) := by exact_mod_cast h
  have hm : j ≤ 1579 := by rw [mem_Ico] at hj;omega
  rw [Nat.cast_sub hm] at he
  push_cast at he
  linarith

theorem Rich.radius_bound (h : Rich L I) (hl : 0 < L) (hj : j ∈ Ico 200 799)
    (he : rankOf L I = j) :
    ((slot j:ℝ) + 39) * L ≤ 615 * radius L (ell I) := by
  have hu := mul_le_mul_of_nonneg_right (slot_bound hj) hl.le
  have hx := h.log_le hl
  rw [he] at hx
  unfold radius budget
  linarith only [hu,hx]

namespace Setup

variable {z : R} (S : Setup z B)

def removed (L : ℝ) (I : Idl) (c : R) :=
  (S.along L I c).filter (safe (mark z) (band B L))

theorem individual (h : S.Eligible L) (c : R) (hi : Rich L I) (hj : j ∈ Ico 200 799)
    (he : rankOf L I = j) :
    ((S.removed L I c).card:ℝ) ≤ S.target L * (invN I * price j) := by
  have hl : 0 < L := by linarith [h.window.1]
  have hn : 0 ≤ radius L (ell I) := by unfold radius budget; linarith [hi.2]
  have hx := h.finite.fee_le S.threshold (slot_bounds hj).1 (slot_bounds hj).2
    (hi.radius_bound hl hj he)
  have hy := S.positive h.window
  have ha := S.level_along h.window hi.1 c
  have hs := ha.selberg (reg S.threshold L) (weights_nn _ _)
    (mul_nonneg hy.le (invN_nonneg I)) (show 0 ≤ precision L from (exp_pos _).le)
    hn (by unfold radius budget; linarith)
  have hu : precision L * (factor B L)⁻¹^10 ≤ 1/10000 := h.small.trans
    (mul_le_of_le_one_right (by norm_num) (factor_le_one S.threshold _))
  apply hs.trans
  have hp : 0 ≤ S.y L * invN I * factor B L :=
    mul_nonneg (mul_nonneg hy.le (invN_nonneg I)) (factor_pos S.threshold _).le
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hx hu) hp)
  rw [price,target]
  exact le_of_eq (by ring)

end Setup

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

variable {z a : R} {I : Idl} {j : ℕ}
namespace Setup
variable (S : Setup z B)

def screen (L : ℝ) := (S.x L).filter (safe (mark z) (band B L))

def row (L : ℝ) (c : R) (C : Cl) (j : ℕ) :=
  (pile L j C).biUnion (fun I => S.removed L I c)

def excluded (L : ℝ) (c : R) (C : Cl) :=
  (Ico 200 799).biUnion (S.row L c C)

theorem row_bound (h : S.Eligible L) (c : R) (C : Cl) (hj : j ∈ Ico 200 799) :
    ((S.row L c C j).card:ℝ) ≤ S.target L * (massSum L j C * price j) := by
  have hc : ((S.row L c C j).card:ℝ) ≤
      ∑ I ∈ pile L j C, ((S.removed L I c).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply hc.trans
  rw [massSum,sum_mul,mul_sum]
  apply sum_le_sum
  intro I hi
  obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
  exact S.individual h c h₁ hj h₂

theorem excluded_bound (h : S.Eligible L) (h' : Sparse L) (c : R) (C : Cl) :
    ((S.excluded L c C).card:ℝ) ≤ S.target L * (density * (5/2)) := by
  have hc : ((S.excluded L c C).card:ℝ) ≤
      ∑ j ∈ Ico 200 799, ((S.row L c C j).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hd := hc.trans (sum_le_sum (fun _ hj => S.row_bound h c C hj))
  rw [← mul_sum] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (h'.cost C) (S.target_pos h).le)

theorem membership (hl : 0 < L) {c : R} {C : Cl} (ha : a ∈ S.screen L)
    (hi : Rich L I) (hne : I ≠ 1) (hc : cl I = C) (hm : red I a = red I c) :
    a ∈ S.excluded L c C := by
  have hu := hi.rank_le hl
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  exact mem_biUnion.mpr ⟨rankOf L I,mem_Ico.mpr ⟨hi.rank_ge hl hne,by omega⟩,
    mem_biUnion.mpr ⟨I,mem_pile.mpr ⟨hi,rfl,hc⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,hm⟩,h₂⟩⟩⟩

end Setup

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

variable {z a : R} {I : Idl} {j : ℕ}
namespace Setup
variable (S : Setup z B)

theorem survivor (hz : ram ∣ prin z ∨ density ≤ 1/8) (h : S.Eligible L) (hs : Sparse L)
    (hl : 949/1000 * S.target L ≤ S.remaining L L) :
    ∃ a ∈ S.screen L, a ∉ S.excluded L 0 1 ∧
      (¬ram ∣ prin z → a ∉ S.excluded L 0 (cl ram)⁻¹) ∧ a ∉ S.excluded L z 1 := by
  let U := S.excluded L 0 1
  let W := S.excluded L 0 (cl ram)⁻¹
  let T := S.excluded L z 1
  have hc : ((U ∪ W ∪ T).card:ℝ) ≤ (U.card:ℝ) + W.card + T.card := by
    exact_mod_cast (card_union_le (U ∪ W) T).trans (Nat.add_le_add_right (card_union_le U W) _)
  have hu : (U.card:ℝ) ≤ S.target L * (density * (5/2)) := S.excluded_bound h hs _ _
  have hw : (W.card:ℝ) ≤ S.target L * (density * (5/2)) := S.excluded_bound h hs _ _
  have ht : (T.card:ℝ) ≤ S.target L * (density * (5/2)) := S.excluded_bound h hs _ _
  have hpos := S.target_pos h
  rcases hz with hram | hd
  · have htwo : ((U ∪ T).card:ℝ) ≤ (U.card:ℝ) + T.card := by
      exact_mod_cast card_union_le U T
    have less : ((U ∪ T).card:ℝ) < 949/1000 * S.target L := by
      linarith only [htwo,hu,ht,hpos,mul_le_mul_of_nonneg_left density_le hpos.le]
    have sm : (U ∪ T).card < (S.screen L).card := Nat.cast_lt (α := ℝ) |>.mp (less.trans_le hl)
    obtain ⟨a,ha,he⟩ := exists_mem_notMem_of_card_lt_card sm
    rw [mem_union,not_or] at he
    exact ⟨a,ha,he.1,fun hne => (hne hram).elim,he.2⟩
  have hh : ((U ∪ W ∪ T).card:ℝ) < 949/1000 * S.target L := by
    linarith only [hc,hu,hw,ht,hpos,mul_le_mul_of_nonneg_left hd hpos.le]
  have hcard : (U ∪ W ∪ T).card < (S.screen L).card := Nat.cast_lt (α := ℝ) |>.mp (hh.trans_le hl)
  obtain ⟨a,ha,he⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_union,not_or] at he
  exact ⟨a,ha,he.1.1,fun _ => he.1.2,he.2⟩

theorem low_primes (ha : a ∈ S.screen L) :
    (¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a)) ∧
    ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → (¬p ∣ prin a) ∧ (¬p ∣ prin (z-a)) := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp ha
  obtain ⟨h₁,h₂,h₃⟩ := S.small a (mem_pool.mp hx).2
  refine ⟨h₁,h₂,fun p hp hn he => ?_⟩
  rcases le_or_gt (ell p) B with hb|hb
  · exact h₃ p hp hn hb
  have hm := hx' p (mem_band.mpr ⟨hp,hb,he⟩)
  rwa [mark_iff,not_or] at hm

end Setup

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

variable {a z : R} {I J : Idl}

theorem prin_mul (a b : R) : prin (a*b) = prin a * prin b := by
  rw [prin,prin,prin,map_mul,Ideal.span_singleton_mul_span_singleton]

theorem prin_neg (a : R) : prin (-a) = prin a := by
  rw [prin,prin,map_neg,Ideal.span_singleton_neg]

theorem prin_nz (h : a ≠ 0) : prin a ≠ 0 := by
  rw [ne_eq,prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff iso iso.injective).mpr h

theorem prin_unit (a : R) : prin a = 1 ↔ IsUnit a := by
  rw [prin,Ideal.one_eq_top,Ideal.span_singleton_eq_top,isUnit_map_iff]

theorem size_criterion (hn : 1 < (prin a).absNorm) (he : ell (prin a) ≤ 798/100*L)
    (h : ∀ I : Idl, I ∣ prin a → I ≠ 1 → ell I ≤ 399/100*L → cl I = 1 → False) :
    Irreducible a := by
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  constructor
  · intro hu
    rw [(prin_unit _).mpr hu,map_one] at hn
    exact lt_irrefl _ hn
  intro x y hxy
  have h₁ : prin a = prin x * prin y := by rw [hxy,prin_mul]
  have hd : prin x ∣ prin a := ⟨prin y,h₁⟩
  have hd' : prin y ∣ prin a := h₁.symm ▸ dvd_mul_left _ _
  have hx := ne_zero_of_dvd_ne_zero hp hd
  have hy := ne_zero_of_dvd_ne_zero hp hd'
  rw [h₁,ell_mul hx hy] at he
  by_contra! hbad
  rcases le_total (ell (prin x)) (ell (prin y)) with hle | hle
  · exact h _ hd (mt (prin_unit x).mp hbad.1) (by linarith) (cl_span _)
  exact h _ hd' (mt (prin_unit y).mp hbad.2) (by linarith) (cl_span _)

theorem rich_of_screen (hn : J ≠ 0)
    (h₁ : ¬ ram ∣ J)
    (h₂ : ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → ¬p ∣ J)
    (hd : I ∣ J) (he : ell I ≤ 399/100*L) : Rich L I := by
  refine ⟨⟨ne_zero_of_dvd_ne_zero hn hd,fun p hp hv => ?_⟩,he⟩
  apply lt_of_not_ge
  intro hl
  have hw := dvd_trans hv hd
  by_cases hh : p = ram
  · exact h₁ (hh ▸ hw)
  exact h₂ p hp hh hl hw

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem strip_ram {A I : Idl} (hn : A ≠ 0)
    (hr : ¬ram^2 ∣ A)
    (hs : ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → ¬p ∣ A)
    (hd : I ∣ A) (hne : I ≠ 1) (he : ell I ≤ 399/100*L) (hc : cl I = 1) :
    ∃ J : Idl, J ∣ A ∧ J ≠ 1 ∧ Rich L J ∧ (cl J = 1 ∨ cl J = (cl ram)⁻¹) := by
  have hi := ne_zero_of_dvd_ne_zero hn hd
  have key (J : Idl) (hJ : J ∣ I) (h₀ : ¬ram ∣ J) : Rich L J :=
    rich_of_screen (ne_zero_of_dvd_ne_zero hi hJ) h₀
      (fun p hp hu hw hv => hs p hp hu hw (dvd_trans (dvd_trans hv hJ) hd))
      (dvd_refl J) ((ell_mono hJ hi).trans he)
  by_cases hx : ram ∣ I
  · obtain ⟨J,hJ⟩ := hx
    have hu : J ∣ I := by rw [hJ];exact dvd_mul_left _ _
    have hv : J ≠ 1 := by
      intro h
      rw [hJ,h,mul_one] at hc
      exact ram_nonprincipal hc
    have hw : ¬ram ∣ J := by
      intro hf
      apply hr
      apply dvd_trans _ hd
      rw [hJ,sq]
      exact mul_dvd_mul_left _ hf
    refine ⟨J,dvd_trans hu hd,hv,key J hu hw,Or.inr ?_⟩
    rw [hJ,cl_mul ram_nz (ne_zero_of_dvd_ne_zero hi hu)] at hc
    exact (eq_inv_mul_iff_mul_eq.mpr hc).trans (mul_one _)
  exact ⟨I,hd,hne,key I (dvd_refl _) hx,Or.inl hc⟩

theorem principal_height {a : R} (hl : 100000 ≤ L) (ha : a ∈ space L) :
    1 < (prin a).absNorm ∧ ell (prin a) ≤ 798/100*L := by
  have ht := height hl ha (z := 0) (by simp) (by
    simpa using (show 0 < side L from (side_height (by linarith : 1024 ≤ L)).1))
  rw [zero_sub,prin_neg] at ht
  exact ⟨ht.1,(ell_le (nonzero_of_norm (by linarith [ht.1] : 0 < (prin a).absNorm))).mpr ht.2⟩

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

variable {z a : R} {I : Idl} {j : ℕ}
namespace Setup
variable (S : Setup z B)

theorem first_irreducible (h : S.Eligible L) (ha : a ∈ S.screen L)
    (h₁ : a ∉ S.excluded L 0 1) (h₂ : ¬ram ∣ prin z → a ∉ S.excluded L 0 (cl ram)⁻¹) :
    Irreducible a := by
  have hl : 0 < L := by linarith [h.window.1]
  have hx := (mem_pool.mp (mem_filter.mp ha).1).1
  obtain ⟨hn,he⟩ := principal_height h.window.1 hx
  obtain ⟨hr,_,hs⟩ := S.low_primes ha
  apply size_criterion hn he
  intro I hd hne hi hc
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  by_cases hz : ram ∣ prin z
  · have hnr : ¬ ram ∣ prin a := by
      intro he'
      apply (S.low_primes ha).2.1
      rw [← red_iff_dvd,map_sub,(red_iff_dvd ram z).mpr hz,
        (red_iff_dvd ram a).mpr he',sub_zero]
    have hgood := rich_of_screen hp hnr (fun p h hp' ht => (hs p h hp' ht).1) hd hi
    apply h₁ (S.membership hl ha hgood hne hc _)
    rw [map_zero,red_iff_dvd]
    exact hd
  obtain ⟨J,hJ,hJ₁,hJ₂,hJ₃⟩ := strip_ram hp hr (fun p h hp' ht => (hs p h hp' ht).1)
    hd hne hi hc
  have hm : red J a = red J 0 := by rw [map_zero,red_iff_dvd];exact hJ
  rcases hJ₃ with hu|hu
  · exact h₁ (S.membership hl ha hJ₂ hJ₁ hu hm)
  exact h₂ hz (S.membership hl ha hJ₂ hJ₁ hu hm)

theorem second_irreducible (h : S.Eligible L) (ha : a ∈ S.screen L)
    (h₁ : a ∉ S.excluded L z 1)
    (hz : |z.re| ≤ (side L:ℤ)) (hz' : |z.im| < (side L:ℤ)) :
    Irreducible (z-a) := by
  have hl : 0 < L := by linarith [h.window.1]
  have hx := (mem_pool.mp (mem_filter.mp ha).1).1
  obtain ⟨hn,he⟩ := height h.window.1 hx hz hz'
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  obtain ⟨_,hr,hs⟩ := S.low_primes ha
  apply size_criterion hn ((ell_le hp).mpr he)
  intro I hd hne hi hc
  have hu := rich_of_screen hp hr (fun p h hp' ht => (hs p h hp' ht).2) hd hi
  apply h₁ (S.membership hl ha hu hne hc _)
  rw [← red_iff_dvd,map_sub,sub_eq_zero] at hd
  exact hd.symm

end Setup

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem room_for (z : R) :
    ∀ᶠ L in atTop, |z.re| ≤ (side L:ℤ) ∧ |z.im| < (side L:ℤ) := by
  filter_upwards [side_unbounded.eventually (eventually_ge_atTop z.re.natAbs),
    side_unbounded.eventually (eventually_gt_atTop z.im.natAbs)] with L hr hi
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact ⟨by exact_mod_cast hr,by exact_mod_cast hi⟩

theorem represent_nonzero (z : R) (hz : z ≠ 0) (hc : ram ∣ prin z ∨ density ≤ 1/8) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u + v = z := by
  obtain ⟨B,hb,hs,he⟩ :=
    (base_large.and (stable_large.and (eventually_ge_atTop (ell (prin z))))).exists
  obtain ⟨S⟩ := setup_exists (prin_nz hz) (by linarith [hb.big] : 2 ≤ B) he
  obtain ⟨L,hl,hsp,h₁,h₂,h₃⟩ :=
    ((S.eligible hb).and (sparse.and ((S.lower hb hs).and (room_for z)))).exists
  obtain ⟨a,ha,hu,hv,hw⟩ := S.survivor hc hl hsp h₁
  exact ⟨a,z-a,S.first_irreducible hl ha hu hv,S.second_irreducible hl ha hw h₂ h₃,
    by rw [add_sub_cancel]⟩

theorem even_ram (z : R) (he : Even z.re) : ram ∣ prin z := by
  rw [Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem,
    ram,rootId,RingHom.mem_ker,residue_iso,mul_zero,add_zero]
  obtain ⟨t,ht⟩ := he
  rw [ht,Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem representation_even (z : R) (he : Even z.re) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u + v = z := by
  by_cases hz : z = 0
  · obtain ⟨a,_,ha,_,_⟩ := represent_nonzero 2 (by decide) (.inl (even_ram 2 (by simp)))
    have h : Associated a (-a) := ⟨(-1 : Rˣ),by simp⟩
    exact ⟨a,-a,ha,h.irreducible ha,by rw [add_neg_cancel,hz]⟩
  exact represent_nonzero z hz (.inl (even_ram z he))

end Disc104
end

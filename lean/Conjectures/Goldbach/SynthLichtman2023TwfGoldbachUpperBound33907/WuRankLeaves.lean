import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuRankMove
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuRankBins
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProfiles
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafSizes

/-!
SPDX-License-Identifier: Apache-2.0

The initial segment has already been packed. In the unshifted cases the
remainder consists of very small primes, and the square constraint
suffices at either sign. In a shifted case there is strict slack between
the requested exponent and the available level. Spend just that slack
on dyadic rounding and use the cubic upper constraint.
-/
noncomputable section
namespace WuChen.Rank
open Mesh WuChen.Tree Pack Filter
open WangS1.Split (room_of_prefix)
open WangS2.Bins (Allowed wideGate)
open WangS4.Pack (UpperData)
open scoped Classical

variable {n i r : ℕ} {xs : List ℕ} {v : Fin r → ℝ} {ν z d : ℝ} {t : Bool}

theorem lifted_allowed (hv : ∀ i, 0 ≤ v i) (hν : ν ≤ 1/2) {A : ℝ}
    (hs : mass (top n) xs + A ≤ 58249/100000)
    (ht : mass v (List.finRange r) ≤ A)
    (hf : WangS3.Geometry.Flexible (Sum.elim (top n) v)
      (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) 0 ν) :
    Allowed wideGate (Sum.elim (top n) v)
      (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ν := by
  let w := Sum.elim (top n) v
  have hi : w ∘ Sum.inl = top n := rfl
  have hj : w ∘ Sum.inr = v := rfl
  intro _
  refine WangS2.Repair.flexible_wide ?_ hν ?_ hf
  · rintro (j|j)
    · exact top_nonneg _ _
    exact hv _
  change mass w (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ≤ _
  rw [mass_append,mass_map hi,mass_map hj]
  exact (add_le_add le_rfl ht).trans hs

theorem easy_case (s : Active n xs) (hl : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hz : z ≤ h) (hv : Suffix r v (left n xs + 1/100000) (z+(1/100000)/2) t) :
    Allowed wideGate (Sum.elim (top n) v)
      (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ν := by
  let w := Sum.elim (top n) v
  have hi : w ∘ Sum.inl = top n := rfl
  have hj : w ∘ Sum.inr = v := rfl
  have hc := lift_packed (s.clear.packed s.box hl) hi
  have hr := lift_room (room_of_prefix hv.square) hj
  have hm : mass (top n) xs + (left n xs + 1/100000) ≤ 58246/100000 := by
    unfold left D
    linarith
  have hp := pack_small hc hr (by rw [mass_map hi]; exact hm) (by
    intro j hmem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hmem
    change v y ≤ _
    unfold h at hz
    linarith only [hv.cap y,hz])
  refine lifted_allowed hv.pos hu (hm.trans (by norm_num)) hv.total ?_
  exact WangS3.Geometry.Packed.flexible (m := 0) hp

theorem paid_case (s : Active n xs) (hi : i ∈ Tree.next n xs) (hc : Charge (top n) xs i)
    (hl : 333/1000 ≤ ν) (hu : ν ≤ 1/2) (hv : Suffix r v (budget n xs i) z true) :
    Allowed wideGate (Sum.elim (top n) v)
      ((xs ++ [i]).map Sum.inl ++ (List.finRange r).map Sum.inr) ν := by
  let w := Sum.elim (top n) v
  have hx : w ∘ Sum.inl = top n := rfl
  have hy : w ∘ Sum.inr = v := rfl
  have hbox := s.frame_snoc hi
  have hm : mass (top n) (xs ++ [i]) + budget n xs i ≤ 58249/100000 :=
    level_total hbox rfl le_rfl
  have hb : Ready (top n) (xs ++ [i]) ν (budget n xs i) :=
    hc.ready hbox s.clear hl rfl le_rfl
  refine lifted_allowed hv.pos hu hm hv.total ?_
  exact attach_elastic (lift_elastic hb.elastic hx) (lift_upper (hv.upper rfl) hy)
    hb.small hb.total (by rw [mass_map hx]) hb.slack

theorem ordinary (s : Active n xs) (hz : 0 < z) (hz' : z ≤ h)
    (hd : 2*z ≤ left n xs) (t : Bool) : AllowsRanks n xs (left n xs) z t := by
  intro η hη _ R _
  filter_upwards [suffix_eventually (t := t) R hη hz hd
    (by norm_num : (0:ℝ) < 1/100000)] with k hk N hN hNk r hr j hj ν hl hu
  exact easy_case s hl hu hz' (hk N hN hNk r hr j hj)

theorem shifted (s : Active n xs) (hi : i ∈ Tree.next n xs) (hc : Charge (top n) xs i)
    (hd : d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i)) :
    AllowsRanks n (xs ++ [i]) d (budget n xs i/3) true := by
  intro η hη _ R _
  have hz : 0 < budget n xs i/3 := by linarith only [(Leaf.shifted_size s hi hc).lower]
  filter_upwards [suffix_eventually (t := true) R hη hz hd.1.le (sub_pos.mpr hd.2)]
    with k hk N hN hNk r hr j hj ν hl hu
  have hv := hk N hN hNk r hr j hj
  rw [show d + (budget n xs i-d) = budget n xs i by ring] at hv
  exact paid_case s hi hc hl hu hv

end WuChen.Rank
end

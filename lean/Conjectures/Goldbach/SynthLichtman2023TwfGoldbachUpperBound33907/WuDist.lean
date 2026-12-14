import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSplitDef
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafDist
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangDistribution
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-!
SPDX-License-Identifier: Apache-2.0

Adapted by Tazocin from Goldbach-Proofs, Apache-2.0,
PortWangSieveS2SecondCutoffBaseLower/Weights.lean, AP and Repair,
revision acd786e73c02e7cfeba4e7cda998230a839c7413.
The marked factor is now an arbitrary finite path. Its three signed
terms are estimated separately, so the degrees of the two factorization
certificates need not coincide.
-/
noncomputable section
namespace WuChen
open Finset Filter Dyadic2k.RI
open WangSieve hiding mark
open WangS7 (Shape FourChoice FlexSplit LowerAt SmallDivisors hbMax)
open FIGold (upperSum)
open Mesh (mark leafLevel leafUpper leafLower)
open scoped Classical

def LeafProgressions (sh : Shape) : Prop :=
  ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ k : ℕ in atTop, LowerAt (FourChoice sh) J k δ

namespace Dist
variable {sh : Shape} {k J n N : ℕ} {xs : List ℕ} {d z η δ : ℝ}

private theorem level_bound (hz : 0 < z) (hd : 2*z ≤ d)
    (hm : (xs.map (Mesh.top n)).sum + d ≤ 58249/100000) (hN : 1 ≤ N) (hu : N ≤ 2^k) :
    leafLevel n N xs d ≤ hbMax k := by
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn'
  have hs : 0 ≤ (xs.map (Mesh.top n)).sum := by
    refine List.sum_nonneg (fun x hx => ?_)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    unfold Mesh.top Mesh.step
    positivity
  unfold leafLevel hbMax smallLevel
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (N:ℝ)^(xs.map (Mesh.top n)).sum * ((N:ℝ)^(1/100000:ℝ) * (N:ℝ)^d) :=
      mul_le_mul (Nat.floor_le (by positivity))
        (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (N:ℝ)^((xs.map (Mesh.top n)).sum + (1/100000+d)) := by
      rw [Real.rpow_add hp,Real.rpow_add hp]
    _ ≤ ((2^k:ℕ):ℝ)^((xs.map (Mesh.top n)).sum + (1/100000+d)) :=
      Real.rpow_le_rpow hp.le hn (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hn'.trans hn)
      (by unfold WangS7.limit; linarith)

private theorem mass_extend {B D : ℕ} {w : ArithmeticFunction ℝ}
    (hs : Supported B w) (hBD : B ≤ D) : oddTotientMass B w = oddTotientMass D w := by
  apply sum_subset
  · intro r hr
    obtain ⟨hi,ho⟩ := mem_filter.mp hr
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,h₁.trans hBD⟩,ho⟩
  · intro r hr hn
    have h₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hw := hs r (fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,h.2⟩,h.1⟩))
    rw [hw,zero_div]

private theorem split_neg {w : ArithmeticFunction ℝ}
    (hf : FlexSplit (FourChoice sh) J k (↑w : ℕ → ℝ)) :
    FlexSplit (FourChoice sh) J k (↑(-w) : ℕ → ℝ) := by
  intro ν hν hν'
  obtain ⟨m,c,α,β,hc,hα,he⟩ := hf ν hν hν'
  refine ⟨m,fun i => -c i,α,β,by simpa only [abs_neg],hα,?_⟩
  intro r hr
  simp only [neg_apply,he _ hr,neg_mul,Finset.sum_neg_distrib]

private theorem two_sided {w : ArithmeticFunction ℝ} {B : ℕ}
    (h : LowerAt (FourChoice sh) J k δ)
    (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hB : B ≤ hbMax k) (hs : Supported B w) (hc : ∀ r, w r ≠ 0 → N.Coprime r)
    (hb : SmallDivisors w) (hf : FlexSplit (FourChoice sh) J k (↑w : ℕ → ℝ)) :
    (N:ℝ) * oddTotientMass B w ≤ upperSum N w + δ*base N ∧
    upperSum N w ≤ (N:ℝ) * oddTotientMass B w + δ*base N := by
  rw [mass_extend hs hB]
  have hsup : Supported (hbMax k) w := fun r hr => hs r
    (fun he => hr ⟨he.1,he.2.trans hB⟩)
  refine ⟨h N hev hl hu w hsup hc hb hf,?_⟩
  have hsn : Supported (hbMax k) (-w) := fun r hr => by
    rw [neg_apply,hsup r hr,neg_zero]
  have hcn : ∀ r, (-w) r ≠ 0 → N.Coprime r := by
    intro r hr
    rw [neg_apply,neg_ne_zero] at hr
    exact hc r hr
  have hbn : SmallDivisors (-w) := by
    obtain ⟨j,hj,hj'⟩ := hb
    exact ⟨j,hj,fun r => by rw [neg_apply,abs_neg]; exact hj' r⟩
  have hneg := h N hev hl hu (-w) hsn hcn hbn (split_neg hf)
  have hm : oddTotientMass (hbMax k) (-w) = - oddTotientMass (hbMax k) w := by
    simp only [oddTotientMass,neg_apply,neg_div,sum_neg_distrib]
  have hsum : upperSum N (-w) = -upperSum N w := by
    simp only [upperSum,divisorSum,neg_apply,mul_neg,sum_neg_distrib]
  rw [hm,hsum] at hneg
  linarith only [hneg]

def term (n N : ℕ) (xs : List ℕ) (η z d : ℝ) (t : Bool) (seed : ArithmeticFunction ℝ) :=
  mark n N xs * (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ t)

private theorem inputs (hN : 1 ≤ N) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ Mesh.bot n i)
    (hη : η ≤ z) {seed : ArithmeticFunction ℝ} (hs : Seed η N seed) (d : ℝ) (t : Bool) :
    Supported (leafLevel n N xs d) (term n N xs η z d t seed) ∧
    (∀ r, term n N xs η z d t seed r ≠ 0 → N.Coprime r) ∧
    SmallDivisors (term n N xs η z d t seed) := by
  cases t with
  | true =>
    exact ⟨Mesh.leafUpper_support hN hs le_rfl,
      fun _ hr => Mesh.leafUpper_coprime hN hη hs hr,
      ⟨3, le_rfl, Mesh.leafUpper_bounded hN hn hx hη hs⟩⟩
  | false =>
    have he : term n N xs η z d false seed = leafLower n N xs η z d seed seed := by
      simp only [term,leafLower,presievedLower,sub_self,zero_mul,add_zero]
    rw [he]
    exact ⟨Mesh.leafLower_support hN hs hs le_rfl,
      fun _ hr => Mesh.leafLower_coprime hN hη hs hs hr,
      ⟨3,le_rfl,Mesh.leafLower_bounded hN hn hx hη hs hs⟩⟩

theorem term_bounds {t : Bool} (hap : LeafProgressions sh)
    (hz : 0 < z) (hd : 2*z ≤ d) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ Mesh.bot n i)
    (hm : (xs.map (Mesh.top n)).sum + d ≤ 58249/100000)
    (ht : Separates sh n xs d z t) (hδ : 0 < δ) (hη : 0 < η) (hη' : η < min z (1/100000)) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
      let w := term n N xs η z d t seed
      (N:ℝ) * oddTotientMass (leafLevel n N xs d) w ≤ upperSum N w + δ*base N ∧
      upperSum N w ≤ (N:ℝ) * oddTotientMass (leafLevel n N xs d) w + δ*base N := by
  obtain ⟨J,hJ⟩ := ht η hη hη'
  apply eventually_of_block
  filter_upwards [hJ,hap J δ hδ,eventually_on_block (eventually_ge_atTop (1:ℕ))]
    with k hsplit hap' hl N hlo hhi hev seed hs
  have hN := hl N hlo
  have hηz := hη'.le.trans (min_le_left _ _)
  obtain ⟨hsup,hc,hb⟩ := inputs hN hn hx hηz hs d t
  exact two_sided hap' hev hlo hhi (level_bound hz hd hm hN hhi) hsup hc hb
    (hsplit N hlo hhi seed hs)

theorem join {M : ℕ} {x y w : ArithmeticFunction ℝ}
    (hx : (N:ℝ) * oddTotientMass M x ≤ upperSum N x + δ/3*base N)
    (hy : (N:ℝ) * oddTotientMass M y ≤ upperSum N y + δ/3*base N)
    (hw : upperSum N w ≤ (N:ℝ) * oddTotientMass M w + δ/3*base N) :
    (N:ℝ) * oddTotientMass M (x + (y - w)) - δ*base N ≤ upperSum N (x + (y-w)) := by
  have hmass : oddTotientMass M (x + (y-w)) =
      oddTotientMass M x + (oddTotientMass M y - oddTotientMass M w) := by
    simp only [oddTotientMass, add_apply, sub_apply, add_div, sub_div, sum_add_distrib,
      sum_sub_distrib]
  have hsum : upperSum N (x + (y-w)) = upperSum N x + (upperSum N y - upperSum N w) := by
    simp only [upperSum,divisorSum,add_apply,sub_apply,sum_add_distrib,sum_sub_distrib,mul_add,
      mul_sub]
  rw [hmass,hsum]
  linarith only [hx,hy,hw]

end Dist

variable {sh : Shape} {n : ℕ} {xs : List ℕ} {d z : ℝ}

theorem dist_upper (hap : LeafProgressions sh)
    (hz : 0 < z) (hd : 2*z ≤ d) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ Mesh.bot n i)
    (hm : (xs.map (Mesh.top n)).sum + d ≤ 58249/100000)
    (ht : Separates sh n xs d z true) : Leaf.DistUpper n xs d z := by
  intro ε hε η hη hη'
  filter_upwards [Dist.term_bounds hap hz hd hn hx hm ht hε hη hη'] with N hs hev aU hu
  exact (hs hev aU hu).2

theorem dist_lower (hap : LeafProgressions sh)
    (hz : 0 < z) (hd : 2*z ≤ d) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ Mesh.bot n i)
    (hm : (xs.map (Mesh.top n)).sum + d ≤ 58249/100000)
    (ht : Separates sh n xs d z true) (hf : Separates sh n xs d z false) :
    Leaf.DistLower n xs d z := by
  intro ε hε η hη hη'
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [Dist.term_bounds hap hz hd hn hx hm ht hδ hη hη',
    Dist.term_bounds hap hz hd hn hx hm hf hδ hη hη'] with N htrue hfalse hev aL aU hl hu
  dsimp only [leafLower,presievedLower]
  rw [sub_mul,mul_add,mul_sub]
  exact Dist.join (hfalse hev aU hu).1 (htrue hev aL hl).1 (htrue hev aU hu).2

end WuChen
end

import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Core
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBounds

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Tiling.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- TileBounds -/
section

/-!
Refine the product windows of PortWangRefinedOccupationAsymptoticUpperPremise.TileBounds
(Goldbach-Proofs contributors, Apache-2.0). We retain the first coordinate
constraint and use the smaller threshold in the lower end window.
-/
open Filter EXBrick
open Finset (mem_Ioc mem_filter mem_union)
open private EXBrick.Tile.point_band EXBrick.Tile.val_ratio from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBounds
namespace Wedge717

variable {k L n : ℕ} {b : Brick 2} {q : Fin 2 → ℕ}

private theorem sides (hq : q ∈ b.points L) (i : Fin 2) :
    (b.lo i : ℝ) ≤ q i ∧ (q i : ℝ) ≤ b.hi i := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq i)).1
  exact ⟨Nat.cast_le.mpr h₁.le,Nat.cast_le.mpr h₂⟩

private theorem witness_bounds (hL : 0 < (L : ℝ)) (hq : q ∈ kept L n) :
    (L:ℝ)^(α - Grid.step n / 2) ≤ q 0 ∧ (q 0:ℝ) ≤ (L:ℝ)^(1/2:ℝ) ∧
      (q 1:ℝ) ≤ (L:ℝ)^(1-α) := by
  obtain ⟨hr,hβ,hle⟩ := mem_filter.mp hq
  obtain ⟨hs,hl,_⟩ := mem_filter.mp hr
  have hu : (val q:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp hs).2.1.le
  rw [val,Fin.prod_univ_two,Nat.cast_mul] at hu hl
  have hle' : (q 0:ℝ) ≤ q 1 := Nat.cast_le.mpr hle
  have hp : 0 < (q 1:ℝ) :=
    lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hβ.trans_le hle')
  have h₁ : (q 1:ℝ) ≤ (L:ℝ)^(1-α) := by
    rw [show 1-α = (β+1)⁻¹ by norm_num [α,β]]
    apply (Real.le_rpow_inv_iff_of_pos hp.le hL.le (by norm_num [β])).mpr
    rw [Real.rpow_add hp, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hβ.le hp.le).trans hu
  refine ⟨?_,?_,h₁⟩
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL (1-α))
    rw [← Real.rpow_add hL, show α-Grid.step n/2+(1-α) = 1-Grid.step n/2 by ring]
    exact hl.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  · rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hL.le (by norm_num)).mpr
    rw [Real.rpow_two, sq]
    exact (mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg _)).trans hu

private theorem coordinate_bounds (hL : (1:ℝ) ≤ L)
    (hg : (2:ℝ) ≤ (L:ℝ)^(Grid.step n/2))
    (hf : Tile.Fine b (2^k)) (hq : q ∈ kept L n) (hm : q ∈ b.points L) :
    (∀ i, (L:ℝ)^(α - Grid.step n) ≤ b.lo i) ∧
    (∀ i, (b.hi i:ℝ) ≤ (L:ℝ)^(1-α+Grid.step n/2)) ∧
    (b.hi 0:ℝ) ≤ (L:ℝ)^(1/2+Grid.step n/2) := by
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨h₀,hhalf,h₁⟩ := witness_bounds hL₀ hq
  have hle : (q 0:ℝ) ≤ q 1 := Nat.cast_le.mpr (mem_filter.mp hq).2.2
  have hrat (i) : (b.hi i:ℝ) ≤ (b.lo i:ℝ) * (L:ℝ)^(Grid.step n/2) := by
    rw [mul_comm]
    exact (hf.ratio i).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (1.000002:ℝ) ≤ 2).trans hg) (Nat.cast_nonneg _))
  have upper (i : Fin 2) {u : ℝ} (hu : (q i:ℝ) ≤ (L:ℝ)^u) :
      (b.hi i:ℝ) ≤ (L:ℝ)^(u+Grid.step n/2) := by
    rw [Real.rpow_add hL₀]
    exact (hrat i).trans (mul_le_mul_of_nonneg_right
      ((sides hm i).1.trans hu) (by positivity))
  refine ⟨fun i => ?_,fun i => upper i ?_,upper 0 hhalf⟩
  · have hl : (q 0:ℝ) ≤ q i := by fin_cases i; exact le_rfl; exact hle
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL₀ (Grid.step n/2))
    rw [← Real.rpow_add hL₀, show α-Grid.step n+Grid.step n/2 = α-Grid.step n/2 by ring]
    exact h₀.trans (hl.trans ((sides hm i).2.trans (hrat i)))
  · have hu : (q i:ℝ) ≤ q 1 := by fin_cases i; exact hle; exact le_rfl
    exact hu.trans h₁

private theorem balanced_strip (s : BB.Blocks.Site k L) (hz : 0 < Grid.step n)
    (hz' : Grid.step n ≤ 0.001) (hg : (2:ℝ) ≤ (L:ℝ)^(Grid.step n/2))
    (hf : Tile.Fine b (2^k)) (hq : q ∈ kept L n) (hm : q ∈ b.points L)
    (hw : b.points L ⊆ window g L 0 1.0001 n) :
    Balanced b (2^k) ∧ b.points L ⊆ strip L 0 1.0001 n := by
  have hL : (1:ℝ) ≤ L := Nat.one_le_cast.mpr s.pos
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0.4175 ≤ α := by norm_num [α,β]
  obtain ⟨hl,hu,hu₀⟩ := coordinate_bounds hL hg hf hq hm
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun p hp => ?_⟩
  · have hlow : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
    have htwo : (2:ℝ)^(0.415:ℝ) ≤ (L:ℝ)^(Grid.step n/2) :=
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (0.415:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hg
    refine (Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0:ℝ) ≤ 0.415)).trans ?_
    rw [Real.mul_rpow (by norm_num) hL₀.le]
    refine (mul_le_mul_of_nonneg_right htwo (by positivity)).trans ?_
    rw [← Real.rpow_add hL₀]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans (hl i)
  · refine (hu i).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hL
      (by linarith : 1-α+Grid.step n/2 ≤ 0.585)).trans
      (Real.rpow_le_rpow hL₀.le (Nat.cast_le.mpr s.high) (by norm_num))
  · obtain ⟨h₁,h₂⟩ := sides hp 0
    refine mem_filter.mpr ⟨hw hp,?_,?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans ((hl 0).trans h₁)
    · exact (h₂.trans hu₀).trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

private theorem far_strip (s : BB.Blocks.Site k L) (hf : Tile.Fine b (2^k))
    (hw : b.points L ⊆ strip L 0 1.0001 n) (hn : ¬ Inner b (2^k) L) :
    b.points L ⊆ outer L n := by
  intro p hp
  obtain ⟨hw',hcoords⟩ := mem_filter.mp (hw hp)
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := mem_filter.mp hw'
  obtain ⟨hpl,hpu⟩ := EXBrick.Tile.point_band hp
  have hratio := EXBrick.Tile.val_ratio (by decide) hf
  have hL : (0:ℝ) < L := by exact_mod_cast s.pos
  by_cases hbot : 2^k ≤ 120000 * val b.lo
  · have htop : 999*L < 1000 * val b.hi := lt_of_not_ge fun h => hn ⟨hbot,h⟩
    have htop' : 999 * (L:ℝ) < 1000 * (val b.hi:ℝ) := by exact_mod_cast htop
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨hp₁,hp₂,?_,hp₄⟩,hcoords⟩))
    linarith only [htop',hratio,hpl,hL]
  · have hbot' : 120000 * (val b.lo:ℝ) < 2 * (L:ℝ) := by
      exact_mod_cast (lt_of_not_ge hbot).trans_le s.low
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr
      ⟨hp₁,hp₂,hp₃,?_⟩,hcoords⟩))
    linarith only [hbot',hratio,hpu,hL]

theorem tile_bounds : ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ L, BB.Blocks.Site k L → ∀ t ∈ selected k L n,
      let b := Tile.tile g L t
      b.Valid (2^k) ∧ Balanced b (2^k) ∧ b.points L ⊆ strip L 0 1.0001 n ∧
        (¬ Inner b (2^k) L → b.points L ⊆ outer L n) := by
  filter_upwards [eventually_ge_atTop 1000] with n hn
  have hn' : 0 < n := by omega
  have hz : 0 < Grid.step n := by unfold Grid.step; positivity
  have hz' : Grid.step n ≤ 0.001 := by
    rw [Grid.step,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith [show (1000:ℝ) ≤ n by exact_mod_cast hn]
  have ht : ∀ᶠ L : ℕ in atTop, 2 ≤ (L:ℝ)^(Grid.step n / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < Grid.step n / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [Tile.tile_fine,Tile.tile_bounds hn',WangSieve.eventually_on_block ht] with
    k hf hb hg L s t ht'
  obtain ⟨hit,q,hq,hm⟩ := mem_filter.mp ht'
  have h4 : ∀ i, g i ≤ 4 := fun _ => le_rfl
  have hf' := hf L s h4 (t := t) ⟨q,hm⟩
  obtain ⟨hv,hw,_⟩ := hb L s (by decide : 2 ≤ 11) h4 t
    (mem_filter.mpr ⟨hit,q,(mem_filter.mp hq).1,hm⟩)
  obtain ⟨hbal,hstrip⟩ := balanced_strip s hz hz' (hg L s.low) hf' hq hm hw
  exact ⟨hv,hbal,hstrip,far_strip s hf' hstrip⟩

end Wedge717

end

/- TileSum -/
section

/-!
Adapted from the Goldbach-Proofs contributors' #3103 module
PortWangRefinedOccupationAsymptoticUpperPremise.TileSum (Apache-2.0).
The full strip is charged once. Only tiles outside the inner range pay
the extra charge, and their disjoint union lies in the outer strip.
-/

open Finset Filter EXBrick
open EXBrick.Tile (tile indices mem_tile index cover)
open scoped Classical
noncomputable section
namespace Wedge717

variable {k L n : ℕ}

private lemma points_sum_le {T V : Finset (Fin 2 → ℕ)}
    (hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (h : ∀ t ∈ T, (tile g L t).points L ⊆ V) :
    (∑ t ∈ T, ((tile g L t).points L).card : ℝ) ≤ V.card := by
  have hc := card_le_card (biUnion_subset.mpr h)
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

private lemma bill_sum {T : Finset (Fin 2 → ℕ)}
    (hb : PerBrick k L) (ht : T ⊆ indices 2 k)
    (hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (hv : ∀ t ∈ T, let b := tile g L t
      b.Valid (2^k) ∧ Balanced b (2^k) ∧ b.points L ⊆ strip L 0 1.0001 n ∧
        (¬ Inner b (2^k) L → b.points L ⊆ outer L n)) :
    (∑ t ∈ T, (((tile g L t).candidates L).card:ℝ)) ≤
      charge L n + ((indices 2 k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  let D (t : Fin 2 → ℕ) := Inner (tile g L t) (2^k) L
  let W (t : Fin 2 → ℕ) : ℝ := ((tile g L t).points L).card
  let E := T.filter (fun t => ¬ D t)
  have hE : E ⊆ T := filter_subset _ _
  have hw : (∑ t ∈ T, W t) ≤ (strip L 0 1.0001 n).card :=
    points_sum_le hd fun t h => (hv t h).2.2.1
  have he : (∑ t ∈ E, W t) ≤ (outer L n).card := by
    refine points_sum_le (L:=L) (T:=E) ?_ ?_
    · exact fun _ hi _ hj => hd (hE hi) (hE hj)
    · exact fun t h => (hv t (hE h)).2.2.2 (mem_filter.mp h).2
  have hprice : 0 ≤ brPrice L :=
    div_nonneg (le_trans (by norm_num) (WangSieve.sing_half L)) (Real.log_natCast_nonneg L)
  have hsave := BB.Blocks.save_nonneg (2^k) 30
  calc
    _ ≤ brPrice L * (6.778 * (∑ t ∈ T, W t) + 2.222 * (∑ t ∈ E, W t)) +
        (T.card:ℝ) * Wang2.Pack.save (2^k) 30 := by
      rw [show (T.card:ℝ) * Wang2.Pack.save (2^k) 30 =
        ∑ _ ∈ T, Wang2.Pack.save (2^k) 30 by rw [sum_const,nsmul_eq_mul]]
      unfold E
      rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun t h => (hb _ (hv t h).1 (hv t h).2.1).trans_eq ?_
      change (6.778 + (if D t then 0 else 2.222)) * brPrice L * W t + _ = _
      by_cases hc : D t <;> simp only [hc, ite_true, not_true, ite_false, not_false_eq_true] <;> ring
    _ ≤ _ := by
      unfold charge
      gcongr

theorem kept_bound
    (hb : ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → PerBrick k L) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ((kept L n).card : ℝ) ≤ charge L n +
        ((EXBrick.Tile.indices 2 k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  filter_upwards [tile_bounds] with n hn
  filter_upwards [hb, hn] with k hbrick hbounds L hL
  let T := selected k L n
  have hg : ∀ j, g j ≤ 4 := fun _ => le_rfl
  have hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu ((mem_tile.mp ht).2.symm.trans (mem_tile.mp hu).2)
  have hsub : kept L n ⊆ T.biUnion (fun t => (tile g L t).candidates L) := by
    intro q hq
    obtain ⟨hs,_,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨hq',h₁,h₂⟩ := mem_filter.mp hs
    let t := fun j => index (q j)
    have hm : q ∈ (tile g L t).points L := mem_tile.mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover hg hL hq',q,hq,hm⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,h₁,h₂,hp⟩⟩
  refine le_trans ?_ (bill_sum (hbrick L hL) (filter_subset _ _) hd (hbounds L hL))
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

end Wedge717
end

end

/- Edge -/
section

/-! Boundary loss for ordered balanced pairs. The final logarithmic estimate
is adapted from the Goldbach-Proofs contributors' #3103 module
PortWangRefinedOccupationAsymptoticUpperPremise.TileSmall (Apache-2.0). -/

open Finset Filter EXBrick Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace Wedge717

variable {L n p r q : ℕ}

private theorem small_factor {z : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hz : z.Prime) (h : r ≤ q) (hd : z ∣ r*q) : r ≤ z := by
  rcases hz.dvd_mul.mp hd with hu|hu
  · exact ((Nat.prime_dvd_prime_iff_eq hz hr).mp hu).ge
  · exact h.trans ((Nat.prime_dvd_prime_iff_eq hz hq).mp hu).ge

private theorem unique_pair (L : ℕ) : Set.InjOn Prod.fst (excluded L : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨p,r,q⟩ h ⟨p',r',q'⟩ h' he
  change p = p' at he
  subst p'
  obtain ⟨_,_,hr,hq,hs,_,ho⟩ := mem_filter.mp h
  obtain ⟨_,_,hr',hq',hs',_,ho'⟩ := mem_filter.mp h'
  have heq : r*q = r'*q' := Nat.add_left_cancel (hs.trans hs'.symm)
  have he₁ := small_factor hr hq hr' ho (heq.symm ▸ dvd_mul_right r' q')
  have he₂ := small_factor hr' hq' hr ho' (heq ▸ dvd_mul_right r q)
  obtain rfl := le_antisymm he₁ he₂
  obtain rfl := Nat.eq_of_mul_eq_mul_left hr.pos heq
  rfl

private theorem wide_pairs (hL : (1:ℝ) < L) (hn : 5 ≤ n)
    (hq : q.Prime) (hprod : r*q < L)
    (hbal : (q:ℝ)^β < r) (hl : (L:ℝ)^(1 - Grid.step n/2) ≤ ((r*q:ℕ):ℝ)) :
    (L:ℝ)^(0.29:ℝ) ≤ r ∧ (q:ℝ) < (L:ℝ)^(0.6:ℝ) := by
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hL₀ : (0:ℝ) < L := by linarith
  have hprod' : (r:ℝ)*q < L := by exact_mod_cast hprod
  have hb : (q:ℝ) < (L:ℝ)^(0.6:ℝ) := by
    by_contra! he
    have h₁ : (L:ℝ) ≤ (L:ℝ)^((0.6:ℝ)*(β+1)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL.le
        (show (1:ℝ) ≤ 0.6*(β+1) by norm_num [β])
    rw [Real.rpow_mul hL₀.le] at h₁
    have h₂ := h₁.trans (Real.rpow_le_rpow (by positivity) he (by norm_num [β]))
    rw [Real.rpow_add hq₀,Real.rpow_one] at h₂
    exact (lt_irrefl (L:ℝ)) ((h₂.trans_lt (mul_lt_mul_of_pos_right hbal hq₀)).trans hprod')
  refine ⟨?_,hb⟩
  have hstep : Grid.step n ≤ 1/5 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  rw [Nat.cast_mul] at hl
  apply le_of_mul_le_mul_right _ hq₀
  calc
    _ ≤ (L:ℝ)^(0.29:ℝ) * (L:ℝ)^(0.6:ℝ) :=
      mul_le_mul_of_nonneg_left hb.le (by positivity)
    _ = (L:ℝ)^((0.29:ℝ)+0.6) := (Real.rpow_add hL₀ _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith :
      (0.29:ℝ) + 0.6 ≤ 1 - Grid.step n/2)).trans hl

private def encode (z : ℕ × ℕ × ℕ) : Fin 2 → ℕ := ![z.2.1,z.2.2]

private theorem mem_kept (hL : (1:ℝ) < L) (hn : 5 ≤ n) (h : (p,r,q) ∈ excluded L)
    (hl : (L:ℝ)^(1 - Grid.step n/2) ≤ ((r*q:ℕ):ℝ)) (hp' : (L:ℝ)^(0.7:ℝ) ≤ p) :
    encode (p,r,q) ∈ kept L n := by
  obtain ⟨hm,hp,hr,hq,hs,hbal,ho⟩ := mem_filter.mp h
  have hlt : r*q < L := by have := hp.pos; omega
  have he : L - r*q = p := by omega
  obtain ⟨hmin,hmax⟩ := wide_pairs hL hn hq hlt hbal hl
  have hqp : q < p := Nat.cast_lt (α := ℝ) |>.mp <| hmax.trans_le
    ((Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num : (0.6:ℝ) ≤ 0.7)).trans hp')
  have hnd {z : ℕ} (hz : z.Prime) (hd : z ∣ r*q) (hzq : z ≤ q) : ¬ z ∣ L := by
    intro hdL
    have hdp : z ∣ p := he ▸ Nat.dvd_sub hdL hd
    exact (hzq.trans_lt hqp).ne ((Nat.prime_dvd_prime_iff_eq hz hp).mp hdp)
  have hql : q < L := mem_range.mp (mem_product.mp (mem_product.mp hm).2).2
  have hslot {z : ℕ} (hz : z.Prime) (hd : z ∣ r*q) (hz₁ : r ≤ z) (hz₂ : z ≤ q) :
      z ∈ primes L (edge 4) (edge (4+1)) := by
    have hzL := hz₂.trans_lt hql
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hz,hnd hz hd hz₂,?_,?_⟩
    · rw [show edge 4 = 0.29 by norm_num [edge,endpoints]]
      exact hmin.trans (by exact_mod_cast hz₁)
    · rw [show edge (4+1) = 1 by norm_num [edge,endpoints],Real.rpow_one]
      exact_mod_cast hzL
  have hv : EXBrick.val (encode (p,r,q)) = r*q := by rw [EXBrick.val, Fin.prod_univ_two]; rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_,?_⟩,?_,?_⟩,hbal,ho⟩
  · refine Fintype.mem_piFinset.mpr fun i => ?_
    fin_cases i
    · exact hslot hr (dvd_mul_right r q) le_rfl ho
    · exact hslot hq (dvd_mul_left q r) ho le_rfl
  · rwa [hv]
  · rwa [hv,he]
  · rwa [hv]
  · rwa [hv,he]

private theorem edge_count (hL : (1:ℝ) < L) (hn : 5 ≤ n) {R : ℝ}
    (h₁ : (L:ℝ)^(1 - Grid.step n / 2) ≤ R) (h₂ : (L:ℝ)^(0.7:ℝ) ≤ R) :
    ((excluded L).card:ℝ) ≤ ((kept L n).card:ℝ) + 2 * R := by
  let G := (excluded L).filter fun z => encode z ∈ kept L n
  let T := excluded L \ G
  let V := Icc 1 ⌊R⌋₊
  let U := V ∪ V.image (fun m => L - m)
  have hG : G.card ≤ (kept L n).card := by
    apply card_le_card_of_injOn encode (fun _ h => (mem_filter.mp h).2)
    rintro ⟨p,r,q⟩ h ⟨p',r',q'⟩ h' he
    apply unique_pair L (mem_filter.mp h).1 (mem_filter.mp h').1
    have hr : r = r' := congrFun he 0
    have hq : q = q' := congrFun he 1
    obtain ⟨_,_,_,_,hs,_⟩ := mem_filter.mp (mem_filter.mp h).1
    obtain ⟨_,_,_,_,hs',_⟩ := mem_filter.mp (mem_filter.mp h').1
    rw [hr,hq] at hs
    exact Nat.add_right_cancel (hs.trans hs'.symm)
  have hT : T.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨p,r,q⟩ h
      obtain ⟨hx,hg⟩ := mem_sdiff.mp h
      obtain ⟨_,hp,hr,hq,hs,_⟩ := mem_filter.mp hx
      by_cases ht : (L:ℝ)^(1-Grid.step n/2) ≤ ((r*q:ℕ):ℝ)
      · have hp' : (p:ℝ) < (L:ℝ)^(0.7:ℝ) := lt_of_not_ge fun h' =>
          hg (mem_filter.mpr ⟨hx, mem_kept hL hn hx ht h'⟩)
        exact mem_union_left _ (mem_Icc.mpr ⟨hp.pos,Nat.le_floor (hp'.le.trans h₂)⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨r*q,mem_Icc.mpr
          ⟨Nat.mul_pos hr.pos hq.pos,Nat.le_floor ((le_of_not_ge ht).trans h₁)⟩,
          show L-r*q = p by omega⟩)
    · exact fun _ h _ h' => unique_pair L (mem_sdiff.mp h).1 (mem_sdiff.mp h').1
  have hU : U.card ≤ 2 * ⌊R⌋₊ := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [V, Nat.card_Icc, two_mul]
  have hsplit : T.card + G.card = (excluded L).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hc : (excluded L).card ≤ (kept L n).card + 2 * ⌊R⌋₊ := by omega
  have hR : 0 ≤ R := le_trans (by positivity) h₂
  exact (show ((excluded L).card:ℝ) ≤ ((kept L n).card:ℝ) +
    2 * (⌊R⌋₊:ℝ) by exact_mod_cast hc).trans
    (by gcongr; exact Nat.floor_le hR)

theorem excluded_le {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ((excluded L).card:ℝ) ≤
      ((kept L n).card:ℝ) + ε * WangSieve.H L := by
  filter_upwards [eventually_ge_atTop 5] with n hn
  let c := max (1 - Grid.step n/2) (0.7:ℝ)
  have hs : 0 < Grid.step n := by
    have : 0 < n := by omega
    unfold Grid.step
    positivity
  have hc : 0 < 1 - c := sub_pos.mpr (max_lt (by linarith) (by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 4 / ε) (by positivity) hc),
    eventually_gt_atTop 1] with L hb hL
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  refine (edge_count hL' hn (R := (L:ℝ)^c)
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_right _ _))).trans ?_
  apply add_le_add_right
  rw [WangSieve.H, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ε/2 * (L:ℝ)^c * (4 / ε * Real.log L ^ 2) := by
      field_simp
      ring
    _ ≤ ε/2 * (L:ℝ)^c * (L:ℝ)^(1 - c) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε * ((1/2:ℝ) * L) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (WangSieve.sing_half L) (by positivity)) he.le

end Wedge717
end

end

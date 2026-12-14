import Mathlib
import Conjectures.LonelyRunner.ShortPairArcGainOffRatio29
import Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcluded

-- Adapted from Conjectures.LonelyRunner.HeightNineteenLowRankShiftDensity and
-- Conjectures.LonelyRunner.ThreeSupportRelationRanks (Apache-2.0).

namespace Conjectures.LonelyRunner.LowRankEuclideanShiftSurplusAux

open Finset Module Submodule
open scoped BigOperators

private abbrev I := Fin 11
private abbrev V (p : ℕ) := I → ZMod p

private noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private noncomputable def X {p : ℕ} (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  z i + ((l * u i).val : ℝ) / (p : ℝ)

private noncomputable def badInd {p : ℕ} (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  if rho (X u z i l) ≤ 1 / 20 then 1 else 0

private lemma badInd_binary {p : ℕ} (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) :
    badInd u z i l = 0 ∨ badInd u z i l = 1 := by
  unfold badInd
  split_ifs <;> simp

private noncomputable def cover {p : ℕ} (u : V p) (z : I → ℝ) (A : Finset I) (l : ZMod p) : ℝ :=
  if ∃ j ∈ A, badInd u z j l = 1 then 1 else 0

private noncomputable def overlap {p : ℕ} (u : V p) (z : I → ℝ) (i : I) (J : Finset I)
    (l : ZMod p) : ℝ :=
  if badInd u z i l = 1 ∧ ∃ j ∈ J, badInd u z j l = 1 then 1 else 0

private noncomputable def saved {p : ℕ} [NeZero p] (u : V p) (z : I → ℝ) (A : Finset I) : ℝ :=
  (∑ i ∈ A, ∑ l : ZMod p, badInd u z i l) - ∑ l : ZMod p, cover u z A l

private lemma saved_insert {p : ℕ} [NeZero p] {u : V p} {z : I → ℝ} {J A : Finset I}
    {i : I} (hi : i ∉ A) (hj : J ⊆ A) :
    (∑ l : ZMod p, overlap u z i J l) + saved u z A ≤ saved u z (insert i A) := by
  classical
  have h (l : ZMod p) :
      overlap u z i J l + cover u z (insert i A) l ≤ badInd u z i l + cover u z A l := by
    unfold overlap cover
    have he : (∃ j ∈ insert i A, badInd u z j l = 1) ↔
        badInd u z i l = 1 ∨ (∃ j ∈ A, badInd u z j l = 1) := by simp
    have hm : (∃ j ∈ J, badInd u z j l = 1) → ∃ j ∈ A, badInd u z j l = 1 := by
      rintro ⟨j, hj', hj''⟩
      exact ⟨j, hj hj', hj''⟩
    simp only [he]
    rcases badInd_binary u z i l with h0 | h1
    · simp [h0]
    · by_cases hc : ∃ j ∈ J, badInd u z j l = 1
      · simp [h1, hc, hm hc]
      · simp only [h1, hc, and_false, ↓reduceIte, true_or, zero_add]
        split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun l _ => h l)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  unfold saved
  rw [Finset.sum_insert hi]
  linarith only [hs]

private lemma ov1 {p : ℕ} [NeZero p] {u : V p} {z : I → ℝ} (i j : I) :
    (∑ l : ZMod p, overlap u z i {j} l) = ∑ l : ZMod p, badInd u z i l * badInd u z j l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases badInd_binary u z i l with hi | hi <;> rcases badInd_binary u z j l with hj | hj <;>
    simp [overlap, hi, hj]

private lemma ov2 {p : ℕ} [NeZero p] {u : V p} {z : I → ℝ} (i j k : I) :
    (∑ l : ZMod p, overlap u z i {j, k} l) =
      (∑ l : ZMod p, badInd u z i l * badInd u z j l) +
      (∑ l : ZMod p, badInd u z i l * badInd u z k l) -
      (∑ l : ZMod p, badInd u z i l * badInd u z j l * badInd u z k l) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpair : (∃ a ∈ ({j, k} : Finset I), badInd u z a l = 1) ↔
      badInd u z j l = 1 ∨ badInd u z k l = 1 := by
    simp
  simp only [overlap, hpair]
  rcases badInd_binary u z i l with hi | hi <;> rcases badInd_binary u z j l with hj | hj <;>
    rcases badInd_binary u z k l with hk | hk <;> norm_num [hi, hj, hk]

private lemma gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun j : Fin d =>
      rho (a + (j.val : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / 20)).card ≤ d / 10 + 1 := by
  classical
  let lo : ℝ := (d : ℝ) * (-1 / 20) - (d : ℝ) * a
  let hi : ℝ := (d : ℝ) * (1 / 20) - (d : ℝ) * a
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  refine le_trans (Finset.card_le_card_of_surjOn (s := Finset.Icc ⌈lo⌉ ⌊hi⌋) f ?_) ?_
  · intro j hj
    let x := a + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract x := by
      have hrho := (Finset.mem_filter.mp hj).2
      unfold rho at hrho
      rw [min_le_iff] at hrho
      rcases hrho with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t : ℤ, -1 / 20 ≤ x - (t : ℝ) ∧ x - (t : ℝ) ≤ 1 / 20 := by
      rcases hx with h | h
      · refine ⟨⌊x⌋, ?_, h⟩
        exact le_trans (by norm_num : (-1 : ℝ) / 20 ≤ 0) (Int.fract_nonneg x)
      · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
        · push_cast
          linarith only [h, Int.fract_add_floor x]
        · push_cast
          linarith only [Int.fract_lt_one x, Int.fract_add_floor x]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hz : (z : ℝ) = (d : ℝ) * (x - (t : ℝ)) - (d : ℝ) * a := by
      dsimp only [z, x]
      push_cast
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁ hdR.le) _
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₂ hdR.le) _
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  · rw [Int.card_Icc]
    have hgap : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by
      have hreal : (10 : ℝ) * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
        have hlen : 10 * (hi - lo) = (d : ℝ) := by
          dsimp only [hi, lo]
          ring
        linarith only [Int.floor_le hi, Int.le_ceil lo, hlen]
      exact_mod_cast hreal
    omega

private lemma sum_bad {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 0 < p)
    (a : ℝ) (v : ZMod p) (hv : v ≠ 0) :
    (∑ l : ZMod p, if rho (a + ((l * v).val : ℝ) / (p : ℝ)) ≤ 1 / 20 then (1 : ℝ) else 0) ≤
      (p : ℝ) / 10 + 1 := by
  classical
  let e : ZMod p ≃ Fin p := (Equiv.mulRight₀ v hv).trans
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun j => (j.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  have hs := e.sum_comp (fun j : Fin p =>
    if rho (a + (j.val : ℝ) / (p : ℝ)) ≤ 1 / 20 then (1 : ℝ) else 0)
  change (∑ l : ZMod p, if rho (a + ((l * v).val : ℝ) / (p : ℝ)) ≤ 1 / 20 then (1 : ℝ) else 0) = _ at hs
  rw [hs, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb := gridBound a p hp
  have hR : (((Finset.univ.filter (fun j : Fin p =>
      rho (a + (j.val : ℝ) / (p : ℝ)) ≤ 1 / 20)).card : ℕ) : ℝ) ≤ ((p / 10 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hb
  refine hR.trans ?_
  push_cast
  have hdiv : ((p / 10 : ℕ) : ℝ) ≤ (p : ℝ) / 10 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
    exact_mod_cast Nat.div_mul_le_self p 10
  linarith only [hdiv]

private noncomputable def goodSet {p : ℕ} [NeZero p] (u : V p) (z : I → ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun l : ZMod p => ∀ i : I, (1 : ℝ) / 20 < rho (X u z i l))

private lemma countGood {p : ℕ} [Fact p.Prime] [NeZero p] {u : V p} {z : I → ℝ}
    (hu : ∀ i, u i ≠ 0) :
    saved u z Finset.univ ≤ (p : ℝ) / 10 + ((goodSet u z).card : ℝ) + 11 := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (∑ i : I, ∑ l : ZMod p, badInd u z i l) ≤ ∑ _ : I, ((p : ℝ) / 10 + 1) :=
    Finset.sum_le_sum fun i _ => sum_bad hp (z i) (u i) (hu i)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card I = 11 from rfl, nsmul_eq_mul] at hs
  have hcov (l : ZMod p) : cover u z Finset.univ l + (if l ∈ goodSet u z then (1 : ℝ) else 0) = 1 := by
    have he : l ∈ goodSet u z ↔ ¬ ∃ i ∈ (Finset.univ : Finset I), badInd u z i l = 1 := by
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      apply forall_congr'
      intro i
      unfold badInd
      split_ifs with h
      · simp only [not_true_eq_false, iff_false, not_lt]
        exact h
      · simp only [zero_ne_one, not_false_eq_true, iff_true]
        exact lt_of_not_ge h
    simp only [he, cover]
    by_cases hm : ∃ i ∈ (Finset.univ : Finset I), badInd u z i l = 1 <;>
      simp only [hm, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
  have hcs := Finset.sum_congr (show (Finset.univ : Finset (ZMod p)) = Finset.univ from rfl)
    (fun l _ => hcov l)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_one] at hcs
  unfold saved
  push_cast at hs
  linarith only [hs, hcs]

private def R_euc {p : ℕ} (u : V p) (h : I → ℤ) : Prop :=
  (∑ j : I, h j ^ 2) ≤ (362 : ℤ) ∧
  (Finset.univ.filter (fun j : I => h j ≠ 0)).card ≤ 3 ∧
  (∑ j : I, (h j : ZMod p) * u j) = 0

private def row (p : ℕ) (h : I → ℤ) : V p := fun i => (h i : ZMod p)

private def rows {p : ℕ} (u : V p) : Set (V p) :=
  {v | ∃ h : I → ℤ, row p h = v ∧ R_euc u h}

private def S_euc {p : ℕ} (u : V p) : Submodule (ZMod p) (V p) :=
  Submodule.span (ZMod p) (rows u)

private noncomputable def axis {p : ℕ} (u : V p) (i : I) : V p ⧸ S_euc u :=
  (S_euc u).mkQ ((Pi.basisFun (ZMod p) I) i)

private lemma short_of_dim {p : ℕ} [Fact p.Prime] {u : V p}
    (hs : 9 ≤ Module.finrank (ZMod p) (S_euc u)) :
    ∃ h : Fin 9 → I → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, R_euc u (h i) := by
  classical
  obtain ⟨b, hb, he, hl⟩ := exists_linearIndependent (ZMod p) (rows u)
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : 9 ≤ Fintype.card b := by
    rw [← finrank_span_eq_card hl, Subtype.range_coe, he]
    exact hs
  let e : Fin 9 ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  choose h hh hr using fun i : Fin 9 => show ∃ h, row p h = (e i).val ∧ R_euc u h from
    hb (e i).property
  refine ⟨h, ?_, hr⟩
  have hfun : (fun i j => (h i j : ZMod p)) = (fun i => (e i).val) := by
    funext i j
    exact congrFun (hh i) j
  rw [hfun]
  exact hl.comp e e.injective

private lemma axis_span {p : ℕ} [Fact p.Prime] (u : V p) :
    Submodule.span (ZMod p) (Set.range (axis u)) = ⊤ := by
  rw [show axis u = (S_euc u).mkQ ∘ (Pi.basisFun (ZMod p) I) from rfl,
    Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr (S_euc u).mkQ_surjective]

private lemma axis_ne {p : ℕ} [Fact p.Prime] (u : V p) (hu : ∀ i, u i ≠ 0) (i : I) :
    axis u i ≠ 0 := by
  intro h
  have he : (Pi.basisFun (ZMod p) I) i ∈ S_euc u := by
    rw [← (S_euc u).ker_mkQ, LinearMap.mem_ker]
    exact h
  let φ : V p →ₗ[ZMod p] ZMod p := ∑ j : I, (u j) • LinearMap.proj j
  have hφ (v : V p) : φ v = ∑ j : I, v j * u j := by
    simp [φ, LinearMap.sum_apply, mul_comm]
  have hs : S_euc u ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro v ⟨h, rfl, -, -, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    exact hv
  have hz := LinearMap.mem_ker.mp (hs he)
  rw [hφ, Pi.basisFun_apply] at hz
  exact hu i (by simpa [Pi.single_apply] using hz)

private lemma dimOn {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
    {v : I → W} {A : Finset I} (ha : LinearIndepOn F v ↑A) :
    Module.finrank F (Submodule.span F (v '' (A : Set I))) = A.card := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card ha).trans (Fintype.card_coe A)

private lemma chooseAxis {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
    {v : I → W} {r : ℕ} (htop : Submodule.span F (Set.range v) = ⊤)
    (hd : r ≤ Module.finrank F W) :
    ∃ A : Finset I, A.card = r ∧ LinearIndepOn F v ↑A := by
  classical
  obtain ⟨b, -, -, hs, hb⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v ∅ by simp) (Set.empty_subset (Set.univ : Set I))
  have he : Submodule.span F (v '' b) = ⊤ := by
    rw [Set.image_univ] at hs
    exact top_unique (htop ▸ (Submodule.span_le.mpr hs : Submodule.span F (Set.range v) ≤ Submodule.span F (v '' b)))
  have hi : LinearIndepOn F v ↑b.toFinset := by simpa
  have hc := dimOn hi
  rw [Set.coe_toFinset, he, finrank_top] at hc
  obtain ⟨A, ha, hr⟩ := Finset.exists_subset_card_eq (hd.trans_eq hc)
  exact ⟨A, hr, hi.mono (Finset.coe_subset.mpr ha)⟩

private lemma chooseBefore {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
    {v : I → W} {r : ℕ} {A : Finset I} (ha : LinearIndepOn F v ↑A) (hr : r + 1 ≤ A.card)
    (i : I) (hi : v i ≠ 0) :
    ∃ J : Finset I, J ⊆ A ∧ i ∉ J ∧ J.card = r ∧ LinearIndepOn F v ↑(insert i J) := by
  classical
  obtain ⟨b, hb, hbi, hs, hl⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v {i} from (linearIndepOn_singleton_iff F).mpr hi)
    (show ({i} : Set I) ⊆ insert i (A : Set I) by simp)
  have hm : Submodule.span F (v '' (A : Set I)) ≤ Submodule.span F (v '' b) :=
    Submodule.span_le.mpr ((Set.image_mono (Set.subset_insert i _)).trans hs)
  have ht := Submodule.finrank_mono hm
  have hli : LinearIndepOn F v ↑b.toFinset := by simpa
  rw [dimOn ha, ← Set.coe_toFinset b, dimOn hli] at ht
  obtain ⟨J, hj, hc⟩ := Finset.exists_subset_card_eq
    (show r ≤ (b.toFinset.erase i).card by
      rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (hbi (by simp)))]; omega)
  refine ⟨J, ?_, fun h => Finset.notMem_erase _ _ (hj h), hc, hl.mono ?_⟩
  · intro j h
    have h' := Finset.mem_erase.mp (hj h)
    exact (Set.mem_insert_iff.mp (hb (Set.mem_toFinset.mp h'.2))).resolve_left h'.1
  · intro j h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hbi (by simp)
    · exact Set.mem_toFinset.mp (Finset.mem_erase.mp (hj h)).2

private lemma anchors {p : ℕ} [Fact p.Prime] {u : V p}
    (hn : ¬ ∃ h : Fin 9 → I → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧ ∀ i, R_euc u (h i)) :
    ∃ A : Finset I, A.card = 3 ∧ LinearIndepOn (ZMod p) (axis u) ↑A := by
  apply chooseAxis (axis_span u)
  have h := (S_euc u).finrank_quotient_add_finrank
  have h' : ¬ 9 ≤ Module.finrank (ZMod p) (S_euc u) := fun he => hn (short_of_dim he)
  rw [show Module.finrank (ZMod p) (V p) = 11 by simp [V, I]] at h
  omega

private lemma zeroRow_euc {p : ℕ} [Fact p.Prime] {u : V p} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A)
    {h : I → ℤ} (rh : R_euc u h) (hh : ∀ i, i ∉ A → h i = 0) (hp : 20 ≤ p) :
    ∀ i : I, h i = 0 := by
  have hz : ∑ i ∈ A, (h i : ZMod p) • axis u i = 0 := by
    have hmem : row p h ∈ S_euc u :=
      Submodule.subset_span (show row p h ∈ rows u from ⟨h, rfl, rh⟩)
    have he : (∑ i ∈ A, (h i : ZMod p) • (Pi.basisFun (ZMod p) I) i) = row p h := by
      ext j
      by_cases hj : j ∈ A
      · simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, hj, row]
      · simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, hj, row, hh j hj]
    rw [← (S_euc u).ker_mkQ, LinearMap.mem_ker, ← he, map_sum] at hmem
    simp only [map_smul] at hmem
    exact hmem
  intro i
  by_cases hi : i ∈ A
  · have hv := (linearIndepOn_iff'.mp ha) A (fun j => (h j : ZMod p)) (by rfl) hz i hi
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) p).mp hv
    have dvd : p ∣ (h i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hsq_le : h i ^ 2 ≤ 362 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i)).trans rh.1
    have habs_le : (h i).natAbs ≤ 19 := by
      have hnsq : ((h i).natAbs : ℤ) ^ 2 ≤ 362 := by simpa [Int.natAbs_sq] using hsq_le
      have hnat : (h i).natAbs * (h i).natAbs ≤ 362 := by
        have : ((h i).natAbs : ℤ) * ((h i).natAbs : ℤ) ≤ 362 := by nlinarith
        exact_mod_cast this
      by_contra hgt
      have : 20 * 20 ≤ (h i).natAbs * (h i).natAbs := Nat.mul_le_mul (by omega) (by omega)
      omega
    by_contra hne
    exact (not_le.mpr (lt_of_le_of_lt habs_le (by omega : 19 < p)))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) dvd)
  · exact hh i hi

private lemma clean2_euc {p : ℕ} [Fact p.Prime] {u : V p} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) (hp : 20 ≤ p)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (h : Fin 2 → ℤ) (hsq : (∑ r : Fin 2, h r ^ 2) ≤ (362 : ℤ))
    (hrel : (∑ r : Fin 2, (h r : ZMod p) * (![u i, u j] r)) = 0) :
    ∀ r : Fin 2, h r = 0 := by
  classical
  let H : I → ℤ := fun l => if l = i then h 0 else if l = j then h 1 else 0
  have h0 : ∀ l : I, l ≠ i → l ≠ j → H l = 0 := fun l hli hlj => by simp [H, hli, hlj]
  have hR : R_euc u H := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset I)) (by
        intro l _ hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [h0 l hn.1 hn.2]; simp)]
      rw [Finset.sum_pair hij]
      have hsq' : h 0 ^ 2 + h 1 ^ 2 ≤ 362 := by simpa [Fin.sum_univ_two] using hsq
      simpa [H, hij.symm] using hsq'
    · apply le_trans (b := ({i, j} : Finset I).card)
      · apply Finset.card_le_card
        intro l hl
        have hne := (Finset.mem_filter.mp hl).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn
        push Not at hn
        exact hne (h0 l hn.1 hn.2)
      · rw [Finset.card_pair hij]
        omega
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset I)) (by
        intro l _ hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [h0 l hn.1 hn.2]; simp)]
      rw [Finset.sum_pair hij]
      have hrel' : (h 0 : ZMod p) * u i + (h 1 : ZMod p) * u j = 0 := by
        simpa [Fin.sum_univ_two] using hrel
      simpa [H, hij.symm] using hrel'
  have hz := zeroRow_euc ha hR (fun l hl => h0 l (fun h => hl (h ▸ hi)) (fun h => hl (h ▸ hj))) hp
  intro r
  fin_cases r
  · simpa [H] using hz i
  · simpa [H, hij.symm] using hz j

private lemma clean3_euc {p : ℕ} [Fact p.Prime] {u : V p} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) (hp : 20 ≤ p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Fin 3 → ℤ) (hsq : (∑ r : Fin 3, h r ^ 2) ≤ (362 : ℤ))
    (hrel : (∑ r : Fin 3, (h r : ZMod p) * (![u i, u j, u k] r)) = 0) :
    ∀ r : Fin 3, h r = 0 := by
  classical
  let H : I → ℤ := fun l => if l = i then h 0 else if l = j then h 1 else if l = k then h 2 else 0
  have h0 : ∀ l : I, l ≠ i → l ≠ j → l ≠ k → H l = 0 := fun l hli hlj hlk => by
    simp [H, hli, hlj, hlk]
  have hi_not : i ∉ ({j, k} : Finset I) := by simp [hij, hik]
  have hR : R_euc u H := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset I)) (by
        intro l _ hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [h0 l hn.1 hn.2.1 hn.2.2]; simp)]
      rw [Finset.sum_insert hi_not, Finset.sum_pair hjk]
      have hsq' : h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 ≤ 362 := by simpa [Fin.sum_univ_three] using hsq
      have heq : H i ^ 2 + (H j ^ 2 + H k ^ 2) = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
        simp [H, hij.symm, hik.symm, hjk.symm, add_assoc]
      linarith
    · apply le_trans (b := ({i, j, k} : Finset I).card)
      · apply Finset.card_le_card
        intro l hl
        have hne := (Finset.mem_filter.mp hl).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn
        push Not at hn
        exact hne (h0 l hn.1 hn.2.1 hn.2.2)
      · rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk]
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset I)) (by
        intro l _ hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [h0 l hn.1 hn.2.1 hn.2.2]; simp)]
      rw [Finset.sum_insert hi_not, Finset.sum_pair hjk]
      have hrel' : (h 0 : ZMod p) * u i + (h 1 : ZMod p) * u j + (h 2 : ZMod p) * u k = 0 := by
        simpa [Fin.sum_univ_three] using hrel
      simp only [H, ↓reduceIte, hij.symm, hik.symm, hjk.symm]
      linear_combination hrel'
  have hz := zeroRow_euc ha hR
    (fun l hl => h0 l (fun h => hl (h ▸ hi)) (fun h => hl (h ▸ hj)) (fun h => hl (h ▸ hk))) hp
  intro r
  fin_cases r
  · simpa [H] using hz i
  · simpa [H, hij.symm] using hz j
  · simpa [H, hik.symm, hjk.symm] using hz k

private def exceptional {p : ℕ} (x y : ZMod p) : Prop :=
  x = 29 * y ∨ x = -(29 * y) ∨ y = 29 * x ∨ y = -(29 * x)

private lemma pair_lower {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 2390413893210433 ≤ p) {u : V p} {z : I → ℝ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) (hu : ∀ i, u i ≠ 0)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) ≤ ∑ l : ZMod p, badInd u z i l * badInd u z j l ∧
    (¬ exceptional (u i) (u j) →
      ((1 : ℝ) / 140 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) ≤
        ∑ l : ZMod p, badInd u z i l * badInd u z j l) := by
  classical
  have hprime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hu2 : ∀ r : Fin 2, (![u i, u j] r) ≠ 0 := by
    intro r; fin_cases r <;> simp [hu]
  have hno2 := clean2_euc ha (by omega) hi hj hij
  have hsp := Conjectures.LonelyRunner.ShortPairArcGainOffRatio29 p hprime hp
    ![u i, u j] hu2 hno2 ![z i, z j]
  dsimp only at hsp
  have hcard_eq :
      ((Finset.univ.filter (fun l : ZMod p =>
        ∀ r : Fin 2, min (Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ)))
          (1 - Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20)).card : ℝ) =
      ∑ l : ZMod p, badInd u z i l * badInd u z j l := by
    have hboole :
        ((Finset.univ.filter (fun l : ZMod p =>
          ∀ r : Fin 2, min (Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ)))
            (1 - Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20)).card : ℝ) =
        ∑ l : ZMod p,
          if ∀ r : Fin 2, min (Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ)))
            (1 - Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20
          then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hboole]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hiff :
        (∀ r : Fin 2, min (Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ)))
          (1 - Int.fract (![z i, z j] r + ((l * ![u i, u j] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20) ↔
        (rho (X u z i l) ≤ 1 / 20 ∧ rho (X u z j l) ≤ 1 / 20) := by
      constructor
      · intro hall; exact ⟨hall 0, hall 1⟩
      · rintro ⟨h0, h1⟩ r; fin_cases r; exact h0; exact h1
    simp only [hiff, badInd]
    by_cases h1 : rho (X u z i l) ≤ 1 / 20 <;> by_cases h2 : rho (X u z j l) ≤ 1 / 20 <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  constructor
  · have h1 := (le_div_iff₀ hp_pos).mp hsp.1
    rw [← hcard_eq]
    exact h1
  · intro hne
    have h2 := (le_div_iff₀ hp_pos).mp (hsp.2 hne)
    rw [← hcard_eq]
    exact h2

private lemma triple_upper {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 2390413893210433 ≤ p) {u : V p} {z : I → ℝ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) (hu : ∀ i, u i ≠ 0)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l : ZMod p, badInd u z i l * badInd u z j l * badInd u z k l) ≤
      ((3 / 20 : ℝ) ^ 3 + 308 / 1000000) * (p : ℝ) ∧
    (exceptional (u i) (u j) → exceptional (u i) (u k) →
      (∑ l : ZMod p, badInd u z i l * badInd u z j l * badInd u z k l) ≤
        ((3 / 20 : ℝ) ^ 3) * (p : ℝ)) := by
  classical
  have hprime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hu3 : ∀ r : Fin 3, (![u i, u j, u k] r) ≠ 0 := by
    intro r; fin_cases r <;> simp [hu]
  have hno3 := clean3_euc ha (by omega) hi hj hk hij hik hjk
  have htc := Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcluded p hprime hp
    ![u i, u j, u k] hu3 hno3 ![z i, z j, z k]
  dsimp only at htc
  have hcard_eq :
      ((Finset.univ.filter (fun l : ZMod p =>
        ∀ r : Fin 3, min (Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ)))
          (1 - Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20)).card : ℝ) =
      ∑ l : ZMod p, badInd u z i l * badInd u z j l * badInd u z k l := by
    have hboole :
        ((Finset.univ.filter (fun l : ZMod p =>
          ∀ r : Fin 3, min (Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ)))
            (1 - Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20)).card : ℝ) =
        ∑ l : ZMod p,
          if ∀ r : Fin 3, min (Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ)))
            (1 - Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20
          then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hboole]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hiff :
        (∀ r : Fin 3, min (Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ)))
          (1 - Int.fract (![z i, z j, z k] r + ((l * ![u i, u j, u k] r).val : ℝ) / (p : ℝ))) ≤ 1 / 20) ↔
        (rho (X u z i l) ≤ 1 / 20 ∧ rho (X u z j l) ≤ 1 / 20 ∧ rho (X u z k l) ≤ 1 / 20) := by
      constructor
      · intro hall; exact ⟨hall 0, hall 1, hall 2⟩
      · rintro ⟨h0, h1, h2⟩ r; fin_cases r; exact h0; exact h1; exact h2
    simp only [hiff, badInd]
    by_cases h1 : rho (X u z i l) ≤ 1 / 20 <;>
      by_cases h2 : rho (X u z j l) ≤ 1 / 20 <;>
      by_cases h3 : rho (X u z k l) ≤ 1 / 20 <;>
      simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  constructor
  · have h1 := (div_le_iff₀ hp_pos).mp htc.1
    rw [← hcard_eq]
    exact h1
  · intro hex1 hex2
    have h2 := (div_le_iff₀ hp_pos).mp (htc.2 hex1 hex2)
    rw [← hcard_eq]
    exact h2

private noncomputable def baseGain : ℝ :=
  1 / 145 + 1 / 140 - (3 / 20) ^ 3 - 308 / 1000000

private lemma advance {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 2390413893210433 ≤ p) {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    (i : I) (J : Finset I) (hi : i ∉ J) (hc : J.card = 2)
    (hl : LinearIndepOn (ZMod p) (axis u) ↑(insert i J)) :
    (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) ≤ ∑ l : ZMod p, overlap u z i J l := by
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hc
  have hij : i ≠ j := fun h => hi (by simp [h])
  have hik : i ≠ k := fun h => hi (by simp [h])
  have hi' : i ∈ insert i ({j, k} : Finset I) := by simp
  have hj' : j ∈ insert i ({j, k} : Finset I) := by simp
  have hk' : k ∈ insert i ({j, k} : Finset I) := by simp
  have hp1 := pair_lower (z := z) hp hl hu hi' hj' hij
  have hp2 := pair_lower (z := z) hp hl hu hi' hk' hik
  have ht := triple_upper (z := z) hp hl hu hi' hj' hk' hij hik hjk
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [ov2]
  by_cases hex1 : exceptional (u i) (u j)
  · by_cases hex2 : exceptional (u i) (u k)
    · have h1 := hp1.1
      have h2 := hp2.1
      have h3 := ht.2 hex1 hex2
      have hcmp :
          (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) ≤
            ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
            ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) -
            ((3 / 20 : ℝ) ^ 3) * (p : ℝ) := by
        have hfac :
            ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
            ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) -
            ((3 / 20 : ℝ) ^ 3) * (p : ℝ) =
            (2 / 145 - (3 / 20 : ℝ) ^ 3 - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (by unfold baseGain; linarith) hp_pos.le
      linarith only [h1, h2, h3, hcmp]
    · have h1 := hp1.1
      have h2 := hp2.2 hex2
      have h3 := ht.1
      have heq :
          (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) =
            ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
            ((1 : ℝ) / 140 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) -
            ((3 / 20 : ℝ) ^ 3 + 308 / 1000000) * (p : ℝ) := by
        unfold baseGain; ring
      linarith only [h1, h2, h3, heq]
  · have h1 := hp1.2 hex1
    have h2 := hp2.1
    have h3 := ht.1
    have heq :
        (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) =
          ((1 : ℝ) / 140 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
          ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) -
          ((3 / 20 : ℝ) ^ 3 + 308 / 1000000) * (p : ℝ) := by
      unfold baseGain; ring
    linarith only [h1, h2, h3, heq]

private lemma seed {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 2390413893210433 ≤ p) {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    (A : Finset I) (hc : A.card = 3)
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) :
    ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
      (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) ≤ saved u z A := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hc
  have hi : i ∉ ({j, k} : Finset I) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset I) := by simp [hjk]
  have h₁ := advance (z := z) hp hu i {j, k} hi (by simp [hjk]) ha
  have h₂ := saved_insert (z := z) (u := u) hi (Finset.Subset.refl _)
  have h₃ := saved_insert (z := z) (u := u) hj (Finset.Subset.refl _)
  rw [ov1] at h₃
  have h₄ := (pair_lower (z := z) hp ha hu (by simp) (by simp) hjk).1
  have h₅ : 0 ≤ saved u z {k} := by
    have h := saved_insert (z := z) (u := u)
      (show k ∉ (∅ : Finset I) by simp) (Finset.Subset.refl _)
    have hz : saved u z ∅ = 0 := by simp [saved, cover]
    rw [hz] at h
    simpa [overlap] using h
  linarith only [h₁, h₂, h₃, h₄, h₅]

private lemma account {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 2390413893210433 ≤ p) {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    (A : Finset I) (hc : A.card = 3)
    (ha : LinearIndepOn (ZMod p) (axis u) ↑A) :
    ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
      9 * ((baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ)) ≤ saved u z Finset.univ := by
  have step (T : Finset I) (ht : Disjoint T A) :
      ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
        (baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ) +
        (T.card : ℝ) * ((baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ)) ≤
      saved u z (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa using seed (z := z) hp hu A hc ha
    | @insert i T hi ih =>
      rw [Finset.disjoint_insert_left] at ht
      obtain ⟨J, hj, hij, hc', hl⟩ := chooseBefore (r := 2) ha (by omega) i (axis_ne u hu i)
      have h₀ : i ∉ T ∪ A := by simp [hi, ht.1]
      have h₁ := advance (z := z) hp hu i J hij hc' hl
      have h₂ := saved_insert (z := z) (u := u) h₀
        (show J ⊆ T ∪ A from hj.trans Finset.subset_union_right)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.insert_union]
      linarith only [h₁, h₂, ih ht.2]
  have h := step (Finset.univ \ A) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ A),
    Finset.card_sdiff_of_subset (Finset.subset_univ A),
    hc, Finset.card_univ, show Fintype.card I = 11 from rfl] at h
  norm_num at h
  linarith only [h]

end Conjectures.LonelyRunner.LowRankEuclideanShiftSurplusAux

open Conjectures.LonelyRunner.LowRankEuclideanShiftSurplusAux in
theorem Conjectures.LonelyRunner.LowRankEuclideanShiftSurplus : (by
  classical
  exact
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
        let shortRows : Prop := ∃ h : Fin 9 → Fin 11 → ℤ,
          LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
          ∀ i, (∑ j, h i j ^ 2) ≤ (362 : ℤ) ∧
            (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
            (∑ j, (h i j : ZMod p) * u j) = 0
        ¬ shortRows → ∀ z : Fin 11 → ℝ,
          let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
          let good := Finset.univ.filter (fun l : ZMod p =>
            ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
          (1 : ℝ) / 10000 < (good.card : ℝ) / (p : ℝ)) := by
  classical
  intro p hp hp_ge
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro u hu shortRows hn z ρ good
  obtain ⟨A, hc, ha⟩ := anchors (u := u) hn
  have hacc := account (z := z) hp_ge hu A hc ha
  have hcnt := countGood (z := z) hu
  have hs : ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
      9 * ((baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ)) ≤
      (p : ℝ) / 10 + (good.card : ℝ) + 11 :=
    hacc.trans hcnt
  have hpR : (2390413893210433 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hpR]
  have hroot : (40000000 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]
    linarith only [hpR]
  have hinv_root : (76 : ℝ) / Real.sqrt (p : ℝ) ≤ 76 / 40000000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hroot
  have hroot_mul : (76 : ℝ) / Real.sqrt (p : ℝ) * (p : ℝ) ≤ (76 / 40000000 : ℝ) * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hinv_root hp_pos.le
  have hcomb :
      ((1 : ℝ) / 145 + 9 * baseGain) * (p : ℝ) - (76 : ℝ) / Real.sqrt (p : ℝ) * (p : ℝ) =
      ((1 : ℝ) / 145 - 4 / Real.sqrt (p : ℝ)) * (p : ℝ) +
        9 * ((baseGain - 8 / Real.sqrt (p : ℝ)) * (p : ℝ)) := by ring
  rw [lt_div_iff₀ hp_pos]
  unfold baseGain at hs hcomb
  linarith only [hs, hcomb, hpR, hroot_mul]

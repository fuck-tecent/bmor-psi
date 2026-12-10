import Conjectures.Goldbach.KcTargetThm12Existence.StoreOverlapBridge
import Conjectures.Goldbach.KcTargetThm12Existence.SameLargest

open Finset ChowlaRUON ChowlaRMC Classical
open KCSevenOverlap
open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

variable (P : MomentParams)

/-- Distinct departed marks in the highest band force the gcd to use only lower bands. -/
theorem active_gcd_of_different_top (b b' t : ℕ) (hH : 4 ≤ P.H) (hY : 1 ≤ P.Y)
    (ht : t ∈ P.Jp) (hLower : P.Jp.erase t ⊆ range t)
    (hLam : 0 ≤ P.lam 1) (hStep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (hb : b ∈ P.active) (hb' : b' ∈ P.active)
    (hne : factors P.lam P.H P.Jp b t ≠ factors P.lam P.H P.Jp b' t) :
    (b.gcd b' : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) := by
  let f := factors P.lam P.H P.Jp b
  let f' := factors P.lam P.H P.Jp b'
  let I := P.Jp.filter fun i => f i = f' i
  have hf (i : ℕ) (hi : i ∈ P.Jp) := (factors_spec (mem_filter.mp hb).2).1 i hi
  have hf' (i : ℕ) (hi : i ∈ P.Jp) := (factors_spec (mem_filter.mp hb').2).1 i hi
  have hcross (i : ℕ) (hi : i ∈ P.Jp) (j : ℕ) (hj : j ∈ P.Jp) (he : f i = f' j) : i = j := by
    by_contra hh
    have hh' := (hf i hi).2.2
    change Real.exp (sc P.lam i) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * sc P.lam i) at hh'
    rw [he] at hh'
    exact ADPARAMS_inInt_disjoint hH hh hh' (hf' j hj).2.2
  have hI : I ⊆ range t := by
    intro i hi
    obtain ⟨hiJ, he⟩ := mem_filter.mp hi
    exact hLower (mem_erase.mpr ⟨fun hh => hne (hh ▸ he), hiJ⟩)
  have hprod := KCSevenMinor.interval_product_quotients P.Jp f f'
    (fun i hi => (hf i hi).1) (fun i hi => (hf' i hi).1) hcross
  have hG : b.gcd b' = ∏ i ∈ I, f i := by
    have hbP : b = ∏ i ∈ P.Jp, f i := (factors_spec (mem_filter.mp hb).2).2
    have hb'P : b' = ∏ i ∈ P.Jp, f' i := (factors_spec (mem_filter.mp hb').2).2
    rw [hbP, hb'P]
    exact hprod.1
  rw [hG]
  exact (P.lower_store_mark_product t I f hI hLam hStep
    (fun i hi => hf i (mem_filter.mp hi).1)).trans
    (P.active_top_mark_scale t b hY ht hLower hLam hStep hb).2.2.2.2.le

private theorem active_squarefree (hH : 4 ≤ P.H) {a : ℕ} (ha : a ∈ P.active) :
    Squarefree a := by
  have hf := (mem_filter.mp ha).2
  rw [(factors_spec hf).2]
  exact (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec hf).1 i hi).1)
    (factors_inj hH hf)).1

private theorem same_top_store_strip (v : P.states) :
    1 ≤ P.s * tau P.r v.val.1 ∧ P.s * tau P.r v.val.1 ≤ 16 :=
  ⟨(mem_filter.mp (P.state_props v.property).2.2.1).2.2.1,
    (mem_filter.mp (P.state_props v.property).2.2.1).2.2.2.1⟩

/-- Actual model C.5, when the highest incoming band stays unchanged
but the two departed marks in that band are different. -/
theorem store_same_top_bound (m : ℕ) (n : P.Memory) (r : P.StoreRow)
    (S : Finset (P.states × P.StoreRow)) (B E t : ℕ)
    (hY : 1 ≤ P.Y) (hH : 4 ≤ P.H) (hs : 0 < P.s) (hE : 1 < E)
    (ht : t ∈ P.Jp) (hLower : P.Jp.erase t ⊆ range t)
    (hLam : 0 ≤ P.lam 1) (hStep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (htop : t ∉ P.storeChangedIndices E)
    (hDifferent : factors P.lam P.H P.Jp (r.1.1.val.2 / r.2.val) t ≠ factors P.lam P.H P.Jp B t)
    (hStrong : P.strongGood r.1.1)
    (hS : ∀ a ∈ S, P.liveInBlock m n r a.1 ∧ P.liveInBlock m n a.2 a.1 ∧
      (P.storePairLabels r a.2 a.1).b' = B ∧ (P.storePairLabels r a.2 a.1).e = E) :
    (S.card : ℝ) ≤ (33 * 20000 * (8192 + 2)) *
      ((P.Y : ℝ) ^ (199 / 200 : ℝ) + (P.Y : ℝ) / E) := by
  classical
  obtain hEmpty | ⟨a₀, ha₀⟩ := S.eq_empty_or_nonempty
  · rw [hEmpty, card_empty, Nat.cast_zero]
    positivity
  let Pair := P.states × P.StoreRow
  let L (a : Pair) := P.storePairLabels r a.2 a.1
  let w := r.1.1.val.1
  let b := r.1.1.val.2 / r.2.val
  let g := r.2.val / E
  let φ := -(g : ℝ) * rrel P.r w
  let α := -(r.2.val : ℝ) * rrel P.r w
  let position (a : Pair) := a.2.1.1.val.1
  let labels (a : Pair) := ((L a).e', (L a).s)
  let positions := S.image position
  let fibres (z : Point) := (S.filter (fun a => position a = z)).image labels
  let rep (z : Point) (p : ℕ × ℕ) : Pair :=
    if hp : p ∈ fibres z then (mem_image.mp hp).choose else a₀
  let u (z : Point) := frameHeight w z (g : ℤ)
  let j (z : Point) := coord w z
  let x (z : Point) (p : ℕ × ℕ) := coord w (rep z p).1.val.1
  have hEeq (a : Pair) (ha : a ∈ S) : (L a).e = E := (hS a ha).2.2.2
  have hBeq (a : Pair) (ha : a ∈ S) : (L a).b' = B := (hS a ha).2.2.1
  have hbeq (a : Pair) (ha : a ∈ S) : (L a).b = b := by
    change r.1.1.val.2 / divisor r.1.1.val a.1.val = r.1.1.val.2 / r.2.val
    rw [← (hS a ha).1.1]
  have hsplit (a : Pair) (ha : a ∈ S) : StorePairLabels.Split P (L a) :=
    P.store_pair_split_of_relative hH (hS a ha).1 (hS a ha).2.1 (hEeq a ha ▸ hE)
  have hgeq (a : Pair) (ha : a ∈ S) : (L a).g = g := P.store_pair_fixed_g (hsplit a ha) (hEeq a ha)
  have hdEq : r.2.val = g * E := by
    change (L a₀).d = g * E
    rw [(hsplit a₀ ha₀).d_eq, hgeq a₀ ha₀, hEeq a₀ ha₀]
  have hα : α = (E : ℝ) * φ := by
    simp only [α, φ, hdEq, Nat.cast_mul]
    ring
  have hframe (a : Pair) (ha : a ∈ S) :=
    P.store_pair_frame_data hH hs (hS a ha).1 (hS a ha).2.1 (hsplit a ha)
  have hw := (P.state_props r.1.1.property).1
  have hwr := P.same_top_store_strip r.1.1
  have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast zero_lt_one.trans_le hY
  have hg : 0 < g := by simpa only [hgeq a₀ ha₀] using (hsplit a₀ ha₀).g_pos
  have he : 0 < E := zero_lt_one.trans hE
  have hb : b ∈ P.active := by simpa only [hbeq a₀ ha₀] using (hsplit a₀ ha₀).b_active
  have hB : B ∈ P.active := by simpa only [hBeq a₀ ha₀] using (hsplit a₀ ha₀).b'_active
  have hBg : P.Y ≤ B := (mem_Icc.mp (mem_filter.mp hB).1).1
  have hBpos : 0 < B := (zero_lt_one.trans_le hY).trans_le hBg
  have hBsq := P.active_squarefree hH hB
  have hcopCol (a : Pair) (ha : a ∈ S) : (L a).col.Coprime (b * B) := by
    simpa only [hbeq a ha, hBeq a ha] using (hsplit a ha).coprime_departures
  have hgCol (a : Pair) (ha : a ∈ S) : g ∣ (L a).col := by
    rw [← hgeq a ha, (hsplit a ha).col_eq]
    exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hECol (a : Pair) (ha : a ∈ S) : E ∣ (L a).col := by
    rw [← hEeq a ha, (hsplit a ha).col_eq]
    exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have he'Col (a : Pair) (ha : a ∈ S) : (L a).e' ∣ (L a).col := by
    rw [(hsplit a ha).col_eq]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hbCopG : B.Coprime g :=
    (Nat.Coprime.of_dvd_left (hgCol a₀ ha₀) (Nat.coprime_mul_iff_right.mp
      (hcopCol a₀ ha₀)).2).symm
  have heCopB : E.Coprime B :=
    Nat.Coprime.of_dvd_left (hECol a₀ ha₀) (Nat.coprime_mul_iff_right.mp
      (hcopCol a₀ ha₀)).2
  have hSmallE : (E : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) := by
    have hh := StorePairLabels.lower_products_of_top_unchanged P (hsplit a₀ ha₀)
      t ht hLower hY hLam hStep (by simpa only [hEeq a₀ ha₀] using htop)
    simpa only [hEeq a₀ ha₀] using hh.1.le
  have hSmallG := P.active_gcd_of_different_top b B t hH hY ht hLower hLam hStep hb hB hDifferent
  have hAt : KcSameLargest.StrongAt (P.Y : ℝ) ((E : ℝ) * φ) := by
    rw [← hα]
    exact KcSameLargest.strongAt_of_round _ _ (P.store_live_strong_frame (hS a₀ ha₀).1 hStrong)
  have hRep (z : Point) (p : ℕ × ℕ) (hp : p ∈ fibres z) :
      rep z p ∈ S ∧ position (rep z p) = z ∧ labels (rep z p) = p := by
    have hp' := (mem_image.mp hp).choose_spec
    have hmem := mem_filter.mp hp'.1
    simpa only [rep, dite_eq_left hp] using And.intro hmem.1 (And.intro hmem.2 hp'.2)
  have hZ (z : Point) (hz : z ∈ positions) :
      Int.gcd z.1 z.2 = 1 ∧ (g : ℤ) ∣ det w z ∧
        1 ≤ P.s * tau P.r z ∧ P.s * tau P.r z ≤ 16 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact ⟨(P.state_props a.2.1.1.property).1,
      P.store_pair_frame_dvd (hS a ha).1 (hS a ha).2.1 (hsplit a ha) (hEeq a ha),
      P.same_top_store_strip a.2.1.1⟩
  have hDet (z : Point) (hz : z ∈ positions) : det w z = -(g : ℤ) * u z :=
    frameHeight_det (hZ z hz).2.1
  have hPrim (z : Point) (hz : z ∈ positions) : Int.gcd (u z) (j z) = 1 := by
    rw [Int.gcd_comm]
    exact coord_gcd_one hw (hZ z hz).1 (-(g : ℤ)) (u z) (hDet z hz)
  have hτz (z : Point) (hz : z ∈ positions) :
      (1 / 16 : ℝ) ≤ (j z : ℝ) + (u z : ℝ) * φ ∧ (j z : ℝ) + (u z : ℝ) * φ ≤ 16 := by
    have hτ := tau_ratio hw hs hwr.1 hwr.2 (hZ z hz).2.2.1 (hZ z hz).2.2.2
    rw [hDet z hz, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at hτ
    change (1 / 16 : ℝ) ≤ (j z : ℝ) + (-(g : ℝ) * (u z : ℝ)) * rrel P.r w ∧
      (j z : ℝ) + (-(g : ℝ) * (u z : ℝ)) * rrel P.r w ≤ 16 at hτ
    simpa only [φ, mul_left_comm (u z : ℝ), ← mul_assoc, mul_comm (u z : ℝ) (-(g : ℝ))] using hτ
  have hδ (a : Pair) (ha : a ∈ S) :
      u (position a) * coord w a.1.val.1 =
        j (position a) * (E : ℤ) * (b : ℤ) - ((L a).e' : ℤ) * (B : ℤ) +
          (1 - j (position a)) * (E : ℤ) * ((L a).e' : ℤ) * ((L a).s : ℤ) := by
    have h := (hframe a ha).2.2.2.2.2
    rw [hEeq a ha, hBeq a ha, hbeq a ha, hgeq a ha] at h
    change j (position a) * (E : ℤ) * ((b : ℤ) - ((L a).e' : ℤ) * ((L a).s : ℤ)) -
      u (position a) * coord w a.1.val.1 =
        ((L a).e' : ℤ) * ((B : ℤ) - (E : ℤ) * ((L a).s : ℤ)) at h
    linear_combination -h
  have hu (z : Point) (hz : z ∈ positions) :
      u z ≠ 0 ∧ |(u z : ℝ)| ≤ 144 * (E : ℝ) * P.Y := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have hz' : position a ∈ positions := mem_image_of_mem _ ha
    constructor
    · intro hu₀
      have hτ := (hτz (position a) hz').1
      rw [hu₀, Int.cast_zero, zero_mul, add_zero] at hτ
      have hjpos : 0 < j (position a) := by exact_mod_cast (show (0 : ℝ) < (j (position a) : ℝ) by linarith)
      have hJ := hPrim (position a) hz'
      rw [hu₀, Int.gcd_zero_left] at hJ
      have hJ₁ : j (position a) = 1 := by
        rw [← abs_of_nonneg hjpos.le, ← Int.natCast_natAbs, hJ]
        norm_num
      have hEq := hδ a ha
      simp only [hu₀, hJ₁, sub_self, zero_mul, mul_zero, add_zero, one_mul] at hEq
      have hEq' : E * b = (L a).e' * B := by exact_mod_cast (sub_eq_zero.mp hEq.symm)
      have hCop : E.Coprime ((L a).e' * B) := Nat.coprime_mul_iff_right.mpr
        ⟨by simpa only [hEeq a ha] using (hsplit a ha).coprime_ee', heCopB⟩
      have hD : E ∣ (L a).e' * B := hEq' ▸ dvd_mul_right _ _
      exact hE.ne' (Nat.dvd_one.mp (hCop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hD))
    · have huB := (hframe a ha).2.2.2.1
      change |(frameHeight w (position a) ((L a).g : ℤ) : ℝ)| ≤ 144 * ((L a).e : ℝ) * P.Y at huB
      rw [hgeq a ha, hEeq a ha] at huB
      exact huB
  have hLine (p : ℕ) (hp : p ∈ B.primeFactors) (z : Point) (hz : z ∈ positions)
      (z' : Point) (hz' : z' ∈ positions) : line p z = line p z' := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hz'
    exact Option.some.inj
      ((P.store_pair_memory_line hH (hS a ha).2.1 (hBeq a ha) (Nat.dvd_of_mem_primeFactors hp)).symm.trans
       (P.store_pair_memory_line hH (hS a' ha').2.1 (hBeq a' ha') (Nat.dvd_of_mem_primeFactors hp)))
  have hstrip (T : ℝ) (hT : 0 ≤ T) :
      (((positions.filter fun z => |(u z : ℝ)| ≤ T).card : ℕ) : ℝ) ≤ 2 + 8192 * T / (P.Y : ℝ) := by
    have hh := matched_positions_card (positions.filter fun z => |(u z : ℝ)| ≤ T) hs w hw
      hwr.1 hwr.2 g B hg hBsq hbCopG T hT (fun z hz => by
        obtain ⟨hz', hb⟩ := mem_filter.mp hz
        exact ⟨(hZ z hz').1, (hZ z hz').2.2.1, (hZ z hz').2.2.2, (hZ z hz').2.1, hb⟩)
      (fun p hp z hz z' hz' => hLine p hp z (mem_filter.mp hz).1 z' (mem_filter.mp hz').1)
    refine hh.trans ?_
    have hBY : (P.Y : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBg
    exact add_le_add (by norm_num) (div_le_div_of_nonneg_left (by positivity) hYpos hBY)
  have hcount := KcSameLargest.same_largest_count positions fibres u j x (P.Y : ℝ) φ 8192
    (by exact_mod_cast hY) (by norm_num) E b B he hBpos heCopB hSmallE hSmallG hAt hu hstrip hPrim hτz
  have hfe (z : Point) (p : ℕ × ℕ) (hp : p ∈ fibres z) :
      (L (rep z p)).e' = p.1 := congrArg Prod.fst (hRep z p hp).2.2
  have hfs (z : Point) (p : ℕ × ℕ) (hp : p ∈ fibres z) :
      (L (rep z p)).s = p.2 := congrArg Prod.snd (hRep z p hp).2.2
  have hτv (z : Point) (p : ℕ × ℕ) (hp : p ∈ fibres z) :
      (1 / 16 : ℝ) ≤ (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * (p.2 : ℝ)) * E * φ ∧
      (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * (p.2 : ℝ)) * E * φ ≤ 16 := by
    have hp' := (hRep z p hp).1
    have hτ := (hframe (rep z p) hp').2.1
    rw [hbeq (rep z p) hp', hfe z p hp, hfs z p hp] at hτ
    change (1 / 16 : ℝ) ≤ (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * (p.2 : ℝ)) * α ∧
      (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * (p.2 : ℝ)) * α ≤ 16 at hτ
    rw [hα] at hτ
    simpa only [mul_assoc] using hτ
  specialize hcount
    (fun z _ p hp => by
      have hp' := (hRep z p hp).1
      have hdlo := (hsplit (rep z p) hp').e_lower.le
      have hdhi := (hsplit (rep z p) hp').e_upper
      rw [hEeq (rep z p) hp', hfe z p hp] at hdlo hdhi
      have hlow : (E : ℝ) / 2 ≤ (p.1 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        simpa only [mul_comm] using (show (E : ℝ) ≤ 2 * (p.1 : ℝ) by exact_mod_cast hdlo)
      have hcop₁ := (hsplit (rep z p) hp').coprime_ee'
      rw [hEeq (rep z p) hp', hfe z p hp] at hcop₁
      have hcop₂ : p.1.Coprime b := by
        rw [← hfe z p hp]
        exact Nat.Coprime.of_dvd_left (he'Col _ hp') (Nat.coprime_mul_iff_right.mp (hcopCol _ hp')).1
      exact ⟨hlow, by exact_mod_cast hdhi, Nat.coprime_mul_iff_right.mpr ⟨hcop₁, heCopB⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hcop₁.symm, hcop₂⟩⟩)
    (fun z _ p hp => by
      have hp' := (hRep z p hp).1
      have hbound := (hsplit (rep z p) hp').s_upper
      simpa only [hfs z p hp, hEeq (rep z p) hp'] using hbound)
    (fun z _ p hp => hτv z p hp)
    (fun z _ p hp => by
      have h := hδ (rep z p) (hRep z p hp).1
      rw [(hRep z p hp).2.1, hfe z p hp, hfs z p hp] at h
      exact h)
  have hsum : S.card = ∑ z ∈ positions, (S.filter fun a => position a = z).card :=
    card_eq_sum_card_image position S
  have hcountPairs (z : Point) (hz : z ∈ positions) :
      (S.filter fun a => position a = z).card ≤ 33 * (fibres z).card := by
    apply card_le_mul_card_image
    intro p hp
    let c₁ := g * E * p.1 * p.2
    let c₂ := B * (g * p.1)
    apply P.coordinate_fiber_card n r hs _ c₁ c₂ (x z p)
    intro a ha
    obtain ⟨ha₁, hap⟩ := mem_filter.mp ha
    obtain ⟨haS, haz⟩ := mem_filter.mp ha₁
    obtain ⟨hL, hL', _, _⟩ := hS a haS
    have hEp : (L a).e' = p.1 := congrArg Prod.fst hap
    have hSp : (L a).s = p.2 := congrArg Prod.snd hap
    have hx' : coord w a.1.val.1 = x z p := by
      obtain ⟨hp', hrpos, _⟩ := hRep z p hp
      have haEq := hδ a haS
      rw [haz, hEp, hSp] at haEq
      have hRepEq := hδ (rep z p) hp'
      rw [hrpos, hfe z p hp, hfs z p hp] at hRepEq
      exact mul_left_cancel₀ (hu z hz).1 (haEq.trans hRepEq.symm)
    refine ⟨hL, hL', ?_, ?_, hx'⟩
    · change (L a).col = c₁
      rw [(hsplit a haS).col_eq, hgeq a haS, hEeq a haS, hEp, hSp]
    · have har := P.allowed_arithmetic hH a.2.1.1.property a.1.property hL'.2.1
      have hc : a.2.1.1.val.2 = (L a).b' * (L a).d' := by
        change a.2.1.1.val.2 = departing a.2.1.1.val a.1.val * a.2.2.val
        rw [hL'.1]
        exact har.2.2.2.2
      rw [hc, (hsplit a haS).d'_eq, hgeq a haS, hBeq a haS, hEp]
  have hBnd : (S.card : ℝ) ≤ 33 * ∑ z ∈ positions, ((fibres z).card : ℝ) := by
    have hh := sum_le_sum hcountPairs
    rw [← hsum, ← mul_sum] at hh
    exact_mod_cast hh
  have hYpow : (P.Y : ℝ) ^ (19 / 20 : ℝ) ≤ (P.Y : ℝ) ^ (199 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by norm_num)
  calc
    _ ≤ 33 * (20000 * (8192 + 2) * ((P.Y : ℝ) ^ (19 / 20 : ℝ) + (P.Y : ℝ) / E)) :=
      hBnd.trans (mul_le_mul_of_nonneg_left hcount (by norm_num))
    _ = (33 * 20000 * (8192 + 2)) * ((P.Y : ℝ) ^ (19 / 20 : ℝ) + (P.Y : ℝ) / E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hYpow le_rfl) (by norm_num)


end

end KcThm26.CM.MomentParams

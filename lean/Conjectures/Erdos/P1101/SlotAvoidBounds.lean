import Mathlib
import Conjectures.Erdos.P1101.PrimeSlots

namespace Conjectures.Erdos.P1101

open Filter
open scoped Classical Topology

noncomputable def slotUpper (i : ℕ) : ℕ := 16 * slotBase i

noncomputable def Xcap (t : ℕ) : ℕ := ∏ i ∈ Finset.range (t + 1), slotUpper i

noncomputable def Hexp (t : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range (t + 1), (slotLevel i + 1)

noncomputable def Jstop (t : ℕ) : ℕ := (Hexp t) ^ 2

def Nsplit (t : ℕ) : ℕ := Nat.sqrt t

theorem slotChoice_prod_le_Xcap {u : ℕ → ℕ} (hu : ∀ i, u i ∈ slotPool i) (t : ℕ) :
    ∏ i ∈ Finset.range (t + 1), u i ≤ Xcap t :=
  Finset.prod_le_prod fun i _ => (mem_slotPool_bounds (hu i)).2.le

theorem Hexp_le (t : ℕ) (ht : 4 ≤ t) : Hexp t ≤ 4 * t ^ 2 := by
  calc
    _ ≤ 1 + ∑ _i ∈ Finset.range (t + 1), (t + 5) := by
      apply Nat.add_le_add_left
      refine Finset.sum_le_sum fun i hi => ?_
      have := Finset.mem_range.mp hi
      have := slotLevel_le_add_four i
      omega
    _ = 1 + (t + 1) * (t + 5) := by simp
    _ ≤ _ := by nlinarith

theorem two_mul_Xcap_lt (t : ℕ) : 2 * Xcap t < 16 ^ Hexp t := by
  unfold Hexp Xcap slotUpper slotBase
  rw [pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Finset.prod_pos fun i _ => by positivity)

theorem two_mul_Xcap_lt_slotBase_of_Jstop_le (t i : ℕ) (hi : Jstop t ≤ i) :
    2 * Xcap t < slotBase i := by
  refine (two_mul_Xcap_lt t).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  by_contra! hgt
  exact (lt_slotLevel_sq i).not_ge ((Nat.pow_le_pow_left hgt.le 2).trans hi)

private theorem slotLevel_fourth (k : ℕ) (hk : 4 ≤ k) : 4 * k ^ 4 ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      4 * (k + 1) ^ 4 ≤ 4 * (2 * k) ^ 4 := by gcongr; omega
      _ = 16 * (4 * k ^ 4) := by ring
      _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_left 16 ih
      _ = _ := (pow_succ' _ _).symm

theorem three_mul_t_lt_slotBase_of_Nsplit_le (t i : ℕ) (ht : 1 ≤ t) (hi : Nsplit t ≤ i) :
    3 * t < slotBase i := by
  have hs : Nat.sqrt t < slotLevel i ^ 2 := hi.trans_lt (lt_slotLevel_sq i)
  have hfour : t < slotLevel i ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    rw [pow_two]
    exact Nat.sqrt_lt.mp hs
  exact (Nat.mul_lt_mul_of_pos_right (by decide : 3 < 4) ht).trans_le
    ((Nat.mul_le_mul_left 4 hfour.le).trans (slotLevel_fourth _ (slotLevel_ge_four i)))

abbrev FinChoices (J : ℕ) := (i : Fin J) → { p : ℕ // p ∈ slotPool i.val }

theorem finChoices_nonempty (J : ℕ) : Nonempty (FinChoices J) := by
  exact ⟨fun i => ⟨(slotPool_nonempty i.val).choose, (slotPool_nonempty i.val).choose_spec⟩⟩

def SuffixCovers (N J : ℕ) (Z : Finset ℕ)
    (w : (i : Fin (J - N)) → { p : ℕ // p ∈ slotPool (N + i.val) }) : Prop :=
  ∀ z ∈ Z, ∃ k : Fin (J - N), (w k).val ∣ z

private theorem prod_slotBase_pos (R : ℕ) :
    0 < ∏ i ∈ Finset.range R, (slotBase i : ℝ) := by
  exact Finset.prod_pos fun i _ => by unfold slotBase; positivity

private theorem prod_slotBase_le {L : ℕ} (N : ℕ) (s : Finset (Fin L)) :
    ∏ i ∈ Finset.range s.card, (slotBase i : ℝ) ≤ ∏ k ∈ s, (slotBase (N + k.val) : ℝ) := by
  let emb := s.orderEmbOfFin rfl
  have hrank : ∀ n (hn : n < s.card), n ≤ (emb ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have hprev : n < s.card := by omega
      have hlt : (emb ⟨n, hprev⟩).val < (emb ⟨n + 1, hn⟩).val :=
        emb.strictMono (show (⟨n, hprev⟩ : Fin s.card) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt ((ih hprev).trans_lt hlt)
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ ≤ ∏ j : Fin s.card, (slotBase (N + (emb j).val) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      exact Nat.cast_le.mpr (slotBase_mono ((hrank j.val j.isLt).trans (Nat.le_add_left _ _)))
    _ = _ := by
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s rfl]
      rw [Finset.prod_image emb.injective.injOn]

private theorem hit_card_bound (i H z : ℕ) (hz : 0 < z) (hzH : z < 16 ^ H) :
    (((slotPool i).filter (fun p => p ∣ z)).card : ℝ) * slotBase i ≤
      (2 * (H : ℝ) ^ 2) * (slotPool i).card := by
  let hits := ((slotPool i).filter (fun p => p ∣ z)).card
  change (hits : ℝ) * slotBase i ≤ _
  have hcount : hits * slotLevel i < H := card_slotPool_dvd_le i z hz H hzH
  by_cases hzero : hits = 0
  · rw [hzero, Nat.cast_zero, zero_mul]
    positivity
  have hk := slotLevel_ge_four i
  have hkpos : 0 < slotLevel i := by omega
  have hlevel : slotLevel i ≤ H := by
    have hle := Nat.mul_le_mul_right (slotLevel i) (show 1 ≤ hits by omega)
    omega
  have hmul : (hits : ℝ) * slotLevel i ≤ H := by exact_mod_cast hcount.le
  have hle : (slotLevel i : ℝ) ≤ H := by exact_mod_cast hlevel
  have hb := (div_le_iff₀ (by positivity : 0 < 2 * (slotLevel i : ℝ) ^ 2)).mp
    (slotPool_card_ge_real i)
  calc
    _ ≤ (hits : ℝ) * ((slotPool i).card * (2 * (slotLevel i : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * ((hits : ℝ) * slotLevel i) * slotLevel i * (slotPool i).card := by ring
    _ ≤ 2 * (H : ℝ) * H * (slotPool i).card := by gcongr
    _ = _ := by ring

private abbrev suffixSpace (N L : ℕ) := (k : Fin L) → {p : ℕ // p ∈ slotPool (N + k.val)}

private noncomputable def allowedAt {L : ℕ} {Z : Finset ℕ} (N : ℕ) (f : ↥Z → Fin L)
    (k : Fin L) : Finset {p : ℕ // p ∈ slotPool (N + k.val)} :=
  Finset.univ.filter fun p => ∀ z : ↥Z, f z = k → p.val ∣ z.val

private theorem allowedAt_card_le {L : ℕ} {Z : Finset ℕ} (N : ℕ) (f : ↥Z → Fin L)
    (k : Fin L) (z : ↥Z) (hz : f z = k) :
    (allowedAt N f k).card ≤ ((slotPool (N + k.val)).filter (fun p => p ∣ z.val)).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro p hp
    exact Finset.mem_filter.mpr ⟨p.property, (Finset.mem_filter.mp hp).2 z hz⟩
  · exact Subtype.val_injective.injOn

private theorem suffix_card (N L : ℕ) :
    (Fintype.card (suffixSpace N L) : ℝ) = ∏ k : Fin L, ((slotPool (N + k.val)).card : ℝ) := by
  unfold suffixSpace
  rw [Fintype.card_pi, Nat.cast_prod]
  exact Finset.prod_congr rfl fun k _ => congrArg (Nat.cast : ℕ → ℝ)
    (Fintype.card_coe (slotPool (N + k.val)))

private theorem assignment_card_bound {L : ℕ} {Z : Finset ℕ} (N H : ℕ)
    (hZ : ∀ z ∈ Z, 0 < z ∧ z < 16 ^ H) (f : ↥Z → Fin L) (hf : Function.Injective f) :
    ((Fintype.piFinset (allowedAt N f)).card : ℝ) ≤
      ((2 * (H : ℝ) ^ 2) ^ Z.card / (∏ i ∈ Finset.range Z.card, (slotBase i : ℝ))) *
      (Fintype.card (suffixSpace N L) : ℝ) := by
  let used := Finset.univ.image f
  let base (k : Fin L) : ℝ := if k ∈ used then (slotBase (N + k.val) : ℝ) else 1
  let cost (k : Fin L) : ℝ := if k ∈ used then 2 * (H : ℝ) ^ 2 else 1
  have hsize : used.card = Z.card := by
    unfold used
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hd : (∏ i ∈ Finset.range Z.card, (slotBase i : ℝ)) ≤ ∏ k, base k := by
    unfold base
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← hsize]
    exact prod_slotBase_le N used
  have hc : (∏ k, cost k) = (2 * (H : ℝ) ^ 2) ^ Z.card := by
    unfold cost
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hsize]
  have hcoord (k : Fin L) : ((allowedAt N f k).card : ℝ) * base k ≤
      cost k * (slotPool (N + k.val)).card := by
    unfold base cost
    by_cases hk : k ∈ used
    · rw [ite_eq_left hk, ite_eq_left hk]
      obtain ⟨z, _, he⟩ := Finset.mem_image.mp hk
      obtain ⟨hz, hzH⟩ := hZ z.val z.property
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (allowedAt_card_le N f k z he))
        (Nat.cast_nonneg _)).trans (hit_card_bound _ H _ hz hzH)
    · rw [ite_eq_right hk, ite_eq_right hk, mul_one, one_mul, Nat.cast_le]
      simpa only [Fintype.card_coe] using Finset.card_le_univ (allowedAt N f k)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun k _ => mul_nonneg (Nat.cast_nonneg (allowedAt N f k).card)
      (show 0 ≤ base k by unfold base; split <;> positivity)) (fun k _ => hcoord k)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hc] at hprod
  rw [div_mul_eq_mul_div, le_div_iff₀ (prod_slotBase_pos _)]
  rw [suffix_card, Fintype.card_piFinset, Nat.cast_prod]
  have hn : 0 ≤ ∏ k, ((allowedAt N f k).card : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left hd hn).trans hprod

private theorem assigned_injective {N L t : ℕ} {Z : Finset ℕ} (ht : 1 ≤ t)
    (hn : Nsplit t ≤ N) (hZdiam : ∀ a ∈ Z, ∀ b ∈ Z, a ≤ b → b - a ≤ 3 * t)
    (w : suffixSpace N L) (f : ↥Z → Fin L) (hf : ∀ z, (w (f z)).val ∣ z.val) :
    Function.Injective f := by
  have hlt (a b : ↥Z) (hab : a.val < b.val) (he : f a = f b) : False := by
    have hdiv := hf a
    rw [he] at hdiv
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_sub (hf b) hdiv)
    have hbig := three_mul_t_lt_slotBase_of_Nsplit_le t (N + (f b).val) ht
      (hn.trans (Nat.le_add_right _ _))
    exact hbig.not_ge ((mem_slotPool_bounds (w (f b)).property).1.trans
      (hle.trans (hZdiam _ a.property _ b.property hab.le)))
  intro a b he
  exact Subtype.ext (le_antisymm (le_of_not_gt (fun h => hlt b a h he.symm))
    (le_of_not_gt (fun h => hlt a b h he)))

private theorem covers_union_bound (N J t H : ℕ) (ht : 1 ≤ t) (hn : Nsplit t ≤ N)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, 0 < z ∧ z < 16 ^ H)
    (hZdiam : ∀ a ∈ Z, ∀ b ∈ Z, a ≤ b → b - a ≤ 3 * t) :
    ((Finset.univ.filter (SuffixCovers N J Z)).card : ℝ) ≤
      ((J : ℝ) ^ Z.card * (2 * (H : ℝ) ^ 2) ^ Z.card /
        (∏ i ∈ Finset.range Z.card, (slotBase i : ℝ))) *
        (Fintype.card (suffixSpace N (J - N)) : ℝ) := by
  let maps := (Finset.univ : Finset (↥Z → Fin (J - N))).filter Function.Injective
  let pieces (f : ↥Z → Fin (J - N)) := Fintype.piFinset (allowedAt N f)
  have hsub : Finset.univ.filter (SuffixCovers N J Z) ⊆ maps.biUnion pieces := by
    intro w hw
    have hcov := (Finset.mem_filter.mp hw).2
    have hwit (z : ↥Z) : ∃ k, (w k).val ∣ z.val := hcov z.val z.property
    choose f hf using hwit
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      assigned_injective ht hn hZdiam w f hf⟩, ?_⟩
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro z hz
    subst k
    exact hf z
  have hmaps : maps.card ≤ J ^ Z.card := by
    refine (Finset.card_le_univ maps).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  let bound := (2 * (H : ℝ) ^ 2) ^ Z.card / (∏ i ∈ Finset.range Z.card, (slotBase i : ℝ)) *
    (Fintype.card (suffixSpace N (J - N)) : ℝ)
  calc
    _ ≤ (↑(∑ f ∈ maps, (pieces f).card) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ ≤ ∑ _f ∈ maps, bound := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun f hf => assignment_card_bound N H hZ f (Finset.mem_filter.mp hf).2
    _ = (maps.card : ℝ) * bound := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) ^ Z.card * bound := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmaps) (by unfold bound; positivity)
    _ = _ := by unfold bound; ring

theorem suffix_covers_card_bound
    (t : ℕ) (ht : 4 ≤ t) (Z : Finset ℕ)
    (hZpos : ∀ z ∈ Z, 0 < z ∧ z < 2 * Xcap t)
    (hZdiam : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≤ z₂ → z₂ - z₁ ≤ 3 * t) :
    let N := Nsplit t
    let J := Jstop t
    let R := Z.card
    letI := Classical.decPred (SuffixCovers N J Z)
    ((Finset.univ.filter (SuffixCovers N J Z)).card : ℝ) ≤
      ((J : ℝ) ^ R * (2 * (Hexp t : ℝ) ^ 2) ^ R /
        (∏ i ∈ Finset.range R, (slotBase i : ℝ))) *
      (Fintype.card ((k : Fin (J - N)) → {p : ℕ // p ∈ slotPool (N + k.val)}) : ℝ) := by
  exact covers_union_bound (Nsplit t) (Jstop t) t (Hexp t) (by omega) le_rfl Z
    (fun z hz => ⟨(hZpos z hz).1, (hZpos z hz).2.trans (two_mul_Xcap_lt t)⟩) hZdiam

private theorem eventual_slot_domination (d : ℕ) :
    ∀ᶠ t : ℕ in atTop, (2 ^ 27 * t ^ 16) ^ d ≤ slotBase t := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt (32 * d)
    (by norm_num : (1 : ℝ) < 16)).const_mul (((2 : ℝ) ^ 27) ^ d)
  rw [mul_zero] at hlim
  filter_upwards [(hlim.comp slotLevel_tendsto).eventually (gt_mem_nhds zero_lt_one)] with t ht
  change ((2 : ℝ) ^ 27) ^ d * ((slotLevel t : ℝ) ^ (32 * d) / 16 ^ slotLevel t) < 1 at ht
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at ht
  calc
    _ ≤ (2 ^ 27 * (slotLevel t ^ 2) ^ 16) ^ d := by
      gcongr
      exact (lt_slotLevel_sq t).le
    _ = (2 ^ 27) ^ d * slotLevel t ^ (32 * d) := by
      rw [mul_pow, ← pow_mul (slotLevel t) 2 16, ← pow_mul (slotLevel t) (2 * 16) d]
    _ ≤ 16 ^ slotLevel t := by exact_mod_cast ht.le

private theorem numerator_bound (t R : ℕ) (ht : 4 ≤ t) (hr : R ≤ 2 * t) :
    2 ^ t * 16 ^ (t + 1) * (Jstop t ^ R * (2 * Hexp t ^ 2) ^ R) ≤
      (2 ^ 27 * t ^ 16) ^ t := by
  have hcost : Jstop t * (2 * Hexp t ^ 2) ≤ 512 * t ^ 8 := by
    unfold Jstop
    calc
      _ = 2 * Hexp t ^ 4 := by ring
      _ ≤ 2 * (4 * t ^ 2) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Hexp_le t ht) _)
      _ = _ := by ring
  have hx : 2 ^ t * 16 ^ (t + 1) ≤ 512 ^ t := by
    have h16 : 16 ≤ (16 : ℕ) ^ t := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : 1 ≤ t)
    rw [pow_succ]
    calc
      _ ≤ 2 ^ t * (16 ^ t * 16 ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h16)
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  have htpos : 0 < t := by omega
  rw [← mul_pow (Jstop t)]
  calc
    _ ≤ 512 ^ t * (512 * t ^ 8) ^ (2 * t) := Nat.mul_le_mul hx
      ((Nat.pow_le_pow_left hcost _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (512 * (512 * t ^ 8) ^ 2) ^ t := by rw [pow_mul, mul_pow 512 _ t]
    _ = _ := by congr 1; ring

private theorem residual_exponent (a t R : ℕ) (ha : 0 < a) (ht : 2 * a ≤ t)
    (hr : t + t / a + 1 ≤ R) : t ≤ 2 * a * (R - (t + 1)) := by
  have hdiv := Nat.div_add_mod t a
  have hmod := Nat.mod_lt t ha
  have hq := Nat.mul_le_mul_left a (show t / a ≤ R - (t + 1) by omega)
  rw [Nat.mul_assoc]
  omega

private theorem denominator_bound (t R d : ℕ) (htr : t + 1 ≤ R)
    (hexp : t ≤ d * (R - (t + 1))) (hdom : (2 ^ 27 * t ^ 16) ^ d ≤ slotBase t)
    (ht : 4 ≤ t) (hr : R ≤ 2 * t) :
    Xcap t * (Jstop t ^ R * (2 * Hexp t ^ 2) ^ R) * 2 ^ t ≤
      ∏ i ∈ Finset.range R, slotBase i := by
  have htpos : 0 < t := by omega
  have htail : (2 ^ 27 * t ^ 16) ^ t ≤ ∏ i ∈ Finset.Ico (t + 1) R, slotBase i := by
    calc
      _ ≤ (2 ^ 27 * t ^ 16) ^ (d * (R - (t + 1))) := Nat.pow_le_pow_right (by positivity) hexp
      _ = ((2 ^ 27 * t ^ 16) ^ d) ^ (R - (t + 1)) := pow_mul _ _ _
      _ ≤ slotBase t ^ (R - (t + 1)) := Nat.pow_le_pow_left hdom _
      _ = ∏ _i ∈ Finset.Ico (t + 1) R, slotBase t := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ _ := Finset.prod_le_prod fun i hi => slotBase_mono (Nat.le_of_succ_le (Finset.mem_Ico.mp hi).1)
  have hx : Xcap t = 16 ^ (t + 1) * ∏ i ∈ Finset.range (t + 1), slotBase i := by
    unfold Xcap slotUpper
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hx, ← Finset.prod_range_mul_prod_Ico slotBase htr]
  calc
    _ = (∏ i ∈ Finset.range (t + 1), slotBase i) *
        (2 ^ t * 16 ^ (t + 1) * (Jstop t ^ R * (2 * Hexp t ^ 2) ^ R)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((numerator_bound t R ht hr).trans htail)

theorem exists_threshold_two_pow_neg (m : ℕ) :
    ∃ T : ℕ, m + 3 ≤ T ∧ 4 ≤ T ∧ ∀ t : ℕ, T ≤ t → ∀ R : ℕ,
      t + t / (4 * (m + 1)) + 1 ≤ R → R ≤ 2 * t →
      (Xcap t : ℝ) * ((Jstop t : ℝ) ^ R * (2 * (Hexp t : ℝ) ^ 2) ^ R /
        (∏ i ∈ Finset.range R, (slotBase i : ℝ))) ≤ (1 / 2 : ℝ) ^ t := by
  let a := 4 * (m + 1)
  obtain ⟨start, hstart⟩ := eventually_atTop.1 (eventual_slot_domination (2 * a))
  refine ⟨max start (2 * a), ?_, ?_, ?_⟩
  · unfold a; omega
  · unfold a; omega
  intro t ht R hlo hhi
  have hlarge := (max_le_iff.mp ht).2
  have ht4 : 4 ≤ t := by unfold a at hlarge; omega
  have hexp := residual_exponent a t R (by unfold a; omega) hlarge hlo
  have htr : t + 1 ≤ R := (Nat.add_le_add_right (Nat.le_add_right t (t / a)) 1).trans hlo
  have hden := denominator_bound t R (2 * a) htr hexp
    (hstart t (max_le_iff.mp ht).1) ht4 hhi
  rw [← mul_div_assoc, div_pow, one_pow,
    div_le_div_iff₀ (prod_slotBase_pos _) (by positivity), one_mul]
  exact_mod_cast hden

end Conjectures.Erdos.P1101

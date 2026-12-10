import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllAdapter

open scoped BigOperators
open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def liveInBlock (m : ℕ) (n : P.Memory) (r : P.StoreRow) (v : P.states) : Prop :=
  r.2.val = divisor r.1.1.val v.val ∧ P.storeAllLive m r.1 (v, n)

def liveColumns (m : ℕ) (n : P.Memory) (r : P.StoreRow) : Finset P.states :=
  Finset.univ.filter (fun v => P.liveInBlock m n r v)

theorem liveColumns_card (m : ℕ) (n : P.Memory) (r : P.StoreRow) (hs : 0 < P.s)
    (hY : 1 ≤ P.Y) : (P.liveColumns m n r).card ≤ 132 * P.Y := by
  classical
  let S := P.liveColumns m n r
  let u := r.1.1.val
  let F : P.states → ℕ := fun v => incoming u v.val
  have hf (v) (hv : v ∈ S) : F v ∈ Finset.Icc P.Y (4 * P.Y) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2.2.1.2.1).1
  have hcount := Finset.card_eq_sum_card_fiberwise (s := S)
    (f := F) (t := Finset.Icc P.Y (4 * P.Y)) hf
  change S.card ≤ _
  rw [hcount]
  calc
    _ ≤ ∑ _a ∈ Finset.Icc P.Y (4 * P.Y), (33 : ℕ) := by
      apply Finset.sum_le_sum
      intro a _
      let T := S.filter (fun v => F v = a)
      have hI : Set.InjOn Subtype.val (T : Set P.states) := Subtype.val_injective.injOn
      rw [← Finset.card_image_of_injOn hI]
      apply P.raw_fixed_product (c := a * r.2.val) r.1.1.property hs
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hv', hF⟩ := Finset.mem_filter.mp hv
      obtain ⟨hd, _, hr, _⟩ := (Finset.mem_filter.mp hv').2
      refine ⟨v.property, ?_, hr⟩
      change v.val.2 = a * r.2.val
      rw [← hF, hd]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    _ = 33 * (4 * P.Y + 1 - P.Y) := by simp [Nat.card_Icc, mul_comm]
    _ ≤ _ := by omega

private theorem full_return_not_exceptional (v : P.states) (hH : 4 ≤ P.H)
    (hJ : P.Jp.Nonempty) (hi : 0 < P.logScale (P.Jp.max' hJ)) :
    ¬P.exceptional v.val.2 (rrel P.r v.val.1) P.Jp (P.Jp.max' hJ) 1 := by
  intro hbad
  have hW : VV P.lam P.H (P.Jp \ P.Jp) = 1 := by simp [VV]
  have hprod : 1 ∈ P.productsOn (P.Jp \ P.Jp) := by
    rw [Finset.sdiff_self]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    exact ⟨fun _ => 1, by simp, by simp⟩
  have hmem : 1 ∈ (P.productsOn (P.Jp \ P.Jp)).filter
      (P.exceptional v.val.2 (rrel P.r v.val.1) P.Jp (P.Jp.max' hJ)) :=
    Finset.mem_filter.mpr ⟨hprod, hbad⟩
  have hlo := Finset.single_le_sum (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
    (fun q _ => by positivity) hmem
  have hhi := P.bad_reciprocal v.property (Finset.Subset.refl P.Jp) hJ (by rw [hW]; norm_num)
  rw [hW, one_mul] at hhi
  have he : Real.exp (-(P.logScale (P.Jp.max' hJ)) / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  norm_num [one_div] at hlo hhi
  linarith only [hlo, hhi, he]

private theorem reversed_store_line {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (hH : 4 ≤ P.H) (hlive : P.liveInBlock m n r v) (i : ℕ) (hi : i ∈ P.Jp) :
    P.matchesLine v.val n r.1.1.val i := by
  let u := r.1.1.val
  let p := P.incomingFactor v.val u i
  have hb := (P.allowed_arithmetic hH v.property r.1.1.property
    (P.allowed_symm hlive.2.1)).1
  have hpb : p ∣ incoming v.val u := factor_dvd hb hi
  have hp : p.Prime := ((factors_spec hb).1 i hi).1
  have hpu : p ∣ u.2 := hpb.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have hpn : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨u, r.1.1.property,
    Nat.mem_primeFactors.mpr ⟨hp, hpu, (P.state_props r.1.1.property).2.1⟩⟩
  have hpd : ¬p ∣ divisor u v.val := by
    intro hpD
    have hpV : p ∣ v.val.2 := hpD.trans (Nat.gcd_dvd_right _ _)
    have hcop := (P.allowed_arithmetic hH v.property r.1.1.property
      (P.allowed_symm hlive.2.1)).2.2.1
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpb hpV)
  have hn : n = P.storeAfter r.1 (divisor u v.val) := hlive.2.2.2.2.2.2.2
  change P.atPrime n p = some (line p u.1)
  rw [hn]
  simp [atPrime, hpn, storeAfter, hpu, hpd, u]

theorem liveRow_inj_vertex {m : ℕ} {n : P.Memory} {v : P.states}
    {r r' : P.StoreRow} (hr : P.liveInBlock m n r v) (hr' : P.liveInBlock m n r' v)
    (he : r.1.1.val = r'.1.1.val) : r = r' := by
  classical
  have hx : r.1.1 = r'.1.1 := Subtype.ext he
  have hn : n = P.storeAfter r.1 (divisor r.1.1.val v.val) := hr.2.2.2.2.2.2.2
  have hn' : n = P.storeAfter r'.1 (divisor r'.1.1.val v.val) := hr'.2.2.2.2.2.2.2
  have hm : r.1.2 = r'.1.2 := by
    funext q
    by_cases hq : q.val ∣ r.1.1.val.2
    · exact (hr.2.2.2.2.2.1 q hq).trans (hr'.2.2.2.2.2.1 q (he ▸ hq)).symm
    · have hq' : ¬ q.val ∣ r'.1.1.val.2 := by rwa [he] at hq
      have ht := congrFun (hn.symm.trans hn') q
      simpa [storeAfter, hq, hq'] using ht
  have hv : r.1 = r'.1 := Prod.ext hx hm
  have hd : r.2.val = r'.2.val := hr.1.trans (by rw [he, hr'.1])
  cases r with
  | mk x d =>
    cases r' with
    | mk x' d' =>
      dsimp at hv hd
      subst x'
      have : d = d' := Subtype.ext hd
      subst d'
      rfl

/-- Fixing the last returning prime determines the row of a live column. -/
theorem sameLargest_card {m : ℕ} (n : P.Memory) (v : P.states)
    (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H) (hJ : P.Jp.Nonempty)
    (hs : 0 < P.s) (hmark : 16 ≤ Real.exp (P.logScale (P.Jp.max' hJ)))
    (p : ℕ) [Fact p.Prime] (hp : 16 ≤ p) :
    ((Finset.univ : Finset P.StoreRow).filter (fun r => P.liveInBlock m n r v ∧
      P.incomingFactor v.val r.1.1.val (P.Jp.max' hJ) = p)).card ≤ 1 := by
  classical
  let I := P.Jp
  let i := I.max' hJ
  let S : Finset P.StoreRow := Finset.univ.filter
    (fun r => P.liveInBlock m n r v ∧ P.incomingFactor v.val r.1.1.val i = p)
  let f : P.StoreRow → Vertex := fun r => r.1.1.val
  have hf : Set.InjOn f (S : Set P.StoreRow) := fun r hr r' hr' he =>
    P.liveRow_inj_vertex (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr').2.1 he
  change S.card ≤ 1
  rw [← Finset.card_image_of_injOn hf]
  have hpos : 0 < P.logScale i := by
    by_contra! hn
    have := Real.exp_le_one_iff.mpr hn
    linarith
  apply P.good_return_fiber (z := n) hH hYH v.property hs (Finset.max'_mem _ _) (Finset.Subset.refl I)
    hp (P.full_return_not_exceptional v hH hJ hpos)
  intro u hu
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hl, he⟩ := (Finset.mem_filter.mp hr).2
  refine ⟨r.1.1.property, P.allowed_symm hl.2.1, ?_, he, ?_, ?_⟩
  · have h := hl.2.2.1
    unfold rawDet at h ⊢
    rw [det_flip r.1.1.val.1 v.val.1]
    linarith
  · simp [partProd, I]
  · have hl' := P.reversed_store_line hH hl i (Finset.max'_mem _ _)
    unfold matchesLine at hl'
    change P.atPrime n (P.incomingFactor v.val r.1.1.val i) = _ at hl'
    rw [he] at hl'
    exact hl'

end KcThm26.CM.MomentParams

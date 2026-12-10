import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCPure

namespace GoldbachAppendixC.Pure

open Finset ChowlaRMC ChowlaRUON Classical
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

section Local
variable (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]

set_option maxHeartbeats 1000000 in
/-- Half identity, half uniformly random rotation. Its mass is one even for
primes that do not participate in the storage edge. -/
def coin (a : Option α) : ℝ := |rotationCoeff α a| / 2

omit [Nonempty α] [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem coin_nonneg (a : Option α) : 0 ≤ coin α a := by unfold coin; positivity

omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem coin_mass : ∑ a, coin α a = 1 := by unfold coin; rw [← Finset.sum_div,rotation_mass]; norm_num

set_option maxHeartbeats 1000000 in
private theorem coin_match (v l : α) :
    (∑ a : Option α, coin α a * hit v (rotationAction α a l)) = (hit v l+atom α)/2 := by
  rw [Fintype.sum_option]
  simp only [coin,rotationCoeff,rotationAction,Option.elim,Equiv.refl_apply,abs_one,abs_neg,
    ← Finset.mul_sum,rotation_hit,mul_one,abs_of_nonneg (atom_nonneg (α := α))]
  ring

set_option maxHeartbeats 1000000 in
def geomStep (x z y t : Option α) : ℝ :=
  if t = (if x.isSome && y.isNone then x else z) then |lineStep x z y t| else 0

omit [Nonempty α] in
set_option maxHeartbeats 1000000 in
theorem geomStep_nonneg (x z y t : Option α) : 0 ≤ geomStep α x z y t := by
  unfold geomStep; split <;> positivity

omit [Nonempty α] in
set_option maxHeartbeats 1000000 in
private theorem geom_store (v l : α) (ha : atom α ≤ 1/2) :
    geomStep α (some v) none none (some l) = (1-atom α)*hit v l := by
  by_cases he : v=l
  · subst l
    simp [geomStep,lineStep,hit,abs_of_nonneg (by linarith : 0 ≤ 1-atom α)]
  · simp [geomStep, hit, Ne.symm he, he]

set_option maxHeartbeats 1000000 in
/-- Pointwise absolute domination of the true centered transition by geometric
storage after one common random relabeling of its two memory coordinates. -/
theorem local_center_domination (ha : atom α ≤ 1/2) (x z y t : Option α)
    (hstore : x.isSome → y=none → t≠none) (hnew : x=none → y.isSome → z=none) :
    |lineStep x z y t| ≤ (if x.isSome && y.isNone then 4 else 1) *
      ∑ a : Option α, coin α a * geomStep α x ((rotationAction α a).optionCongr z) y
        ((rotationAction α a).optionCongr t) := by
  have hcoin (g : Option α → ℝ) (hg : ∀ a, 0 ≤ g a) : 0 ≤ ∑ a, coin α a*g a :=
    sum_nonneg (fun a _ => mul_nonneg (coin_nonneg α a) (hg a))
  have hm := coin_mass α
  rw [Fintype.sum_option] at hm
  cases x with
  | some v =>
    cases y with
    | none =>
      obtain ⟨l,rfl⟩ := Option.ne_none_iff_exists'.mp (hstore rfl rfl)
      cases z with
      | some s =>
        simp only [lineStep,abs_zero,Option.isSome_some,Option.isNone_none,Bool.and_self,ite_true]
        exact mul_nonneg (by norm_num) (hcoin _ fun a => geomStep_nonneg α _ _ _ _)
      | none =>
        change |hit v l-atom α| ≤ 4 * ∑ a : Option α, coin α a *
          geomStep α (some v) none none (some (rotationAction α a l))
        simp_rw [geom_store α _ _ ha]
        simp_rw [← mul_left_comm (1-atom α)]
        rw [← Finset.mul_sum,coin_match]
        have hh : 0 ≤ hit v l := by unfold hit; split <;> norm_num
        have ha₀ := atom_nonneg (α := α)
        have h := abs_sub (hit v l) (atom α)
        rw [abs_of_nonneg hh,abs_of_nonneg ha₀] at h
        nlinarith [mul_nonneg (show 0 ≤ 1/2-atom α by linarith) (add_nonneg hh ha₀)]
    | some w =>
      cases z <;> cases t <;>
        simp [geomStep,lineStep,← Finset.sum_mul,hm]
  | none =>
    cases y with
    | some v =>
      obtain rfl := hnew rfl rfl
      cases t <;> simp [geomStep,lineStep,← Finset.sum_mul,hm]
    | none =>
      cases z with
      | none => cases t <;> simp [geomStep,lineStep,hm]
      | some l =>
        cases t with
        | none => simp [geomStep,lineStep]
        | some h =>
          by_cases he : l=h
          · subst h; simp [geomStep,lineStep,hm]
          · simp [geomStep,lineStep,he,Ne.symm he]

end Local

abbrev Choices (P : KcThm26.CM.MomentParams) := ∀ q : P.primes, Option (Option (ZMod q.val))

set_option maxHeartbeats 1000000 in
def choiceWeight (P : KcThm26.CM.MomentParams) (a : Choices P) : ℝ := ∏ q, coin _ (a q)

set_option maxHeartbeats 1000000 in
def transform (P : KcThm26.CM.MomentParams) (a : Choices P) : Equiv.Perm P.Space :=
  relabel P (fun q => rotationAction (Option (ZMod q.val)) (a q))

set_option maxHeartbeats 1000000 in
theorem choiceWeight_nonneg (P : KcThm26.CM.MomentParams) (a : Choices P) : 0 ≤ choiceWeight P a :=
  prod_nonneg fun _ _ => coin_nonneg _ _

set_option maxHeartbeats 1000000 in
theorem choiceWeight_sum (P : KcThm26.CM.MomentParams) : ∑ a,choiceWeight P a=1 := by
  unfold choiceWeight
  rw [← Fintype.prod_sum]; simp only [coin_mass,prod_const_one]

set_option maxHeartbeats 1000000 in
private theorem incoming_prime_index (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H)
    (u v : P.states) (ha : P.allowed u.val v.val) (q : P.primes)
    (hu : ¬q.val ∣ u.val.2) (hv : q.val ∣ v.val.2) :
    ∃ i ∈ P.Jp, P.incomingFactor u.val v.val i=q.val := by
  have hh := P.allowed_arithmetic hH u.property v.property ha
  have hgd : ¬q.val ∣ KcThm26.CM.MomentParams.divisor u.val v.val :=
    fun hd => hu (hd.trans (Nat.gcd_dvd_left _ _))
  rw [hh.2.2.2.1] at hv
  have hp := ((P.primeFact q).out.dvd_mul.mp hv).resolve_right hgd
  have hn : KcThm26.CM.MomentParams.incoming u.val v.val ≠ 0 := fun he =>
    (P.state_props v.property).2.1 (by simpa [he] using hh.2.2.2.1)
  have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out,hp,hn⟩
  rw [KcThm26.CM.factors_image hH hh.1] at hmem
  exact mem_image.mp hmem

set_option maxHeartbeats 1000000 in
private theorem departure_count (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H)
    (u v : P.states) (ha : P.allowed u.val v.val) :
    ((univ : Finset P.primes).filter (fun q => q.val ∣ u.val.2 ∧ ¬q.val ∣ v.val.2)).card ≤ P.Jp.card := by
  let T := (univ : Finset P.primes).filter (fun q => q.val ∣ u.val.2 ∧ ¬q.val ∣ v.val.2)
  rw [← card_image_of_injective T Subtype.val_injective]
  apply le_trans _ (Finset.card_image_le (s := P.Jp) (f := P.incomingFactor v.val u.val))
  apply card_le_card
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨hu,hv⟩ := (mem_filter.mp hq).2
  exact mem_image.mpr (incoming_prime_index P hH v u (P.allowed_symm ha) q hv hu)

set_option maxHeartbeats 1000000 in
private theorem relabel_returns (P : KcThm26.CM.MomentParams) (a : Choices P) (x : P.Space) (v : Vertex) :
    P.returnIndices x.1.val ((transform P a x).2) v=P.returnIndices x.1.val x.2 v := by
  ext i
  simp only [KcThm26.CM.MomentParams.returnIndices,mem_filter]
  apply and_congr_right
  intro _
  unfold KcThm26.CM.MomentParams.atPrime
  split
  · rename_i h
    let q : P.primes := ⟨_, h⟩
    let : Fact q.val.Prime := P.primeFact q
    change (rotationAction (Option (ZMod q.val)) (a q)).optionCongr (x.2 q) ≠ none ↔ x.2 q ≠ none
    cases x.2 q <;> simp
  · rfl

set_option maxHeartbeats 1000000 in
private theorem all_geom (P : KcThm26.CM.MomentParams) (x y : P.Space) :
    (∏ q : P.primes, geomStep (Option (ZMod q.val)) (P.flag x.1.val q) (x.2 q) (P.flag y.1.val q) (y.2 q)) =
      if y.2 = storeMemory P x (x.1.val.2.gcd y.1.val.2) then |P.lineTransition x.1.val x.2 y.1.val y.2| else 0 := by
  have hbool (q : P.primes) : ((P.flag x.1.val q).isSome && (P.flag y.1.val q).isNone) = true ↔
      q.val ∣ x.1.val.2 ∧ ¬q.val ∣ y.1.val.2 := by
    by_cases hx : q.val ∣ x.1.val.2 <;> by_cases hy : q.val ∣ y.1.val.2 <;>
      simp [KcThm26.CM.MomentParams.flag,primeFlags,hx,hy]
  have hmatch (q : P.primes) : (if (P.flag x.1.val q).isSome && (P.flag y.1.val q).isNone then P.flag x.1.val q else x.2 q) =
      storeMemory P x (x.1.val.2.gcd y.1.val.2) q := by
    unfold storeMemory; simp only [hbool, Nat.dvd_gcd_iff]; by_cases h : q.val ∣ x.1.val.2 <;> simp [h]
  simp only [geomStep,hmatch]
  split
  · rename_i h
    simp only [congrFun h,ite_true,KcThm26.CM.MomentParams.lineTransition,Finset.abs_prod]
  · rename_i h
    obtain ⟨q,hq⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

set_option maxHeartbeats 1000000 in
/-- The entire upstream centered line transition on a pure edge is entrywise
dominated by a single edge-independent probability average of geometric histories. -/
theorem line_center_average (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) (x y : P.Space)
    (ha : P.allowed x.1.val y.1.val) (hf : P.returnIndices x.1.val x.2 y.1.val = ∅)
    (hr : P.returnIndices y.1.val y.2 x.1.val = P.Jp) :
    |P.lineTransition x.1.val x.2 y.1.val y.2| ≤ 4^P.Jp.card *
      ∑ a : Choices P, choiceWeight P a *
        (if (transform P a y).2 = storeMemory P (transform P a x) (x.1.val.2.gcd y.1.val.2) then
          |P.lineTransition x.1.val (transform P a x).2 y.1.val (transform P a y).2| else 0) := by
  let W := fun (q : P.primes) (a : Option (Option (ZMod q.val))) =>
    let σ := (rotationAction (Option (ZMod q.val)) a).optionCongr
    coin _ a * geomStep _ (P.flag x.1.val q) (σ (x.2 q)) (P.flag y.1.val q) (σ (y.2 q))
  let D := fun q : P.primes => q.val ∣ x.1.val.2 ∧ ¬q.val ∣ y.1.val.2
  have hloc (q : P.primes) : |lineStep (P.flag x.1.val q) (x.2 q) (P.flag y.1.val q) (y.2 q)| ≤
      (if D q then 4 else 1)*∑ a, W q a := by
    have hrq (u v : P.states) (hh : P.allowed u.val v.val) (z : P.Memory)
        (hux : ¬q.val ∣ u.val.2) (hvx : q.val ∣ v.val.2) :
        ∃ i ∈ P.Jp, (i ∈ P.returnIndices u.val z v.val ↔ z q ≠ none) := by
      obtain ⟨i,hi,he⟩ := incoming_prime_index P hH u v hh q hux hvx
      refine ⟨i,hi,?_⟩
      change i ∈ P.Jp.filter (fun j => P.atPrime z (P.incomingFactor u.val v.val j) ≠ none) ↔ _
      rw [Finset.mem_filter, and_iff_right hi, he, KcThm26.CM.MomentParams.atPrime,
        dite_eq_left q.property]
    have hbool (u : P.states) : (P.flag u.val q).isSome = true ↔ q.val ∣ u.val.2 := by
      by_cases h : q.val ∣ u.val.2 <;> simp [KcThm26.CM.MomentParams.flag,primeFlags,h]
    have hnone (u : P.states) : P.flag u.val q = none ↔ ¬q.val ∣ u.val.2 := by
      by_cases h : q.val ∣ u.val.2 <;> simp [KcThm26.CM.MomentParams.flag,primeFlags,h]
    have hstore : (P.flag x.1.val q).isSome → P.flag y.1.val q = none → y.2 q≠none := by
      intro hx hy
      obtain ⟨i,hi,hh⟩ := hrq y.1 x.1 (P.allowed_symm ha) y.2 ((hnone _).mp hy) ((hbool _).mp hx)
      exact hh.mp (hr ▸ hi)
    have hnew : P.flag x.1.val q=none → (P.flag y.1.val q).isSome → x.2 q=none := by
      intro hx hy
      obtain ⟨i,_,hh⟩ := hrq x.1 y.1 ha x.2 ((hnone _).mp hx) ((hbool _).mp hy)
      by_contra hn; have hm := hh.mpr hn; rw [hf] at hm; exact notMem_empty _ hm
    have hAtom : atom (Option (ZMod q.val)) ≤ 1/2 := by
      unfold atom
      rw [Fintype.card_option,ZMod.card,Nat.cast_add_one,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have hh : (1:ℝ) ≤ q.val := by exact_mod_cast (P.primeFact q).out.one_le
      linarith
    have h := local_center_domination _ hAtom _ _ _ _ hstore hnew
    simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, hbool,hnone, W,D] using h
  have hp := Finset.prod_le_prod₀ (s := (univ : Finset P.primes)) (fun _ _ => abs_nonneg _) (fun q _ => hloc q)
  rw [← Finset.abs_prod,Finset.prod_mul_distrib, Fintype.prod_sum] at hp
  have hc : (∏ q : P.primes, if D q then (4:ℝ) else 1) ≤ 4^P.Jp.card := by
    rw [← Finset.prod_filter,Finset.prod_const]; apply pow_le_pow_right₀ (by norm_num)
    exact departure_count P hH x.1 y.1 ha
  have hW (a : Choices P) : (∏ q, W q (a q)) = choiceWeight P a *
      (if (transform P a y).2 = storeMemory P (transform P a x) (x.1.val.2.gcd y.1.val.2) then
        |P.lineTransition x.1.val (transform P a x).2 y.1.val (transform P a y).2| else 0) := by
    change (∏ q, coin _ (a q) * geomStep _ (P.flag x.1.val q) ((transform P a x).2 q)
      (P.flag y.1.val q) ((transform P a y).2 q)) = _
    rw [Finset.prod_mul_distrib]
    exact congrArg (choiceWeight P a * ·) (all_geom P (transform P a x) (transform P a y))
  rw [← Finset.sum_congr rfl (fun a _ => hW a)]
  exact hp.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun a _ => prod_nonneg fun q _ =>
    mul_nonneg (coin_nonneg _ _) (geomStep_nonneg _ _ _ _ _)))

set_option maxHeartbeats 1000000 in
def geometricSize (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop) (x y : P.Space) : ℝ :=
  if liveStorage P m keep x y then ‖raw P m x y‖ else 0

set_option maxHeartbeats 1000000 in
theorem geometricSize_nonneg (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop) (x y : P.Space) :
    0 ≤ geometricSize P m keep x y := by unfold geometricSize; split <;> positivity

set_option maxHeartbeats 1000000 in
def centeredSize (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop) (x y : P.Space) : ℝ :=
  if pureMask P m keep x y then ‖raw P m x y‖ else 0

set_option maxHeartbeats 1000000 in
/-- Entrywise domination at the level of the full cut-off raw kernel, including
its scalar prefactor and its determinant constraint. -/
theorem centered_raw_average (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) (m : ℕ)
    (keep : P.Space → Prop) (hkeep : ∀ a x, keep x → keep (transform P a x)) (x y : P.Space) :
    centeredSize P m keep x y ≤ 4^P.Jp.card *
      ∑ a : Choices P, choiceWeight P a * geometricSize P m keep (transform P a x) (transform P a y) := by
  by_cases hh : pureMask P m keep x y
  · rw [centeredSize,ite_eq_left hh]
    obtain ⟨hx,hy,ha,hf,hr,hn⟩ := hh
    have hcut : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.allowed x.1.val y.1.val := by
      by_contra h; exact hn (by simp [raw,KcThm26.CM.MomentParams.kernelMatrix,h])
    let d := x.1.val.2.gcd y.1.val.2
    let A : ℂ := (P.prefactor x.1.val y.1.val :ℂ) * rawKernel P.ψ P.Y (KcThm26.CM.MomentParams.frequency x.1.val y.1.val)
      (y.1.val.2/d) (x.1.val.2/d)
    have hraw : ‖raw P m x y‖ = ‖A‖ * |P.lineTransition x.1.val x.2 y.1.val y.2| := by
      simp only [raw,KcThm26.CM.MomentParams.kernelMatrix,ite_eq_left hcut,norm_mul,Complex.norm_real,Real.norm_eq_abs,A,d]
    have hpoint (a : Choices P) : geometricSize P m keep (transform P a x) (transform P a y) =
        ‖A‖ * (if (transform P a y).2=storeMemory P (transform P a x) d then
        |P.lineTransition x.1.val (transform P a x).2 y.1.val (transform P a y).2| else 0) := by
      have hxc := relabel_support P (fun q => rotationAction (Option (ZMod q.val)) (a q)) x
      have hyc := relabel_support P (fun q => rotationAction (Option (ZMod q.val)) (a q)) y
      have hm : (P.support (transform P a x).2).card ≤ m ∧ (P.support (transform P a y).2).card ≤ m ∧
          P.allowed (transform P a x).1.val (transform P a y).1.val :=
        ⟨hxc.symm ▸ hcut.1, hyc.symm ▸ hcut.2.1,ha⟩
      have hnorm : ‖raw P m (transform P a x) (transform P a y)‖ =
          ‖A‖ * |P.lineTransition x.1.val (transform P a x).2 y.1.val (transform P a y).2| := by
        simp only [raw,KcThm26.CM.MomentParams.kernelMatrix,ite_eq_left hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,A,d]; rfl
      have hret₁ := (relabel_returns P a x y.1.val).trans hf
      have hret₂ := (relabel_returns P a y x.1.val).trans hr
      have hall : liveStorage P m keep (transform P a x) (transform P a y) ↔
          raw P m (transform P a x) (transform P a y)≠0 ∧ (transform P a y).2=storeMemory P (transform P a x) d := by
        refine ⟨fun h => ⟨h.1.2.2.2.2.2,h.2⟩,fun h => ⟨⟨hkeep a x hx,hkeep a y hy,ha,hret₁,hret₂,h.1⟩,h.2⟩⟩
      unfold geometricSize
      rw [hall]
      by_cases hm' : (transform P a y).2=storeMemory P (transform P a x) d
      · rw [ite_eq_left hm', ← hnorm, and_iff_left hm']
        split <;> simp_all only [not_not,norm_zero]
      · simp [hm']
    rw [hraw]
    simp_rw [hpoint,mul_left_comm (choiceWeight P _) ‖A‖, ← Finset.mul_sum]
    have hline := line_center_average P hH x y ha hf hr
    exact (mul_le_mul_of_nonneg_left hline (norm_nonneg _)).trans_eq (by ring)
  · rw [centeredSize,ite_eq_right hh]
    exact mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (choiceWeight_nonneg P a) (geometricSize_nonneg P m keep _ _))

section Positive
variable {ι A : Type*} [Fintype ι] [Fintype A]

set_option maxHeartbeats 1000000 in
private def form (μ : ι → ℝ) (G : ι → ι → ℝ) (x y : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, μ i*(‖x i‖*G i j*‖y j‖)

set_option maxHeartbeats 1000000 in
private theorem form_nonneg (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (G : ι → ι → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (x y : ι → ℂ) : 0 ≤ form μ G x y :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hμ _) (mul_nonneg (mul_nonneg (norm_nonneg _) (hG i j)) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
private theorem positive_form (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (G : ι → ι → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    {B : ℝ} (h : weightedBound μ (fun i j => (G i j:ℂ)) B) (x y : ι → ℂ) :
    form μ G x y ≤ B*length₂ μ x*length₂ μ y := by
  let n (v : ι → ℂ) (i : ι) : ℂ := (‖v i‖:ℂ)
  have hlen (v : ι → ℂ) : length₂ μ (n v) = length₂ μ v := by
    simp [length₂,energy,n]
  have hh := h (n x) (n y)
  rw [hlen,hlen,pairing_double_sum] at hh
  have he : (form μ G x y:ℂ) =
      ∑ i, ∑ j, (μ i:ℂ)*(star (n x i)*(G i j:ℂ)*n y j) := by
    simp [form,n,Complex.ofReal_sum]
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (form_nonneg μ hμ G hG x y)] at hh
  exact hh

set_option maxHeartbeats 1000000 in
private theorem abs_pairing (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ) (x y : ι → ℂ) :
    ‖pairing μ x (matVec K y)‖ ≤ form μ (fun i j => ‖K i j‖) x y := by
  rw [pairing_double_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq
  simp only [form,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hμ _),norm_star]

set_option maxHeartbeats 1000000 in
private theorem form_mono (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (U V : ι → ι → ℝ) (h : ∀ i j, U i j ≤ V i j)
    (x y : ι → ℂ) : form μ U x y ≤ form μ V x y := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)) (norm_nonneg _)) (hμ _)

set_option maxHeartbeats 1000000 in
private theorem dominated_by_positive (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (G : ι → ι → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    {B : ℝ} (hg : weightedBound μ (fun i j => (G i j:ℂ)) B) (K : ι → ι → ℂ) (h : ∀ i j, ‖K i j‖ ≤ G i j) :
    weightedBound μ K B := fun x y => (abs_pairing μ hμ K x y).trans ((form_mono μ hμ _ _ h x y).trans
      (positive_form μ hμ G hG hg x y))

set_option maxHeartbeats 1000000 in
private theorem form_average (μ : ι → ℝ) (G : A → ι → ι → ℝ) (w : A → ℝ) (c : ℝ) (x y : ι → ℂ) :
    form μ (fun i j => c*∑ a,w a*G a i j) x y = c*∑ a,w a*form μ (G a) x y := by
  unfold form
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ι))]
  simp_rw [Finset.sum_comm (s := (univ : Finset ι)) (t := (univ : Finset A))]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 1000000 in
private theorem average_bound (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (G : A → ι → ι → ℝ) (hG : ∀ a i j, 0 ≤ G a i j)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a,w a=1) {B C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ a, weightedBound μ (fun i j => (G a i j:ℂ)) B) (K : ι → ι → ℂ)
    (h : ∀ i j, ‖K i j‖ ≤ C*∑ a,w a*G a i j) : weightedBound μ K (C*B) := by
  intro x y
  apply (abs_pairing μ hμ K x y).trans
  apply (form_mono μ hμ _ _ h x y).trans
  rw [form_average]
  have hh := sum_le_sum (s := (univ : Finset A)) fun a _ => mul_le_mul_of_nonneg_left
    (positive_form μ hμ (G a) (hG a) (hg a) x y) (hw a)
  rw [← Finset.sum_mul,hm,one_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)

end Positive

set_option maxHeartbeats 1000000 in
private theorem geometric_positive (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    {B : ℝ} (hg : ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖ ≤ 1) → weightedBound P.weight (store P m keep z) B) :
    weightedBound P.weight (fun x y => (geometricSize P m keep x y:ℂ)) B := by
  let z (i j : P.Space) : ℂ := (‖raw P m i j‖:ℂ)/raw P m i j
  have hz (i j : P.Space) : ‖z i j‖ ≤ 1 := by
    simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have he (i j : P.Space) : (geometricSize P m keep i j:ℂ) = store P m keep z i j := by
    unfold geometricSize store
    split
    · rename_i hl
      dsimp only [z]
      field_simp [hl.1.2.2.2.2.2]
    · simp
  simpa only [he] using hg z hz

set_option maxHeartbeats 1000000 in
def centeredStore (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (z : P.Space → P.Space → ℂ) (x y : P.Space) : ℂ :=
  if pureMask P m keep x y then raw P m x y*z x y else 0

set_option maxHeartbeats 1000000 in
def centeredRetrieve (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (z : P.Space → P.Space → ℂ) (x y : P.Space) : ℂ :=
  if pureMask P m keep y x then raw P m x y*z x y else 0

set_option maxHeartbeats 1000000 in
/-- The full centered storage and retrieval blocks follow from the actual geometric
fork estimate. The common memory conjugations lose only `4^k`. -/
theorem centered_pure_bound (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) (m : ℕ)
    (keep : P.Space → Prop) (hkeep : ∀ a x, keep x → keep (transform P a x)) (hψeven : ∀ t, P.ψ (-t)=P.ψ t)
    {B : ℝ} (hg : ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖ ≤ 1) → weightedBound P.weight (store P m keep z) B)
    (z : P.Space → P.Space → ℂ) (hz : ∀ i j, ‖z i j‖ ≤ 1) :
    weightedBound P.weight (centeredStore P m keep z) (4^P.Jp.card*B) ∧
    weightedBound P.weight (centeredRetrieve P m keep z) (4^P.Jp.card*B) := by
  let G (a : Choices P) (x y : P.Space) := geometricSize P m keep (transform P a x) (transform P a y)
  have hG a x y : 0 ≤ G a x y := geometricSize_nonneg _ _ _ _ _
  have hb (a : Choices P) : weightedBound P.weight (fun i j => (G a i j:ℂ)) B :=
    conjugate_bound P.weight (transform P a) (relabel_weight P (fun q => rotationAction (Option (ZMod q.val)) (a q)))
      (fun i j => (geometricSize P m keep i j:ℂ)) (geometric_positive P m keep hg)
  have hsize (x y : P.Space) : 0 ≤ centeredSize P m keep x y := by unfold centeredSize; split <;> positivity
  have hforward : weightedBound P.weight (fun i j => (centeredSize P m keep i j:ℂ)) (4^P.Jp.card*B) :=
    average_bound P.weight P.weight_nonneg G hG (choiceWeight P) (choiceWeight_nonneg P) (choiceWeight_sum P)
      (by positivity) hb (fun i j => (centeredSize P m keep i j:ℂ)) (fun i j => by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hsize i j)] using centered_raw_average P hH m keep hkeep i j)
  let R (i j : P.Space) : ℝ := if pureMask P m keep j i then ‖raw P m i j‖ else 0
  have hR (i j : P.Space) : 0 ≤ R i j := by dsimp only [R]; split <;> positivity
  have hreverse : weightedBound P.weight (fun i j => (R i j:ℂ)) (4^P.Jp.card*B) := by
    apply bound_transpose hforward
    intro i j
    have h := P.kernel_balance (raw_symmetry hψeven P.Y) m i j
    change P.weight i*‖raw P m i j‖=P.weight j*‖raw P m j i‖ at h
    by_cases hl : pureMask P m keep j i
    · simpa only [R,centeredSize,ite_eq_left hl,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul] using
        congrArg (fun r:ℝ => (r:ℂ)) h
    · simp [R,centeredSize,hl]
  constructor
  · apply dominated_by_positive P.weight P.weight_nonneg _ hsize hforward
    intro i j
    by_cases h : pureMask P m keep i j
    · simp only [centeredStore,centeredSize,ite_eq_left h,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz i j)
    · simp [centeredStore,centeredSize,h]
  · apply dominated_by_positive P.weight P.weight_nonneg R hR hreverse
    intro i j
    by_cases h : pureMask P m keep j i
    · simp only [centeredRetrieve,R,ite_eq_left h,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz i j)
    · simp [centeredRetrieve,R,h]

end
end GoldbachAppendixC.Pure

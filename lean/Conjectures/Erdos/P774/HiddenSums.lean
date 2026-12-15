import Mathlib
import Conjectures.Erdos.P774.Defs
import Conjectures.Erdos.P774.NumericBounds

namespace Conjectures.Erdos.P774

noncomputable section

open scoped Classical

variable {P : Params} {A : Finset ℕ}

def protBudget (P : Params) (v : ℕ) : ℕ := (4 * v) / P.b ^ 2

def extBudget (i j : Layer P) (v : ℕ) : ℕ :=
  if i.val ≤ j.val then 4 * v * 2 ^ (j.val - i.val) else (4 * v) / 2 ^ (i.val - j.val)

def signedSumImage (S : Finset (Point A)) (B : ℕ) : Finset ℤ :=
  (intBall S.card B).image fun q =>
    ∑ k : Fin S.card, q k * ((S.equivFin.symm k).val.val : ℤ)

theorem card_signedSumImage_le (S : Finset (Point A)) (B : ℕ) :
    (signedSumImage S B).card ≤ Nat.choose (2 * S.card + B) B :=
  Finset.card_image_le.trans (card_intBall_le S.card B)

private theorem sum_point_index {M : Type} [AddCommMonoid M] (S : Finset (Point A))
    (weight : Point A → M) :
    (∑ k : Fin S.card, weight (S.equivFin.symm k).val) = ∑ x ∈ S, weight x := by
  exact (S.equivFin.symm.sum_comp (fun x : ↥S => weight x.val)).trans
    (Finset.sum_attach S weight)

theorem mem_signedSumImage_of_l1 (S : Finset (Point A)) (B : ℕ) (q : Point A → ℤ)
    (hq : (∑ x ∈ S, (q x).natAbs) ≤ B) :
    (∑ x ∈ S, q x * (x.val : ℤ)) ∈ signedSumImage S B := by
  refine Finset.mem_image.mpr ⟨fun k => q (S.equivFin.symm k).val, ?_, ?_⟩
  · rw [mem_intBall_iff]
    exact (sum_point_index S (fun x => (q x).natAbs)).trans_le hq
  · exact sum_point_index S (fun x => q x * (x.val : ℤ))

def hiddenSumSet (P : Params) (i : Layer P) (U : Bin P → Finset (Point P.A)) (v : ℕ) :
    Finset ℤ :=
  ((signedSumImage (U i.castSucc) (protBudget P v)) ×ˢ
    (Fintype.piFinset (fun j : ↥(Jset P i) =>
      signedSumImage (U j.val.castSucc) (extBudget i j.val v)))).image
        fun pair => -(pair.1 + ∑ j : ↥(Jset P i), pair.2 j)

private def logCount (size budget : ℕ) : ℝ :=
  Real.log (Nat.choose (2 * size + budget) budget : ℝ)

private theorem signed_card_exp (S : Finset (Point A)) (B : ℕ) :
    ((signedSumImage S B).card : ℝ) ≤ Real.exp (logCount S.card B) := by
  have hp : 0 < (Nat.choose (2 * S.card + B) B : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left B (2 * S.card))
  rw [logCount, Real.exp_log hp]
  exact_mod_cast card_signedSumImage_le S B

private theorem hidden_card_exp (i : Layer P) (sets : Bin P → Finset (Point P.A)) (v : ℕ) :
    ((hiddenSumSet P i sets v).card : ℝ) ≤
      Real.exp (logCount (sets i.castSucc).card (protBudget P v) +
        ∑ j ∈ Jset P i, logCount (sets j.castSucc).card (extBudget i j v)) := by
  let term := fun j : Layer P => signedSumImage (sets j.castSucc) (extBudget i j v)
  have hprod : (hiddenSumSet P i sets v).card ≤
      (signedSumImage (sets i.castSucc) (protBudget P v)).card * ∏ j ∈ Jset P i, (term j).card := by
    unfold hiddenSumSet
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product, Fintype.card_piFinset]
    exact congrArg (fun k => (signedSumImage (sets i.castSucc) (protBudget P v)).card * k)
      (Finset.prod_attach (Jset P i) (fun j => (term j).card))
  refine (Nat.cast_le (α := ℝ) |>.mpr hprod).trans ?_
  rw [Nat.cast_mul, Nat.cast_prod, Real.exp_add, Real.exp_sum]
  exact mul_le_mul (signed_card_exp _ _) (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun j _ => signed_card_exp (sets j.castSucc) (extBudget i j v)))
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Real.exp_pos _).le

private theorem score_bound (i j : Layer P) (v size : ℕ)
    (h : 2 ^ j.val * size ≤ 2 ^ (i.val + 1) * v) :
    2 * size * 2 ^ j.val ≤ 4 * v * 2 ^ i.val := by
  rw [pow_succ] at h
  calc
    _ = 2 * (2 ^ j.val * size) := by ring
    _ ≤ 2 * (2 ^ i.val * 2 * v) := Nat.mul_le_mul_left 2 h
    _ = _ := by ring

private theorem protected_log_le (base v size : ℕ) (hb : 0 < base) (hv : 1 ≤ v)
    (hs : 2 * size ≤ 4 * v) :
    logCount size (4 * v / base ^ 2) ≤
      (4 * (v : ℝ) / (base : ℝ) ^ 2) * (1 + Real.log (1 + (base : ℝ) ^ 2)) := by
  have hc := Nat.cast_div_le (α := ℝ) (m := 4 * v) (n := base ^ 2)
  push_cast at hc
  have heq : 4 * (v : ℝ) / (4 * v / (base : ℝ) ^ 2) = (base : ℝ) ^ 2 := by field_simp
  have hl := log_choose_le_left size (4 * v / base ^ 2) (4 * v) (4 * v / (base : ℝ) ^ 2)
    (by positivity) (by positivity) (by exact_mod_cast hs) hc
  rw [heq] at hl
  exact hl

private def layerCost (v dist : ℕ) : ℝ :=
  (4 * (v : ℝ) / 2 ^ dist) * (1 + Real.log (1 + (2 : ℝ) ^ (2 * dist)))

private theorem ratio_dyadic (v dist : ℕ) (hv : 1 ≤ v) :
    4 * (v : ℝ) * 2 ^ dist / (4 * v / 2 ^ dist) = (2 : ℝ) ^ (2 * dist) := by
  rw [Nat.mul_comm 2 dist, pow_mul]
  field_simp

private theorem earlier_log_le (i j : Layer P) (v size : ℕ) (hv : 1 ≤ v) (hj : j.val < i.val)
    (h : 2 ^ j.val * size ≤ 2 ^ (i.val + 1) * v) :
    logCount size (extBudget i j v) ≤ layerCost v (i.val - j.val) := by
  let dist := i.val - j.val
  have hsize := score_bound i j v size h
  rw [show i.val = dist + j.val from (Nat.sub_add_cancel hj.le).symm, pow_add, ← mul_assoc] at hsize
  have hs : 2 * size ≤ 4 * v * 2 ^ dist := Nat.le_of_mul_le_mul_right hsize (by positivity)
  have hc : (extBudget i j v : ℝ) ≤ 4 * (v : ℝ) / 2 ^ dist := by
    rw [extBudget, ite_eq_right (not_le.mpr hj)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (Nat.cast_div_le (α := ℝ) (m := 4 * v) (n := 2 ^ dist))
  have hl := log_choose_le_left size (extBudget i j v) (4 * v * 2 ^ dist) _ (by positivity)
    (by positivity) (by exact_mod_cast hs) hc
  rw [ratio_dyadic v dist hv] at hl
  exact hl

private theorem later_log_le (i j : Layer P) (v size : ℕ) (hv : 1 ≤ v) (hj : i.val ≤ j.val)
    (h : 2 ^ j.val * size ≤ 2 ^ (i.val + 1) * v) :
    logCount size (extBudget i j v) ≤ layerCost v (j.val - i.val) := by
  let dist := j.val - i.val
  have hsize := score_bound i j v size h
  rw [show j.val = dist + i.val from (Nat.sub_add_cancel hj).symm, pow_add, ← mul_assoc] at hsize
  have hs : 2 * size * 2 ^ dist ≤ 4 * v := Nat.le_of_mul_le_mul_right hsize (by positivity)
  have hD : 2 * (size : ℝ) ≤ 4 * (v : ℝ) / 2 ^ dist := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hs
  have hc : (extBudget i j v : ℝ) = 4 * (v : ℝ) * 2 ^ dist := by
    rw [extBudget, ite_eq_left hj]
    push_cast
    rfl
  have hl := log_choose_le_right size (extBudget i j v) _ _ (by positivity) (by positivity) hD hc.le
  rw [ratio_dyadic v dist hv] at hl
  exact hl

private theorem layer_costs_le (i : Layer P) (sets : Bin P → Finset (Point P.A)) (v : ℕ)
    (hv : 1 ≤ v) (hU : ∀ j : Bin P, 2 ^ j.val * (sets j).card ≤ 2 ^ (i.val + 1) * v) :
    logCount (sets i.castSucc).card (protBudget P v) +
      (∑ j ∈ Jset P i, logCount (sets j.castSucc).card (extBudget i j v)) ≤
        (v : ℝ) / (P.b : ℝ) := by
  let before := (Jset P i).filter (fun j => j.val < i.val)
  let after := (Jset P i).filter (fun j => ¬ j.val < i.val)
  let back := fun j : Layer P => i.val - j.val
  let ahead := fun j : Layer P => j.val - i.val
  let cost := fun j : Layer P => logCount (sets j.castSucc).card (extBudget i j v)
  have hb : ∀ d ∈ before.image back, 2 * P.m ≤ d := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hj
    have heq : Nat.ModEq P.g j.val i.val := (Finset.mem_filter.mp hmem).2.2
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) heq.dvd'
  have ha : ∀ d ∈ after.image ahead, 2 * P.m ≤ d := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp hj
    obtain ⟨hne, heq⟩ := (Finset.mem_filter.mp hmem).2
    have hmod : Nat.ModEq P.g i.val j.val := heq.symm
    have hlt : i.val < j.val := lt_of_le_of_ne (le_of_not_gt hge) (fun he => hne (Fin.ext he.symm))
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hmod.dvd'
  have hbefore : (∑ j ∈ before, cost j) ≤ ∑ d ∈ before.image back, layerCost v d := by
    rw [Finset.sum_image]
    · exact Finset.sum_le_sum fun j hj => earlier_log_le i j v _ hv (Finset.mem_filter.mp hj).2
        (hU j.castSucc)
    · intro left hl right hr he
      have hleft := (Finset.mem_filter.mp hl).2
      have hright := (Finset.mem_filter.mp hr).2
      apply Fin.ext
      unfold back at he
      omega
  have hafter : (∑ j ∈ after, cost j) ≤ ∑ d ∈ after.image ahead, layerCost v d := by
    rw [Finset.sum_image]
    · exact Finset.sum_le_sum fun j hj => later_log_le i j v _ hv
        (le_of_not_gt (Finset.mem_filter.mp hj).2) (hU j.castSucc)
    · intro left hl right hr he
      have hleft := (Finset.mem_filter.mp hl).2
      have hright := (Finset.mem_filter.mp hr).2
      apply Fin.ext
      unfold ahead at he
      omega
  have hsplit : (∑ j ∈ before, cost j) + (∑ j ∈ after, cost j) = ∑ j ∈ Jset P i, cost j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have htotal := hidden_sums_log_bound P.m v P.m_ge hv _ _ hb ha
  have hcast : (P.b : ℝ) = (2 : ℝ) ^ P.m := by rw [Params.b]; push_cast; rfl
  have hs : 2 * (sets i.castSucc).card ≤ 4 * v := Nat.le_of_mul_le_mul_right
    (score_bound i i v _ (hU i.castSucc)) (by positivity)
  have hprot := protected_log_le P.b v _ P.b_pos hv hs
  rw [hcast] at hprot
  rw [hcast, ← hsplit, ← add_assoc]
  exact (add_le_add (add_le_add hprot hbefore) hafter).trans htotal

theorem card_hiddenSumSet_le
    (P : Params) (i : Layer P) (U : Bin P → Finset (Point P.A)) (v : ℕ)
    (hv : 1 ≤ v)
    (hU : ∀ j : Bin P, 2 ^ j.val * (U j).card ≤ 2 ^ (i.val + 1) * v) :
    ((hiddenSumSet P i U v).card : ℝ) ≤ Real.exp ((v : ℝ) / (P.b : ℝ)) :=
  (hidden_card_exp i U v).trans (Real.exp_le_exp.mpr (layer_costs_le i U v hv hU))

def aggHiddenVec (P : Params) (i : Layer P) (rows : List (Row P × State P)) (x : Point P.A) : ℤ :=
  (rows.map (fun step =>
    if x ∈ supp step.1.f \ protectedSet step.2 i then step.1.f x else 0)).sum

private def massOn (S : Finset (Point A)) (q : Point A → ℤ) : ℕ :=
  ∑ x ∈ S, (q x).natAbs

private def valueOn (S : Finset (Point A)) (q : Point A → ℤ) : ℤ :=
  ∑ x ∈ S, q x * (x.val : ℤ)

private theorem massOn_add_le (S : Finset (Point A)) (q p : Point A → ℤ) :
    massOn S (fun x => q x + p x) ≤ massOn S q + massOn S p := by
  unfold massOn
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Int.natAbs_add_le (q x) (p x)

private theorem valueOn_add (S : Finset (Point A)) (q p : Point A → ℤ) :
    valueOn S (fun x => q x + p x) = valueOn S q + valueOn S p := by
  simp only [valueOn, add_mul, Finset.sum_add_distrib]

private theorem enlarge_domain {small large : Finset (Point A)} (hsub : small ⊆ large)
    {q : Point A → ℤ} (hsupp : ∀ x, q x ≠ 0 → x ∈ small) :
    massOn large q = massOn small q ∧ valueOn large q = valueOn small q := by
  have hz (x : Point A) (hx : x ∉ small) : q x = 0 := by
    by_contra hne
    exact hx (hsupp x hne)
  constructor
  · exact (Finset.sum_subset hsub (fun x _ hx => by simp [hz x hx])
      (f := fun x => (q x).natAbs)).symm
  · exact (Finset.sum_subset hsub (fun x _ hx => by simp [hz x hx])
      (f := fun x => q x * (x.val : ℤ))).symm

private theorem ext_add {i j : Layer P} {ka kb na nb total : ℕ}
    (ha : ExtBound i j ka na) (hb : ExtBound i j kb nb) (ht : total ≤ na + nb) :
    ExtBound i j (ka + kb) total := by
  unfold ExtBound at ha hb ⊢
  split <;> rename_i hc
  · rw [ite_eq_left hc] at ha hb
    rw [Nat.mul_add]
    exact ht.trans (Nat.add_le_add ha hb)
  · rw [ite_eq_right hc] at ha hb
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add ha hb

private def Represents (i : Layer P) (sets : Bin P → Finset (Point P.A)) (charge : ℕ)
    (total : ℤ) : Prop :=
  ∃ (q : Point P.A → ℤ) (p : Layer P → Point P.A → ℤ),
    P.b ^ 2 * massOn (sets i.castSucc) q ≤ charge ∧
    (∀ j ∈ Jset P i, ExtBound i j charge (massOn (sets j.castSucc) (p j))) ∧
    total + valueOn (sets i.castSucc) q +
      (∑ j ∈ Jset P i, valueOn (sets j.castSucc) (p j)) = 0

private theorem represents_add {i : Layer P} {sets : Bin P → Finset (Point P.A)}
    {ka kb : ℕ} {za zb : ℤ} (ha : Represents i sets ka za) (hb : Represents i sets kb zb) :
    Represents i sets (ka + kb) (za + zb) := by
  obtain ⟨qa, pa, hqa, hpa, heqa⟩ := ha
  obtain ⟨qb, pb, hqb, hpb, heqb⟩ := hb
  refine ⟨fun x => qa x + qb x, fun j x => pa j x + pb j x, ?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left _ (massOn_add_le _ qa qb)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add hqa hqb
  · intro j hj
    exact ext_add (hpa j hj) (hpb j hj) (massOn_add_le _ _ _)
  · simp only [valueOn_add, Finset.sum_add_distrib]
    linarith only [heqa, heqb]

private theorem row_size_bounds (i : Layer P) (row : Row P) (st : State P)
    (hlayer : row.layer = i) (hhid : ¬ isTransferStep P st row) :
    P.b ^ 2 * (supp row.f ∩ protectedSet st i).card ≤ (supp row.f).card ∧
    (supp row.f).card ≤ 2 * (supp row.f \ protectedSet st i).card := by
  rw [isTransferStep, hlayer] at hhid
  have hsmall := (lt_of_not_ge hhid).le
  have hb : 2 ≤ P.b ^ 2 := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left P.b_ge_two 2)
  have hhalf := (Nat.mul_le_mul_right _ hb).trans hsmall
  have hsplit := Finset.card_sdiff_add_card_inter (supp row.f) (protectedSet st i)
  exact ⟨hsmall, by omega⟩

private theorem represents_row (i : Layer P) (sets : Bin P → Finset (Point P.A))
    (row : Row P) (st : State P) (hlayer : row.layer = i) (hhid : ¬ isTransferStep P st row)
    (hw : HasExtWitness P (U st) i row.f) (hsub : ∀ j, U st j ⊆ sets j)
    (hs : supp row.f ⊆ U st i.castSucc) :
    Represents i sets (supp row.f).card (valueOn (sets i.castSucc)
      (fun x => if x ∈ supp row.f \ protectedSet st i then row.f x else 0)) := by
  obtain ⟨p, hp, heq⟩ := hw
  let keep := supp row.f ∩ protectedSet st i
  let q := fun x => if x ∈ keep then row.f x else 0
  have hs' : supp row.f ⊆ sets i.castSucc := hs.trans (hsub _)
  have hk : keep ⊆ sets i.castSucc := Finset.inter_subset_left.trans hs'
  have hq : massOn (sets i.castSucc) q = massOn keep q :=
    (enlarge_domain hk (q := q) fun x hx => by
      by_contra hnot
      exact hx (ite_eq_right hnot)).1
  have hext (j : Layer P) (hj : j ∈ Jset P i) :=
    enlarge_domain (hsub j.castSucc) (q := p j) (hp j hj).1
  refine ⟨q, p, ?_, ?_, ?_⟩
  · rw [hq]
    apply le_trans _ (row_size_bounds i row st hlayer hhid).1
    apply Nat.mul_le_mul_left
    calc
      massOn keep q ≤ ∑ _ ∈ keep, 1 := by
        apply Finset.sum_le_sum
        intro x hx
        have ht := row.htern x
        simp only [q, ite_eq_left hx]
        omega
      _ = keep.card := by simp
  · intro j hj
    rw [(hext j hj).1]
    exact (hp j hj).2
  · have hsum : (∑ j ∈ Jset P i, valueOn (sets j.castSucc) (p j)) =
        ∑ j ∈ Jset P i, valueOn (U st j.castSucc) (p j) :=
      Finset.sum_congr rfl fun j hj => (hext j hj).2
    have hsplit : (fun x => (if x ∈ supp row.f \ protectedSet st i then row.f x else 0) + q x) =
        row.f := by
      funext x
      by_cases hx : x ∈ supp row.f
      · by_cases hprot : x ∈ protectedSet st i <;>
          simp only [q, keep, Finset.mem_inter, Finset.mem_sdiff, hx, hprot] <;> simp
      · have hz : row.f x = 0 := by simpa only [mem_supp, not_not] using hx
        simp [q, hz]
    rw [← valueOn_add, hsplit, (enlarge_domain hs' (q := row.f)
      (fun _ hn => mem_supp.mpr hn)).2, hsum]
    exact heq

private theorem represents_rows (i : Layer P) (sets : Bin P → Finset (Point P.A))
    (rows : List (Row P × State P))
    (hrows : ∀ step ∈ rows, step.1.layer = i ∧ ¬ isTransferStep P step.2 step.1 ∧
      HasExtWitness P (U step.2) i step.1.f ∧ (∀ j : Bin P, U step.2 j ⊆ sets j) ∧
      supp step.1.f ⊆ U step.2 i.castSucc) :
    (rows.map (fun step => (supp step.1.f).card)).sum ≤
        2 * (rows.map (fun step => (supp step.1.f \ protectedSet step.2 i).card)).sum ∧
    Represents i sets (rows.map (fun step => (supp step.1.f).card)).sum
      (valueOn (sets i.castSucc) (aggHiddenVec P i rows)) := by
  induction rows with
  | nil =>
    refine ⟨by simp, fun x => 0, fun _ _ => 0, by simp [massOn], ?_, ?_⟩
    · intro j _
      simp [ExtBound, massOn]
    · simp [valueOn, aggHiddenVec]
  | cons step tail ih =>
    obtain ⟨hlayer, hhid, hw, hsub, hs⟩ := hrows step List.mem_cons_self
    obtain ⟨hsizes, hrest⟩ := ih (fun item hm => hrows item (List.mem_cons_of_mem _ hm))
    have hrow := represents_row i sets step.1 step.2 hlayer hhid hw hsub hs
    have hvec : aggHiddenVec P i (step :: tail) = fun x =>
        (if x ∈ supp step.1.f \ protectedSet step.2 i then step.1.f x else 0) +
        aggHiddenVec P i tail x := by
      funext x
      simp only [aggHiddenVec, List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, hvec, valueOn_add]
    exact ⟨Nat.add_le_add (row_size_bounds i step.1 step.2 hlayer hhid).2 hsizes,
      represents_add hrow hrest⟩

private theorem ext_mass_le {i j : Layer P} {charge norm v : ℕ}
    (he : ExtBound i j charge norm) (hc : charge ≤ 4 * v) : norm ≤ extBudget i j v := by
  unfold ExtBound at he
  unfold extBudget
  split <;> rename_i hdir
  · rw [ite_eq_left hdir] at he
    rw [Nat.mul_comm (4 * v)]
    exact he.trans (Nat.mul_le_mul_left _ hc)
  · rw [ite_eq_right hdir] at he
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm norm]
    exact he.trans hc

theorem aggHiddenVec_sum_mem_hiddenSumSet
    (P : Params) (i : Layer P) (U_final : Bin P → Finset (Point P.A)) (v : ℕ)
    (hUi : (U_final i.castSucc).card ≤ 2 * v)
    (rows : List (Row P × State P))
    (hrows : ∀ step ∈ rows,
      step.1.layer = i ∧
      ¬ isTransferStep P step.2 step.1 ∧
      HasExtWitness P (U step.2) i step.1.f ∧
      (∀ j : Bin P, U step.2 j ⊆ U_final j) ∧
      supp step.1.f ⊆ U step.2 i.castSucc)
    (hcanc : (rows.map (fun step => (supp step.1.f \ protectedSet step.2 i).card)).sum ≤
      (U_final i.castSucc).card) :
    (∑ x ∈ U_final i.castSucc, aggHiddenVec P i rows x * (x.val : ℤ)) ∈
      hiddenSumSet P i U_final v := by
  obtain ⟨hsizes, q, p, hq, hp, heq⟩ := represents_rows i U_final rows hrows
  have hc : (rows.map (fun step => (supp step.1.f).card)).sum ≤ 4 * v := by omega
  have hprot : massOn (U_final i.castSucc) q ≤ protBudget P v := by
    rw [protBudget, Nat.le_div_iff_mul_le (pow_pos P.b_pos _), Nat.mul_comm]
    exact hq.trans hc
  let target := fun j : Layer P => valueOn (U_final j.castSucc) (p j)
  refine Finset.mem_image.mpr ⟨(valueOn (U_final i.castSucc) q,
    fun j : ↥(Jset P i) => target j.val), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_signedSumImage_of_l1 _ _ q hprot
  · apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_signedSumImage_of_l1 _ _ (p j.val) (ext_mass_le (hp j.val j.property) hc)
  · change -(valueOn (U_final i.castSucc) q + ∑ j : ↥(Jset P i), target j.val) =
      valueOn (U_final i.castSucc) (aggHiddenVec P i rows)
    rw [Finset.sum_coe_sort (f := target)]
    unfold target
    linarith only [heq]

end

end Conjectures.Erdos.P774

import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Mark
open Erdos821.Blueprint.Graph hiding ResiduePath
open Erdos821.S2Core
theorem tiltedMu_eq_Vinv_mul_charge (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (g : P.Group) (p : P.Prime g) :
    tiltedMu F P n g p = (P.V g)⁻¹ * ((p.val * baselinePrime F n p.val : ℝ)⁻¹) := by
  simp [tiltedMu, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
theorem unsharedTargetSlots_card {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (g : P.Group) :
    (Finset.univ.filter (fun j : Fin (J + ell) => ¬ν.shared g j)).card = ν.t g := by
  classical
  let U : Finset (Fin (J + ell)) := Finset.univ.filter (fun j => ¬ν.shared g j)
  let S : Finset (Fin (J + ell)) := Finset.univ.filter (fun j => ν.shared g j)
  let R : Finset (Fin J) := Finset.univ \ ν.changed g
  have hslot : Function.Injective ν.slot := by
    intro i j hij
    apply Fin.ext
    simpa [Pattern.slot] using congrArg Fin.val hij
  have hshared : S = R.image ν.slot := by
    ext j
    simp [S, R, Pattern.shared, and_comm, eq_comm]
  have hsharedCard : S.card = R.card := by
    rw [hshared]
    exact Finset.card_image_of_injective _ hslot
  have hpartition : S.card + U.card = J + ell := by
    dsimp [S, U]
    simpa using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (J + ell))))
      (p := fun j : Fin (J + ell) => ν.shared g j))
  have hR : R.card + (ν.changed g).card = J := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ν.changed g))
    simpa [R] using h
  rw [hsharedCard] at hpartition
  change U.card = ν.t g
  dsimp [Pattern.t]
  omega
def freshTargetSlots {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬(A.pattern (Q.pattern i)).shared g.val j ∧
    j ∉ Q.promotionSlots S i g)
theorem freshTargetSlots_card {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin n) (g : P.BigGroup) :
    (freshTargetSlots Q S i g).card + (Q.promotionSlots S i g).card =
      (A.pattern (Q.pattern i)).t g.val := by
  classical
  let ν := A.pattern (Q.pattern i)
  let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
  let B := Q.promotionSlots S i g
  have hset : freshTargetSlots Q S i g = U \ B := by
    ext j
    simp [freshTargetSlots, U, B, ν, Finset.mem_sdiff, Finset.mem_filter]
  have hsub : B ⊆ U := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
  have hU : U.card = ν.t g.val := by
    simpa [U, ν] using unsharedTargetSlots_card ν g.val
  calc
    _ = (U \ B).card + B.card := by rw [hset]
    _ = U.card := Finset.card_sdiff_add_card_eq_card hsub
    _ = ν.t g.val := hU
    _ = (A.pattern (Q.pattern i)).t g.val := by rfl
theorem initialMark_factorization {F: FixedData} {P: PrimeGroups} {M n: ℕ}
    (g : P.Group) (a : Fin M → P.Prime g) :
    (∏ j : Fin M, tiltedMu F P n g (a j)) =
      (P.V g) ^ (-(M : ℤ)) *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
  calc
    _ = ∏ j : Fin M, (P.V g)⁻¹ * ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      exact tiltedMu_eq_Vinv_mul_charge F P n g (a j)
    _ = (P.V g)⁻¹ ^ M *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (P.V g) ^ (-(M : ℤ)) *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
      congr 1
      simp [zpow_neg, zpow_natCast, inv_pow]
theorem edgeFreshMark_factorization {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)
    (hV : P.V g.val ≠ 0) :
    (∏ j : Fin (J + F.ell),
      if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
      else tiltedMu F P n g.val (Q.target i g.val j)) *
        (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ)) =
      (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
        (∏ j ∈ freshTargetSlots Q S i g,
          ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by
  classical
  let ν := A.pattern (Q.pattern i)
  let B := Q.promotionSlots S i g
  let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
  let W := freshTargetSlots Q S i g
  have hset : W = U \ B := by
    ext j
    simp [freshTargetSlots, U, W, B, ν, Finset.mem_sdiff, Finset.mem_filter]
  have hprod :
      (∏ j : Fin (J + F.ell),
        if ν.shared g.val j ∨ j ∈ B then 1 else tiltedMu F P n g.val (Q.target i g.val j)) =
        ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by
    calc
      _ = ∏ j : Fin (J + F.ell),
          if j ∈ W then tiltedMu F P n g.val (Q.target i g.val j) else 1 := by
        apply Finset.prod_congr rfl
        intro j hj
        by_cases hs : ν.shared g.val j <;> by_cases hb : j ∈ B <;>
          simp [freshTargetSlots, W, B, ν, hs, hb]
      _ = ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by simp [Finset.univ_inter]
  have htilt :
      (∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j)) =
        (P.V g.val)⁻¹ ^ W.card *
          (∏ j ∈ W,
            ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by
    calc
      _ = ∏ j ∈ W,
          (P.V g.val)⁻¹ *
            ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        exact tiltedMu_eq_Vinv_mul_charge F P n g.val (Q.target i g.val j)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const]
  have hcard : W.card + B.card = ν.t g.val := by
    simpa [W, B, ν] using freshTargetSlots_card Q S i g
  have hpow :
      (P.V g.val)⁻¹ ^ W.card * (P.V g.val) ^ (-((B.card : ℕ) : ℤ)) =
        (P.V g.val) ^ (-((ν.t g.val : ℕ) : ℤ)) := by
    rw [show (P.V g.val)⁻¹ ^ W.card =
      (P.V g.val) ^ (-((W.card : ℕ) : ℤ)) by simp [zpow_neg, zpow_natCast, inv_pow]]
    rw [← zpow_add₀ hV]
    congr 1
    have hc : (W.card : ℤ) + (B.card : ℤ) = (ν.t g.val : ℤ) := by exact_mod_cast hcard
    omega
  rw [hprod, htilt]
  calc
    _ = ((P.V g.val)⁻¹ ^ W.card * (P.V g.val) ^ (-((B.card : ℕ) : ℤ))) *
        (∏ j ∈ W,
          ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by ring
    _ = _ := by rw [hpow]
theorem spanGhost_product_some {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) (birth stop : Fin (n + 1))
    (hspan : S g p = some (birth, stop)) :
    (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
      (if birth ∈ Q.activeVisits g p then 1
        else -eta F n birth * ((p.val * baselinePrime F n p.val : ℝ)⁻¹)) *
      (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
      (∏ i ∈ Finset.univ.filter
          (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p),
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) := by
  classical
  let active := Q.activeVisits g p
  let charge : ℝ := (p.val * baselinePrime F n p.val : ℝ)⁻¹
  have hbeforeafter (i : Fin (n + 1)) :
      (Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
        ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0) ↔
        birth < i ∧ i < stop ∧ i ∉ active ∧
          ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 := by
    simp only [ResiduePath.pendingBefore, ResiduePath.pendingAfter, hspan,
      ResiduePath.spanAnchor]
    constructor
    · rintro ⟨⟨hbi, _, hnot⟩, ⟨_, hiz, _⟩, hz⟩
      exact ⟨hbi, hiz, hnot, hz⟩
    · rintro ⟨hbi, hiz, hnot, hz⟩
      exact ⟨⟨hbi, le_of_lt hiz, hnot⟩, ⟨le_of_lt hbi, hiz, hnot⟩, hz⟩
  have hbirth (i : Fin (n + 1)) :
      Q.ghostBirthAt g p (S g p) i ↔ i = birth ∧ birth ∉ active := by
    simp only [ResiduePath.ghostBirthAt, hspan]
    constructor
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
  have hstop (i : Fin (n + 1)) :
      Q.ghostStopAt g p (S g p) i ↔ i = stop ∧ stop ∉ active := by
    simp only [ResiduePath.ghostStopAt, hspan]
    constructor
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
  have hpoint (i : Fin (n + 1)) :
      Q.spanGhostFactor S i g p =
        (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
        (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
        (if birth < i ∧ i < stop ∧ i ∉ active ∧
            ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) := by
    simp only [ResiduePath.spanGhostFactor, hbirth i, hstop i, hbeforeafter i]
    by_cases hb : i = birth
    · by_cases hs : i = stop
      · have hbs : birth = stop := hb.symm.trans hs
        simp [hb, hbs, charge]
      · have hne : birth ≠ stop := by
          intro h
          exact hs (hb.trans h)
        simp [hb, hne, charge]
    · by_cases hs : i = stop
      · have hne : birth ≠ stop := by
          intro h
          exact hb (hs.trans h.symm)
        have hne' : stop ≠ birth := Ne.symm hne
        simp [hs, hne']
      · simp [hb, hs]
  have hbprod :
      (∏ i : Fin (n + 1), if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
        if birth ∈ active then 1 else -eta F n birth * charge := by
    by_cases hb : birth ∈ active
    · simp [hb]
    · have hfac (i : Fin (n + 1)) :
          (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
            if i = birth then -eta F n birth * charge else 1 := by
        by_cases hi : i = birth <;> simp [hi, hb]
      simp_rw [hfac]
      simp [Finset.prod_ite_eq', hb]
  have hsprod :
      (∏ i : Fin (n + 1), if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
        if stop ∈ active then 1 else -eta F n stop := by
    by_cases hs : stop ∈ active
    · simp [hs]
    · have hfac (i : Fin (n + 1)) :
          (if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
            if i = stop then -eta F n stop else 1 := by
        by_cases hi : i = stop <;> simp [hi, hs]
      simp_rw [hfac]
      simp [Finset.prod_ite_eq', hs]
  have hiprod :
      (∏ i : Fin (n + 1),
        if birth < i ∧ i < stop ∧ i ∉ active ∧
            ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) =
      ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ active),
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1 := by
    calc
      _ = ∏ i : Fin (n + 1),
          if birth < i ∧ i < stop ∧ i ∉ active then
            (if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
              then visitQ F.q n i else 1)
          else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hbi : birth < i
        · by_cases hiz : i < stop
          · by_cases hnot : i ∉ active <;> by_cases hz :
                ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 <;>
              simp [hbi, hiz, hnot, hz]
          · simp [hiz]
        · simp [hbi]
      _ = _ := (Finset.prod_filter _ _).symm
  calc
    _ = ∏ i : Fin (n + 1),
        ((if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
          (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
          (if birth < i ∧ i < stop ∧ i ∉ active ∧
              ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
            then visitQ F.q n i else 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hpoint i
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hbprod, hsprod, hiprod]
theorem spanWeight_some_ghost_scalar {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) (birth stop : Fin (n + 1))
    (hspan : S g p = some (birth, stop))
    (hvalid : Q.spanValid g p (some (birth, stop))) :
    (if birth ∈ Q.activeVisits g p then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
        Q.spanWeight g p (some (birth, stop)) := by
  classical
  have hghost := spanGhost_product_some Q S g p birth stop hspan
  let I : Finset (Fin (n + 1)) := Finset.univ.filter
    (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p)
  have hinterior :
      Finset.prod I (fun i =>
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) =
      Finset.prod I (fun i =>
        1 - eta F n i *
          if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hz : ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
    · have hz' :
          ((Q.offset i : ℤ) : ZMod p.val) - ((Q.offset birth : ℤ) : ZMod p.val) = 0 := by
        simpa only [Int.cast_sub] using hz
      simp [hz', eta]
    · have hz' :
          ¬(((Q.offset i : ℤ) : ZMod p.val) - ((Q.offset birth : ℤ) : ZMod p.val) = 0) := by
        simpa only [Int.cast_sub] using hz
      simp [hz']
  rw [hghost]
  unfold ResiduePath.spanWeight
  simp only [hvalid]
  rw [hinterior]
  let c : ℝ := (p.val * baselinePrime F n p.val : ℝ)⁻¹
  have hbirthFactor :
      (if birth ∈ Q.activeVisits g p then c else 1) *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * c) =
          c * (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) := by
    by_cases hb : birth ∈ Q.activeVisits g p <;> simp [hb, c]; ring
  have hres (i : Fin (n + 1)) :
      ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) =
        ((-Q.offset birth + Q.offset i : ℤ) : ZMod p.val) := by
    congr 1
    ring
  have hprod :
      Finset.prod I (fun i => 1 - eta F n i *
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) =
      Finset.prod (Finset.univ.filter
          (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p)) (fun i =>
        1 - eta F n i *
          if ((-Q.offset birth + Q.offset i : ℤ) : ZMod p.val) = 0 then 1 else 0) := by
    apply Finset.prod_congr
    · simp [I]
    · intro i hi
      simp [hres i]
  calc
    _ = ((if birth ∈ Q.activeVisits g p then c else 1) *
          (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * c)) *
        ((if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
          Finset.prod I (fun i => 1 - eta F n i *
            if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)) := by ring
    _ = _ := by
      rw [hbirthFactor]
      simp only [ite_true]
      rw [show c = (p.val : ℝ)⁻¹ * (baselinePrime F n p.val)⁻¹ by
        dsimp [c]
        rw [mul_inv_rev]
        ring]
      rw [hprod]
      ring
theorem spanWeight_scalarFactor {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val)
    (hvalid : Q.spanValid g p (S g p)) :
    (match S g p with
      | none => (1 : ℝ)
      | some (birth, _) => if birth ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
        Q.spanWeight g p (S g p) := by
  classical
  cases hspan : S g p with
  | none =>
      have hactive : Q.activeVisits g p = ∅ := by
        simpa [hspan, ResiduePath.spanValid] using hvalid
      simp [hspan, ResiduePath.spanWeight, ResiduePath.spanGhostFactor, ResiduePath.ghostBirthAt, ResiduePath.ghostStopAt,
        ResiduePath.pendingBefore, ResiduePath.pendingAfter, hactive]
  | some pair =>
      rcases pair with ⟨birth, stop⟩
      have hvalid' : Q.spanValid g p (some (birth, stop)) := by simpa [hspan] using hvalid
      simpa [hspan] using
        spanWeight_some_ghost_scalar Q S g p birth stop hspan hvalid'
theorem activeVisits_iff_label {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (g : P.BigGroup)
    (p : P.Prime g.val) (i : Fin (n + 1)) :
    i ∈ Q.activeVisits g p ↔ ∃ j : Fin (J + F.ell), Q.labels i g.val j = p := by
  simp [ResiduePath.activeVisits]
theorem freshTarget_birth_eq {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell))
    (hj : j ∈ freshTargetSlots Q S i g) :
    ∃ stop, S g (Q.target i g.val j) = some (i.succ, stop) := by
  classical
  let ν := A.pattern (Q.pattern i)
  let p := Q.target i g.val j
  have hfresh := (Finset.mem_filter.mp hj).2
  have htarget : i.succ ∈ Q.activeVisits g p := Q.target_activeVisit i g j
  have hnotPrev : i.castSucc ∉ Q.activeVisits g p := by
    intro hprev
    obtain ⟨h, hlab⟩ := (activeVisits_iff_label Q g p i.castSucc).mp hprev
    let js := (Q.sourcePerm i g.val).symm h
    have hsource : Q.source i g.val js = Q.target i g.val j := by
      calc
        _ = Q.labels i.castSucc g.val h := by
          simp [Erdos821.S2Core.ResiduePath.source, PrimeGroups.act, js]
        _ = p := hlab
        _ = _ := rfl
    have hhitA := Q.span_active_hit S hS i.castSucc g p hprev
    have hhitB := Q.span_active_hit S hS i.succ g p htarget
    have hdivA : (p.val : ℤ) ∣ Q.offset i.castSucc - Q.spanAnchor (S g p) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitA
    let kk : ℤ := if Erdos821.S2Core.edgeForward i then A.k else -A.k
    have hstep : Q.step i = kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      dsimp [Erdos821.S2Core.ResiduePath.step, kk, Erdos821.S2Core.edgeDelta]
      split_ifs <;> ring
    have hoff : Q.offset i.succ - Q.spanAnchor (S g p) =
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      rw [residuePath_offset_succ, hstep]
      ring
    have hdivB : (p.val : ℤ) ∣
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitB
      rw [← hoff]
      exact h
    have hkk : ¬ (p.val : ℤ) ∣ kk := by
      dsimp [kk]
      by_cases hf : Erdos821.S2Core.edgeForward i
      · simpa [hf] using hk g p
      · simpa [hf] using hk g p
    have hdivA' : ((Q.source i g.val js).val : ℤ) ∣
        Q.offset i.castSucc - Q.spanAnchor (S g p) := by
      rw [hsource]
      exact hdivA
    have hdivB' : ((Q.source i g.val js).val : ℤ) ∣
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      rw [hsource]
      exact hdivB
    have hkk' : ¬ ((Q.source i g.val js).val : ℤ) ∣ kk := by
      simpa [hsource] using hkk
    have hshared := Erdos821.S2Core.active_both_shared ν (Q.source i) (Q.target i)
      (Q.free i) (Q.source_injective hQ i) (Q.target_injective hQ i)
      (hQ.2 i).1 (hQ.2 i).2 g.val js j hsource
      (Q.offset i.castSucc - Q.spanAnchor (S g p)) kk
      hdivA' hdivB' hkk'
    exact hfresh.1 hshared.2.1
  rcases hspan : S g p with _ | ⟨birth, stop⟩
  · have hnone := hS g p
    rw [hspan] at hnone
    simp [ResiduePath.spanValid] at hnone
    exact False.elim ((Finset.ne_empty_of_mem htarget) hnone)
  · have hv := hS g p
    rw [hspan] at hv
    have hbounds := hv.2.2.1 i.succ htarget
    by_cases heq : birth = i.succ
    · exact ⟨stop, by simp [heq]⟩
    · have hlt : birth < i.succ := lt_of_le_of_ne hbounds.1 heq
      have hltVal : birth.val < i.val + 1 := by
        have h := Fin.lt_def.mp hlt
        simpa using h
      have hlePrevVal : birth.val ≤ i.val := by omega
      have hstopLeVal : i.val + 1 ≤ stop.val := by
        have h := Fin.le_iff_val_le_val.mp hbounds.2
        simpa only [Fin.val_succ] using h
      have hltStopVal : i.val < stop.val := by omega
      have hlePrev : birth ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simpa using hlePrevVal
      have hltStop : i.castSucc < stop := by
        apply Fin.lt_def.mpr
        simpa using hltStopVal
      have hpending : Q.pendingAfter g p (some (birth, stop)) i.castSucc := by
        change birth ≤ i.castSucc ∧ i.castSucc < stop ∧ i.castSucc ∉ Q.activeVisits g p
        exact ⟨hlePrev, hltStop, hnotPrev⟩
      have hpendingPrime : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hspan]
        exact hpending
      have hprom : j ∈ Q.promotionSlots S i g := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hfresh.1, hpendingPrime⟩⟩
      exact False.elim (hfresh.2 hprom)
theorem active_birth_has_freshTarget {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val) (stop : Fin (n + 1))
    (hspan : S g p = some (i.succ, stop))
    (hactive : i.succ ∈ Q.activeVisits g p) :
    ∃ j, j ∈ freshTargetSlots Q S i g ∧ Q.target i g.val j = p := by
  classical
  let ν := A.pattern (Q.pattern i)
  obtain ⟨h, hlabel⟩ := (activeVisits_iff_label Q g p i.succ).mp hactive
  let j := (Q.targetPerm i g.val).symm h
  have htarget : Q.target i g.val j = p := by
    dsimp [j, Erdos821.S2Core.ResiduePath.target, PrimeGroups.act]
    simpa using hlabel
  have hnotShared : ¬ν.shared g.val j := by
    intro hshared
    have hcompat := (hQ.2 i).1 g.val j hshared
    have hlabel' : Q.labels i.castSucc g.val (Q.sourcePerm i g.val j) = p := by
      simpa [Erdos821.S2Core.ResiduePath.source, PrimeGroups.act] using hcompat.trans htarget
    have hp : i.castSucc ∈ Q.activeVisits g p :=
      (activeVisits_iff_label Q g p i.castSucc).2 ⟨Q.sourcePerm i g.val j, hlabel'⟩
    have hv := hS g p
    rw [hspan] at hv
    have hpos : i.castSucc < i.succ := by
      apply Fin.lt_def.mpr
      simp
    have hbound := (hv.2.2.1 i.castSucc hp).1
    exact (not_le_of_gt hpos) hbound
  have hnotPromotion : j ∉ Q.promotionSlots S i g := by
    intro hj
    have hpending := (Finset.mem_filter.mp hj).2.2
    have hmem := (Finset.mem_filter.mp hpending).2
    rw [htarget, hspan] at hmem
    simp [ResiduePath.pendingAfter] at hmem
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htarget⟩
  exact ⟨hnotShared, hnotPromotion⟩
theorem freshTargetSlots_image_eq {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) :
    ((freshTargetSlots Q S i g).image (Q.target i g.val)) =
      (Finset.univ.filter (fun p : P.Prime g.val =>
        (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p)) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj, htarget⟩ := Finset.mem_image.mp hp
    obtain ⟨stop, hborn⟩ := freshTarget_birth_eq Q S hQ hS hk i g j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · exact ⟨stop, by simpa [htarget] using hborn⟩
    · simpa [htarget] using Q.target_activeVisit i g j
  · intro hp
    obtain ⟨⟨stop, hborn⟩, hactive⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj, htarget⟩ :=
      active_birth_has_freshTarget Q S hQ hS i g p stop hborn hactive
    exact Finset.mem_image.mpr ⟨j, hj, htarget⟩
theorem freshCharge_product_eq {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) :
    (∏ j ∈ freshTargetSlots Q S i g,
      ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      if (∃ stop, S g p = some (i.succ, stop)) ∧
          i.succ ∈ Q.activeVisits g p then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  calc
    _ = ∏ p ∈ (freshTargetSlots Q S i g).image (Q.target i g.val),
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ := by
      rw [Finset.prod_image (fun j hj k hk he => Q.target_injective hQ i g.val he)]
    _ = _ := by
      rw [freshTargetSlots_image_eq Q S hQ hS hk i g]
      symm
      simpa using (Fintype.prod_ite_mem
        (s := Finset.univ.filter (fun p : P.Prime g.val =>
          (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p))
        (f := fun p => (p.val * baselinePrime F n p.val : ℝ)⁻¹))
theorem initialCharge_product_eq {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (hQ : Q.Valid) (g : P.BigGroup) :
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  let f := fun j : Fin (J + F.ell) => Q.labels 0 g.val j
  have himage : (Finset.univ.image f) =
      (Finset.univ.filter (fun p : P.Prime g.val => 0 ∈ Q.activeVisits g p)) := by
    ext p
    simp [f, ResiduePath.activeVisits]
  calc
    _ = ∏ p ∈ Finset.univ.image f, (p.val * baselinePrime F n p.val : ℝ)⁻¹ := by
      rw [Finset.prod_image (fun j hj k hk he => hQ.1 0 g.val he)]
    _ = _ := by
      rw [himage]
      symm
      simpa using (Fintype.prod_ite_mem
        (s := Finset.univ.filter (fun p : P.Prime g.val => 0 ∈ Q.activeVisits g p))
        (f := fun p => (p.val * baselinePrime F n p.val : ℝ)⁻¹))
theorem exists_fin_succ_eq {n: ℕ} (b: Fin (n + 1)) (hb: b ≠ 0) :
    ∃ i : Fin n, i.succ = b := by
  have hbval : 0 < b.val := by
    by_contra h
    have hz : b.val = 0 := by omega
    apply hb
    apply Fin.ext
    exact hz
  let i : Fin n := ⟨b.val - 1, by omega⟩
  refine ⟨i, ?_⟩
  apply Fin.ext
  simp only [Fin.val_succ]
  simp [i]
  omega
theorem freshBirthIndicator_product {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (∏ i : Fin n,
      if (∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      if (∃ i : Fin n, ∃ stop, S g p = some (i.succ, stop) ∧
          i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
  classical
  have huniq (i j : Fin n)
      (hi : ∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p)
      (hj : ∃ stop, S g p = some (j.succ, stop) ∧ j.succ ∈ Q.activeVisits g p) : i = j := by
    obtain ⟨s₁, hs₁, _⟩ := hi
    obtain ⟨s₂, hs₂, _⟩ := hj
    have hpair : (i.succ, s₁) = (j.succ, s₂) :=
      Option.some.inj (hs₁.symm.trans hs₂)
    have hs : i.succ = j.succ := congrArg Prod.fst hpair
    apply Fin.ext
    have hv := congrArg Fin.val hs
    simp only [Fin.val_succ] at hv
    omega
  simpa using Fintype.prod_ite_eq_ite_exists
    (fun i : Fin n => ∃ stop, S g p = some (i.succ, stop) ∧
      i.succ ∈ Q.activeVisits g p) huniq
    ((p.val * baselinePrime F n p.val : ℝ)⁻¹)
theorem initialFreshCharge_single_prime {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (g : P.BigGroup) (p : P.Prime g.val) :
    (if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin n,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      (match S g p with
        | none => (1 : ℝ)
        | some (birth, _) => if birth ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  have hprod := freshBirthIndicator_product Q S g p
  have hpred (i : Fin n) :
      (∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p) ↔
      (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p := by
    constructor
    · rintro ⟨stop, hs, ha⟩
      exact ⟨⟨stop, hs⟩, ha⟩
    · rintro ⟨⟨stop, hs⟩, ha⟩
      exact ⟨stop, hs, ha⟩
  have hprodOut :
      (∏ i : Fin n,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      if (∃ i : Fin n, (∃ stop, S g p = some (i.succ, stop)) ∧
          i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
    simpa only [hpred] using hprod
  cases hspan : S g p with
  | none =>
      have hactive : Q.activeVisits g p = ∅ := by
        simpa [hspan, ResiduePath.spanValid] using hS g p
      simp [hactive]
  | some pair =>
      rcases pair with ⟨birth, stop⟩
      have hprod' :
          (∏ i : Fin n,
            if (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
                i.succ ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
          if (∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
              i.succ ∈ Q.activeVisits g p) then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
        simpa [hspan] using hprodOut
      have hvalid : Q.spanValid g p (some (birth, stop)) := by
        simpa [hspan] using hS g p
      have hborn :
          (∃ i : Fin n, ∃ stop', S g p = some (i.succ, stop') ∧
            i.succ ∈ Q.activeVisits g p) ↔
          birth ≠ 0 ∧ birth ∈ Q.activeVisits g p := by
        constructor
        · rintro ⟨i, stop', he, hi⟩
          have hpair : (birth, stop) = (i.succ, stop') :=
            Option.some.inj (hspan.symm.trans he)
          have hbirth : birth = i.succ := congrArg Prod.fst hpair
          refine ⟨?_, ?_⟩
          · intro hz
            have hv := congrArg Fin.val hbirth
            rw [hz] at hv
            simp only [Fin.val_zero, Fin.val_succ] at hv
            omega
          · simpa [hbirth] using hi
        · rintro ⟨hb, hbact⟩
          obtain ⟨i, hi⟩ := exists_fin_succ_eq birth hb
          refine ⟨i, stop, ?_, ?_⟩
          · exact hspan.trans (congrArg
              (fun b : Fin (n + 1) => some (b, stop)) hi.symm)
          · simpa [hi] using hbact
      have hborn' :
          (∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
            i.succ ∈ Q.activeVisits g p) ↔
          birth ≠ 0 ∧ birth ∈ Q.activeVisits g p := by
        simpa [hspan, exists_and_left] using hborn
      have hzero : 0 ∈ Q.activeVisits g p ↔ birth = 0 ∧ birth ∈ Q.activeVisits g p := by
        constructor
        · intro h0
          have hle : birth.val ≤ 0 :=
            Fin.le_iff_val_le_val.mp (hvalid.2.2.1 0 h0).1
          have hval : birth.val = 0 := Nat.eq_zero_of_le_zero hle
          have hb0 : birth = 0 := Fin.ext hval
          exact ⟨hb0, by simpa [hb0] using h0⟩
        · rintro ⟨hb, hbact⟩
          simpa [hb] using hbact
      rw [hprod']
      simp only [hzero, hborn']
      simp
      by_cases hb : birth ∈ Q.activeVisits g p <;>
        by_cases hz : birth = 0 <;> simp [hb, hz]
theorem initialFreshCharge_product_eq {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (g : P.BigGroup) :
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹) *
      (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
        ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      match S g p with
      | none => (1 : ℝ)
      | some (birth, _) => if birth ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  have hinit := initialCharge_product_eq Q hQ g
  have hfresh (i : Fin n) := freshCharge_product_eq Q S hQ hS hk i g
  have hfreshProd :
      (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
        ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
      (∏ i : Fin n, ∏ p : P.Prime g.val,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hfresh i
  calc
    _ = (∏ p : P.Prime g.val,
          if 0 ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
        (∏ p : P.Prime g.val, ∏ i : Fin n,
          if (∃ stop, S g p = some (i.succ, stop)) ∧
              i.succ ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
      rw [hinit, hfreshProd, Finset.prod_comm]
    _ = ∏ p : P.Prime g.val,
        ((if 0 ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
          ∏ i : Fin n,
            if (∃ stop, S g p = some (i.succ, stop)) ∧
                i.succ ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
      rw [← Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact initialFreshCharge_single_prime Q S hS g p
theorem SpanMarkWeightTask_proof: Erdos821.S2Core.SpanMarkWeightTask := by
  intro F P J m n A Q S hQ hS hk g hV
  classical
  let initialCharge :=
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹)
  let freshCharge :=
    (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
      ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹)
  let ghostFactor :=
    (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p)
  have hinitV :
      (∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) =
        (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) * initialCharge := by
    calc
      _ = (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
          (∏ j : Fin (J + F.ell),
            ((Q.labels 0 g.val j).val * baselinePrime F n
              (Q.labels 0 g.val j).val : ℝ)⁻¹) :=
        initialMark_factorization (F := F) (P := P) (M := J + F.ell) (n := n)
          g.val (fun j => Q.labels 0 g.val j)
      _ = _ := by
        congr 1
  have hedge (i : Fin n) :
      ((∏ j : Fin (J + F.ell),
        if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
        else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) =
        (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
          (∏ j ∈ freshTargetSlots Q S i g,
            ((Q.target i g.val j).val * baselinePrime F n
              (Q.target i g.val j).val : ℝ)⁻¹) :=
    edgeFreshMark_factorization A Q S i g hV
  have hedges :
      (∏ i : Fin n,
        (∏ j : Fin (J + F.ell),
          if (A.pattern (Q.pattern i)).shared g.val j ∨
              j ∈ Q.promotionSlots S i g then 1
          else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) =
      (∏ i : Fin n,
        (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) * freshCharge := by
    calc
      _ = ∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
            (∏ j ∈ freshTargetSlots Q S i g,
              ((Q.target i g.val j).val * baselinePrime F n
                (Q.target i g.val j).val : ℝ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hedge i
      _ = _ := by
        rw [Finset.prod_mul_distrib]
  have hcharge := initialFreshCharge_product_eq Q S hQ hS hk g
  have hscalar : initialCharge * freshCharge * ghostFactor =
      ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
    calc
      _ = (∏ p : P.Prime g.val,
          match S g p with
          | none => (1 : ℝ)
          | some (birth, _) => if birth ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
          (∏ i : Fin (n + 1), ∏ p : P.Prime g.val,
            Q.spanGhostFactor S i g p) := by
        unfold initialCharge freshCharge ghostFactor
        rw [hcharge]
      _ = _ := by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        exact spanWeight_scalarFactor Q S g p (hS g p)
  calc
    _ = ((P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) * initialCharge) *
        ((∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) * freshCharge) *
        ghostFactor := by rw [hinitV, hedges]
    _ = (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
        (∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (initialCharge * freshCharge * ghostFactor) := by ring
    _ = _ := by rw [hscalar]
example : Erdos821.S2Core.SpanMarkWeightTask :=
  Erdos821.P3Mark.SpanMarkWeightTask_proof
end Erdos821.P3Mark
end
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.GraphLemmas
theorem fin_tail_filter (n: ℕ) (j: Fin n) :
    (Finset.univ.filter (fun i : Fin (n+1) => j.castSucc < i))
    = insert (Fin.last n) (Finset.image Fin.castSucc
      (Finset.univ.filter (fun i : Fin n => j < i))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hi
    by_cases hlast : i = Fin.last n
    · left; exact hlast
    · right
      have hex : ∃ j0 : Fin n, j0.castSucc = i :=
        Fin.exists_castSucc_eq.mpr hlast
      obtain ⟨i0, hi0⟩ := hex
      refine ⟨i0, ?_, hi0⟩
      have hlt : j.castSucc < i0.castSucc := hi0 ▸ hi
      exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · intro hi
    rcases hi with rfl | ⟨i0, hi0, heq⟩
    · exact Fin.castSucc_lt_last j
    · rw [← heq]
      exact Fin.castSucc_lt_castSucc_iff.mpr hi0
theorem fin_last_tail_empty (n: ℕ) :
    (Finset.univ.filter (fun i : Fin (n+1) => Fin.last n < i)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro i _
  exact not_lt_of_ge (Fin.le_last i)
theorem fin_prefix {R: Type*} [CommRing R] (n: ℕ) (f: Fin n → R) :
    (∏ i, (1 - f i)) =
      1 - ∑ j, f j * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i) := by
  induction n with
  | zero => simp [Finset.univ_eq_empty]
  | succ n ih =>
    have hprod : (∏ i : Fin (n+1), (1 - f i))
        = (∏ i : Fin n, (1 - f i.castSucc)) * (1 - f (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
    have htail : ∀ j : Fin n,
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n+1) => j.castSucc < i), (1 - f i))
        = (∏ i ∈ Finset.univ.filter (fun i : Fin n => j < i), (1 - f i.castSucc))
          * (1 - f (Fin.last n)) := by
      intro j
      rw [fin_tail_filter n j]
      have hlast_not : Fin.last n ∉ Finset.image Fin.castSucc
          (Finset.univ.filter (fun i : Fin n => j < i)) := by
        intro hcon
        obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hcon
        have hne : i0.castSucc ≠ Fin.last n := by
          intro hcontra
          have hex : ∃ k : Fin n, k.castSucc = Fin.last n := ⟨i0, hcontra⟩
          have := (Fin.exists_castSucc_eq.mp hex)
          exact this rfl
        exact hne hi0
      rw [Finset.prod_insert hlast_not,
        Finset.prod_image (Fin.castSucc_injective n).injOn]
      ring
    have hempty : (∏ i ∈ Finset.univ.filter (fun i : Fin (n+1) => Fin.last n < i),
        (1 - f i)) = 1 := by
      rw [fin_last_tail_empty]
      exact Finset.prod_empty
    have hsum : (∑ j : Fin (n+1), f j * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i))
        = (∑ j : Fin n, f j.castSucc * (∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i.castSucc)))
          * (1 - f (Fin.last n)) + f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp only [hempty, mul_one]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [htail j, mul_assoc]
    have ih' := ih (fun i : Fin n => f i.castSucc)
    rw [hprod, hsum, ih']
    ring
theorem fin_interval_stable (n: ℕ) (j i: Fin n) :
    (Finset.univ.filter (fun t : Fin (n+1) => j.castSucc < t ∧ t < i.castSucc))
    = Finset.image Fin.castSucc (Finset.univ.filter (fun t : Fin n => j < t ∧ t < i)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨hlt, htu⟩ := ht
    have hne : t ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le htu (Fin.le_last _))
    have hex : ∃ t0 : Fin n, t0.castSucc = t := Fin.exists_castSucc_eq.mpr hne
    obtain ⟨t0, ht0⟩ := hex
    refine ⟨t0, ⟨?_, ?_⟩, ht0⟩
    · have h : j.castSucc < t0.castSucc := ht0 ▸ hlt
      exact Fin.castSucc_lt_castSucc_iff.mp h
    · have h : t0.castSucc < i.castSucc := ht0 ▸ htu
      exact Fin.castSucc_lt_castSucc_iff.mp h
  · intro ht
    obtain ⟨t0, ⟨hj, hi⟩, ht0⟩ := ht
    rw [← ht0]
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj, Fin.castSucc_lt_castSucc_iff.mpr hi⟩
theorem fin_tail_interval (n: ℕ) (j: Fin n) :
    (Finset.univ.filter (fun t : Fin (n+1) => j.castSucc < t ∧ t < Fin.last n))
    = Finset.image Fin.castSucc (Finset.univ.filter (fun t : Fin n => j < t)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨hlt, htu⟩ := ht
    have hne : t ≠ Fin.last n := ne_of_lt htu
    have hex : ∃ t0 : Fin n, t0.castSucc = t := Fin.exists_castSucc_eq.mpr hne
    obtain ⟨t0, ht0⟩ := hex
    refine ⟨t0, ?_, ht0⟩
    have h : j.castSucc < t0.castSucc := ht0 ▸ hlt
    exact Fin.castSucc_lt_castSucc_iff.mp h
  · intro ht
    obtain ⟨t0, hj, ht0⟩ := ht
    rw [← ht0]
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj, Fin.castSucc_lt_last _⟩
theorem fin_orphan {R: Type*} [CommRing R] (n: ℕ) (f: Fin n → R) :
    (∏ i, (1 - f i)) =
      1 - (∑ i, f i) +
        ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          f j * f i * ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i), (1 - f t) := by
  induction n with
  | zero => simp [Finset.univ_eq_empty]
  | succ n ih =>
    have hprod : (∏ i : Fin (n+1), (1 - f i))
        = (∏ i : Fin n, (1 - f i.castSucc)) * (1 - f (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
    have hS : (∑ i : Fin (n+1), f i)
        = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
    have hinner : ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => j.castSucc < i),
          f j.castSucc * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => j.castSucc < t ∧ t < i), (1 - f t))
        = (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f j.castSucc * f i.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f t.castSucc))
          + f j.castSucc * f (Fin.last n) * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc) := by
      intro j
      rw [fin_tail_filter n j]
      have hlast_not : Fin.last n ∉ Finset.image Fin.castSucc
          (Finset.univ.filter (fun i : Fin n => j < i)) := by
        intro hcon
        obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hcon
        have hne : i0.castSucc ≠ Fin.last n := by
          intro hcontra
          have hex : ∃ k : Fin n, k.castSucc = Fin.last n := ⟨i0, hcontra⟩
          have := (Fin.exists_castSucc_eq.mp hex)
          exact this rfl
        exact hne hi0
      rw [Finset.sum_insert hlast_not, add_comm]
      congr 1
      · rw [Finset.sum_image (Fin.castSucc_injective n).injOn]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [fin_interval_stable n j i,
          Finset.prod_image (Fin.castSucc_injective n).injOn]
      · have hlast_prod : (∏ t ∈ Finset.univ.filter
            (fun t : Fin (n+1) => j.castSucc < t ∧ t < Fin.last n), (1 - f t))
            = ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc) := by
          rw [fin_tail_interval n j,
            Finset.prod_image (Fin.castSucc_injective n).injOn]
        rw [hlast_prod]
    have hempty_inner : (∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => Fin.last n < i),
        f (Fin.last n) * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => Fin.last n < t ∧ t < i), (1 - f t)) = 0 := by
      rw [fin_last_tail_empty]
      exact Finset.sum_empty
    have hD : (∑ j : Fin (n+1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => j < i),
          f j * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => j < t ∧ t < i), (1 - f t))
        = (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f j.castSucc * f i.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f t.castSucc))
          + f (Fin.last n) * (∑ j : Fin n, f j.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc)) := by
      rw [Fin.sum_univ_castSucc, hempty_inner, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hinner j]
      ring
    have hpref := fin_prefix n (fun i : Fin n => f i.castSucc)
    have htailsum : (∑ j : Fin n, f j.castSucc * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i.castSucc))
        = 1 - ∏ i : Fin n, (1 - f i.castSucc) := by
      rw [hpref]
      ring
    have ih' := ih (fun i : Fin n => f i.castSucc)
    rw [hprod, hS, hD, htailsum, ih']
    ring
variable {p n: ℕ} [NeZero p]
theorem single_avg_swap (h: Fin n → ZMod p) (η: Fin n → ℝ) :
    (∑ r : ZMod p, ∑ i : Fin n, η i * (if r + h i = 0 then (1:ℝ) else 0))
    = ∑ i : Fin n, η i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  have h1 : (∑ r : ZMod p, (if r + h i = 0 then (1:ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (-h i)]
    · simp
    · intro r _ hr
      have hne : ¬ (r + h i = 0) := by
        intro hcon
        have : r = -h i := add_eq_zero_iff_eq_neg.mp hcon
        exact hr this
      simp [hne]
    · simp
  rw [h1, mul_one]
theorem avg_one2: ((p: ℝ)⁻¹ * ∑ _r: ZMod p, (1: ℝ)) = 1 := by
  have hcard : (∑ _r : ZMod p, (1 : ℝ)) = (p : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p]
    simp
  rw [hcard]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp
theorem double_residue_sum2 (h: Fin n → ZMod p) (η: Fin n → ℝ)
    (j : Fin n) (i : Fin n) :
    (∑ r : ZMod p,
      ((if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0) *
        ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
          (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))))
    = ((if h j = h i then (1:ℝ) else 0) *
        ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
          (1 - η t * (if h t = h j then (1:ℝ) else 0))) := by
  by_cases heq : h j = h i
  · have hprod : ∀ r : ZMod p,
        (if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0)
        = (if r + h i = 0 then (1:ℝ) else 0) := by
      intro r
      by_cases hr : r + h i = 0
      · have hrj : r + h j = 0 := heq ▸ hr
        simp [hr, hrj]
      · have hrj : ¬ (r + h j = 0) := fun hcon => hr (heq ▸ hcon)
        simp [hr, hrj]
    simp only [hprod]
    rw [ite_eq_left heq, one_mul]
    rw [Finset.sum_eq_single (-h i)]
    · have hr0 : (-h i) + h i = 0 := neg_add_cancel (h i)
      rw [ite_eq_left hr0, one_mul]
      apply Finset.prod_congr rfl
      intro t _
      have hiff : ((-h i + h t = 0) ↔ (h t = h j)) := by
        rw [neg_add_eq_zero, ← heq]
        exact ⟨Eq.symm, Eq.symm⟩
      simp only [hiff]
    · intro r _ hrne
      have hrne' : ¬ (r + h i = 0) := by
        intro hcon
        have : r = -h i := add_eq_zero_iff_eq_neg.mp hcon
        exact hrne this
      simp [hrne']
    · simp
  · rw [ite_eq_right heq, zero_mul]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hrj : r + h j = 0
    · have hri : ¬ (r + h i = 0) := by
        intro hcon
        have ej : r = -h j := add_eq_zero_iff_eq_neg.mp hrj
        have ei : r = -h i := add_eq_zero_iff_eq_neg.mp hcon
        have h1 : -h j = -h i := by rw [← ej, ← ei]
        exact heq (neg_inj.mp h1)
      simp [hrj, hri]
    · simp [hrj]
theorem double_avg_swap2 (h: Fin n → ZMod p) (η: Fin n → ℝ) :
    (∑ r : ZMod p, ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i => j < i),
      η j * η i *
        (((if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0) *
        ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
          (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))))
    = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i => j < i),
      η j * η i *
        (((if h j = h i then (1:ℝ) else 0) *
        ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
          (1 - η t * (if h t = h j then (1:ℝ) else 0)))) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [← Finset.mul_sum]
  congr 1
  exact double_residue_sum2 h η j i
end Erdos821.GraphLemmas
namespace Erdos821.Blueprint.Graph
theorem orphan_expansion (p n: ℕ) [NeZero p] (η: Fin n → ℝ) (h: Fin n → ZMod p) :
    ((p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0)) =
      1 - (p : ℝ)⁻¹ * ∑ i, η i + (p : ℝ)⁻¹ *
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          η j * η i * (if h j = h i then 1 else 0) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
              (1 - η t * if h t = h j then 1 else 0) := by
  have hfin : ∀ r : ZMod p,
      (∏ i, (1 - η i * (if r + h i = 0 then (1:ℝ) else 0)))
      = 1 - (∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
        ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
          (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)) := by
    intro r
    have hh := Erdos821.GraphLemmas.fin_orphan n (fun i => η i * (if r + h i = 0 then (1:ℝ) else 0))
    simpa [mul_assoc] using hh
  have hsum : (∑ r : ZMod p, ∏ i, (1 - η i * (if r + h i = 0 then (1:ℝ) else 0)))
      = (∑ _r : ZMod p, (1:ℝ)) - (∑ r : ZMod p, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
        (∑ r : ZMod p, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
          (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))) := by
    calc (∑ r : ZMod p, ∏ i, (1 - η i * (if r + h i = 0 then (1:ℝ) else 0)))
        = ∑ r : ZMod p, (1 - (∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
          (∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
            (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
            (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
            ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
              (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
          apply Finset.sum_congr rfl
          intro r _
          exact hfin r
      _ = ((∑ _r : ZMod p, (1:ℝ)) - (∑ r : ZMod p, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
          (∑ r : ZMod p, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
            (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
            (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
            ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
              (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hDrew : (∑ r : ZMod p, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
          (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))
      = (∑ r : ZMod p, ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i => j < i),
        η j * η i *
          (((if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))))) := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hS := Erdos821.GraphLemmas.single_avg_swap h η
  have hD := Erdos821.GraphLemmas.double_avg_swap2 h η
  have h1 := Erdos821.GraphLemmas.avg_one2 (p := p)
  calc ((p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0))
      = (p:ℝ)⁻¹ * ((∑ _r : ZMod p, (1:ℝ)) - (∑ r : ZMod p, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
        (∑ r : ZMod p, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
          (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
        rw [hsum]
    _ = ((p:ℝ)⁻¹ * ∑ _r : ZMod p, (1:ℝ)) - (p:ℝ)⁻¹ * (∑ r : ZMod p, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
        (p:ℝ)⁻¹ * (∑ r : ZMod p, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
          (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
          ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
            (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))) := by
        ring
    _ = 1 - (p:ℝ)⁻¹ * ∑ i, η i + (p:ℝ)⁻¹ *
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          η j * η i * (if h j = h i then 1 else 0) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
              (1 - η t * if h t = h j then 1 else 0) := by
        rw [h1, hS, hDrew, hD]
        ring_nf
example : @Erdos821.Blueprint.Graph.orphan_expansion =
    @Erdos821.Blueprint.Graph.orphan_expansion := rfl
end Erdos821.Blueprint.Graph
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Sum
theorem option_sum_recode {α: Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : Option α → ℝ) (hz : f (some a) = 0) :
    (∑ x : Option α, f x) = ∑ x : α, f (if x = a then none else some x) := by
  classical
  have hleft :
      (∑ x ∈ (Finset.univ : Finset α).erase a, f (some x)) + f (some a) =
        ∑ x : α, f (some x) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  have hright :
      (∑ x : α, f (if x = a then none else some x)) =
        (∑ x ∈ (Finset.univ : Finset α).erase a, f (some x)) + f none := by
    calc
      _ = (∑ x ∈ (Finset.univ : Finset α).erase a,
          f (if x = a then none else some x)) + f (if a = a then none else some a) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
      _ = _ := by
        congr 1
        · apply Finset.sum_congr rfl
          intro x hx
          simp [(Finset.mem_erase.mp hx).1]
        · simp
  rw [Fintype.sum_option]
  calc
    f none + (∑ x : α, f (some x)) =
        f none + ((∑ x ∈ (Finset.univ : Finset α).erase a, f (some x)) + f (some a)) := by
      rw [← hleft]
    _ = (∑ x ∈ (Finset.univ : Finset α).erase a, f (some x)) + f none := by
      rw [hz]
      ring
    _ = ∑ x : α, f (if x = a then none else some x) := hright.symm
theorem intCast_sub_eq_zero_iff {p: ℕ} (u v: ℤ) :
    ((u - v : ℤ) : ZMod p) = 0 ↔ (u : ZMod p) = (v : ZMod p) := by
  rw [Int.cast_sub, sub_eq_zero]
theorem span_interval_product_split {n: ℕ} (birth stop a z: Fin n)
    (active : Finset (Fin n)) (f : Fin n → ℝ)
    (hba : birth ≤ a) (haz : a ≤ z) (hze : z ≤ stop)
    (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n => birth < i ∧ i < stop ∧ i ∉ active), f i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => birth < i ∧ i < a), f i) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => a < i ∧ i < z ∧ i ∉ active), f i) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => z < i ∧ i < stop), f i) := by
  classical
  let pre := Finset.univ.filter (fun i : Fin n => birth < i ∧ i < a)
  let mid := Finset.univ.filter (fun i : Fin n => a < i ∧ i < z ∧ i ∉ active)
  let post := Finset.univ.filter (fun i : Fin n => z < i ∧ i < stop)
  let whole := Finset.univ.filter (fun i : Fin n => birth < i ∧ i < stop ∧ i ∉ active)
  have hcover : whole = pre ∪ mid ∪ post := by
    ext i
    simp only [whole, pre, mid, post, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      by_cases hleft : i < a
      · exact Or.inl (Or.inl ⟨hbi, hleft⟩)
      · have hia : a ≤ i := le_of_not_gt hleft
        have hneA : i ≠ a := by
          intro he
          subst i
          exact hnot ha
        have hait : a < i := lt_of_le_of_ne hia (Ne.symm hneA)
        by_cases hright : z < i
        · exact Or.inr ⟨hright, his⟩
        · have hiz : i ≤ z := le_of_not_gt hright
          have hneZ : i ≠ z := by
            intro he
            subst i
            exact hnot hz
          have hitz : i < z := lt_of_le_of_ne hiz hneZ
          exact Or.inl (Or.inr ⟨hait, hitz, hnot⟩)
    · intro hi
      rcases hi with hleft | hright
      · rcases hleft with hpre | hmid
        · obtain ⟨hbi, hia⟩ := hpre
          have his : i < stop := lt_of_lt_of_le hia (le_trans haz hze)
          have hnot : i ∉ active := by
            intro hi
            exact (not_lt_of_ge (hfirst i hi)) hia
          simp [hbi, his, hnot]
        · obtain ⟨hai, hiz, hnot⟩ := hmid
          have hbi : birth < i := lt_of_le_of_lt hba hai
          have his : i < stop := lt_of_lt_of_le hiz hze
          simp [hbi, his, hnot]
      · obtain ⟨hzi, his⟩ := hright
        have hbi : birth < i := lt_of_le_of_lt (le_trans hba haz) hzi
        have hnot : i ∉ active := by
          intro hi
          exact (not_lt_of_ge (hlast i hi)) hzi
        simp [hbi, his, hnot]
  have hpre_mid : Disjoint pre mid := by
    apply Finset.disjoint_left.mpr
    intro i hipre himid
    simp only [pre, mid, Finset.mem_filter, Finset.mem_univ, true_and] at hipre himid
    omega
  have hpre_post : Disjoint pre post := by
    apply Finset.disjoint_left.mpr
    intro i hipre hipost
    simp only [pre, post, Finset.mem_filter, Finset.mem_univ, true_and] at hipre hipost
    omega
  have hmid_post : Disjoint mid post := by
    apply Finset.disjoint_left.mpr
    intro i himid hipost
    simp only [mid, post, Finset.mem_filter, Finset.mem_univ, true_and] at himid hipost
    omega
  have hunion_post : Disjoint (pre ∪ mid) post := by
    apply Finset.disjoint_left.mpr
    intro i hi hipost
    rcases Finset.mem_union.mp hi with hipre | himid
    · exact Finset.disjoint_left.mp hpre_post hipre hipost
    · exact Finset.disjoint_left.mp hmid_post himid hipost
  change (∏ i ∈ whole, f i) = (∏ i ∈ pre, f i) * (∏ i ∈ mid, f i) * (∏ i ∈ post, f i)
  rw [hcover, Finset.prod_union hunion_post, Finset.prod_union hpre_mid]
open Erdos821.Blueprint.Graph Erdos821.S2Core
theorem inactive_span_sum
    (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : Erdos821.S2Core.ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val)
    (hbase : baselinePrime F n p.val ≠ 0)
    (hactive : Q.activeVisits g p = ∅) :
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let η : Fin (n + 1) → ℝ := fun i => eta F n i
  let h : Fin (n + 1) → ZMod p.val := fun i => (Q.offset i : ZMod p.val)
  let B : ℝ := baselinePrime F n p.val
  let C : ℝ := ((p.val : ℝ) * B)⁻¹
  let pairSum : ℝ :=
    ∑ birth : Fin (n + 1), ∑ stop ∈ Finset.univ.filter (fun stop : Fin (n + 1) => birth < stop),
      η birth * η stop * (if h birth = h stop then 1 else 0) *
        ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
          (1 - η t * if h t = h birth then 1 else 0)
  let pairTerm : Fin (n + 1) → Fin (n + 1) → ℝ := fun birth stop =>
    if birth < stop ∧ h birth = h stop then
      C * η birth * η stop *
        ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
          (1 - η t * if h t = h birth then 1 else 0)
    else 0
  have hcast (i j : Fin (n + 1)) :
      ((Q.offset i - Q.offset j : ℤ) : ZMod p.val) = 0 ↔ h i = h j := by
    simpa [h] using intCast_sub_eq_zero_iff (Q.offset i) (Q.offset j)
  have hvalid (birth stop : Fin (n + 1)) :
      Q.spanValid g p (some (birth, stop)) ↔ birth < stop ∧ h birth = h stop := by
    unfold Erdos821.S2Core.ResiduePath.spanValid
    rw [hactive]
    constructor
    · rintro ⟨_, hlt, _, hres, _⟩
      exact ⟨hlt rfl, ((hcast stop birth).mp hres).symm⟩
    · rintro ⟨hlt, hres⟩
      refine ⟨hlt.le, ?_, by simp, (hcast stop birth).mpr hres.symm, by simp⟩
      intro _
      exact hlt
  have hpcast : (p.val : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne p.val)
  have hweight (birth stop : Fin (n + 1)) :
      Q.spanWeight g p (some (birth, stop)) = pairTerm birth stop := by
    by_cases hpairs : birth < stop ∧ h birth = h stop
    · rw [Erdos821.S2Core.ResiduePath.spanWeight, ite_eq_left ((hvalid birth stop).2 hpairs)]
      simp_rw [hcast]
      simp only [pairTerm, ite_eq_left hpairs]
      rw [hactive]
      have hfilter :
          Finset.univ.filter (fun t : Fin (n + 1) =>
            birth < t ∧ t < stop ∧ t ∉ (∅ : Finset (Fin (n + 1)))) =
          Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop) := by
        ext t
        simp
      rw [hfilter]
      rw [show baselinePrime F n p.val = B by rfl]
      change C * (-η birth) * (-η stop) * _ = C * η birth * η stop * _
      ring
    · rw [Erdos821.S2Core.ResiduePath.spanWeight, ite_eq_right (fun hv => hpairs ((hvalid birth stop).1 hv))]
      simp only [pairTerm, ite_eq_right hpairs]
  have hspan :
      (∑ span : PrimeSpan n, Q.spanWeight g p span) =
        1 + C * pairSum := by
    rw [Fintype.sum_option]
    have hnone : Q.spanWeight g p none = 1 := by
      simp [Erdos821.S2Core.ResiduePath.spanWeight, hactive]
    rw [hnone, Fintype.sum_prod_type]
    simp_rw [hweight]
    have hinner (birth : Fin (n + 1)) :
        (∑ stop : Fin (n + 1), pairTerm birth stop) =
          C * ∑ stop ∈ Finset.univ.filter (fun stop : Fin (n + 1) => birth < stop),
            η birth * η stop * (if h birth = h stop then 1 else 0) *
              ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
                (1 - η t * if h t = h birth then 1 else 0) := by
      simp only [pairTerm]
      rw [Finset.sum_filter]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro stop _
      by_cases hlt : birth < stop
      · by_cases heq : h birth = h stop
        · simp [hlt, heq]
          ring
        · simp [hlt, heq]
      · simp [hlt]
    have hdouble :
        (∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1), pairTerm birth stop) =
          ∑ birth : Fin (n + 1), C *
            (∑ stop ∈ Finset.univ.filter (fun stop : Fin (n + 1) => birth < stop),
              η birth * η stop * (if h birth = h stop then 1 else 0) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
                  (1 - η t * if h t = h birth then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro birth _
      exact hinner birth
    rw [hdouble, Finset.mul_sum]
  have hbase_formula : B = 1 - (p.val : ℝ)⁻¹ * ∑ i : Fin (n + 1), η i := by
    rfl
  have hexp := Erdos821.Blueprint.Graph.orphan_expansion p.val (n + 1) η h
  have hexpectation :
      onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) =
        B + (p.val : ℝ)⁻¹ * pairSum := by
    have hraw :
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) =
        (p.val : ℝ)⁻¹ * ∑ r : ZMod p.val, ∏ i : Fin (n + 1),
          (1 - η i * if r + h i = 0 then 1 else 0) := by
      simp [onePrimeExpectation, hactive, η, h]
    rw [hraw, hexp, hbase_formula]
  rw [hspan, hexpectation]
  dsimp [C, B]
  field_simp [hbase, hpcast]
theorem active_span_sum_formula
    (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : Erdos821.S2Core.ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val)
    (hbase : baselinePrime F n p.val ≠ 0)
    (hnonempty : Q.activeVisits g p ≠ ∅) :
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let η : Fin (n + 1) → ℝ := fun i => eta F n i
  let h : Fin (n + 1) → ZMod p.val := fun i => (Q.offset i : ZMod p.val)
  let active : Finset (Fin (n + 1)) := Q.activeVisits g p
  have hne : active.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnonempty
  let a : Fin (n + 1) := active.min' hne
  let z : Fin (n + 1) := active.max' hne
  have ha : a ∈ active := Finset.min'_mem active hne
  have hz : z ∈ active := Finset.max'_mem active hne
  have hfirst : ∀ i ∈ active, a ≤ i := by
    intro i hi
    exact Finset.min'_le active i hi
  have hlast : ∀ i ∈ active, i ≤ z := by
    intro i hi
    exact Finset.le_max' active i hi
  have haz : a ≤ z := Finset.min'_le_max' active hne
  let B : ℝ := baselinePrime F n p.val
  let f : Fin (n + 1) → ℝ := fun i => η i * if h i = h a then 1 else 0
  let birthCode : Fin (n + 1) → Option (Fin (n + 1)) :=
    fun birth => if birth = a then none else some birth
  let stopCode : Fin (n + 1) → Option (Fin (n + 1)) :=
    fun stop => if stop = z then none else some stop
  let T : Option (Fin (n + 1)) → Option (Fin (n + 1)) → ℝ :=
    activeSpanTerm p.val (n + 1) η h active a z
  have hcast (i j : Fin (n + 1)) :
      ((Q.offset i - Q.offset j : ℤ) : ZMod p.val) = 0 ↔ h i = h j := by
    simpa [h] using intCast_sub_eq_zero_iff (Q.offset i) (Q.offset j)
  have hcastZ (i j : Fin (n + 1)) :
      (Q.offset i : ZMod p.val) - (Q.offset j : ZMod p.val) = 0 ↔ h i = h j := by
    change h i - h j = 0 ↔ h i = h j
    exact sub_eq_zero
  have hfilterEmpty (x : Fin (n + 1)) :
      Finset.univ.filter (fun i : Fin (n + 1) => x < i ∧ i < x) = ∅ := by
    ext i
    constructor
    · intro hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact False.elim ((lt_irrefl x) (lt_trans hi.1 hi.2))
    · intro hi
      simp at hi
  have hprefixSome (birth : Fin (n + 1)) (hlt : birth < a) :
      prefixChoice a f (some birth) =
        -f birth * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a),
          (1 - f i) := by
    simp [prefixChoice, hlt]
  have hsuffixSome (stop : Fin (n + 1)) (hlt : z < stop) :
      suffixChoice z f (some stop) =
        -f stop * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop),
          (1 - f i) := by
    simp [suffixChoice, hlt]
  have hcompat_of_valid (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      (∀ i ∈ active, h i = h a) ∧ h birth = h a ∧ h stop = h a ∧
        birth ≤ a ∧ z ≤ stop := by
    rcases hv with ⟨_, _, hinside, hstop, hhit⟩
    have hbirthA : h birth = h a := by
      exact ((hcast a birth).mp (hhit a ha)).symm
    have hstopA : h stop = h a := by
      have hstopB := (hcast stop birth).mp hstop
      have hAB := (hcast a birth).mp (hhit a ha)
      exact hstopB.trans hAB.symm
    refine ⟨?_, hbirthA, hstopA, (hinside a ha).1, (hinside z hz).2⟩
    intro i hi
    have hiB := (hcast i birth).mp (hhit i hi)
    have hAB := (hcast a birth).mp (hhit a ha)
    exact hiB.trans hAB.symm
  have hprod (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        birth < i ∧ i < stop ∧ i ∉ active),
          (1 - η i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a), (1 - f i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop), (1 - f i)) := by
    obtain ⟨_, hbirthA, _, hba, hze⟩ := hcompat_of_valid birth stop hv
    have hfactor (i : Fin (n + 1)) :
        (1 - η i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) =
          1 - f i := by
      rw [Int.cast_sub]
      simp [hcastZ i birth, hbirthA, f]
    calc
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          birth < i ∧ i < stop ∧ i ∉ active), (1 - f i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfactor i
      _ = _ := span_interval_product_split birth stop a z active (fun i => 1 - f i)
        hba haz hze ha hz hfirst hlast
  have hprefix (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      prefixChoice a f (birthCode birth) =
        (if birth ∈ active then 1 else -η birth) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a), (1 - f i) := by
    obtain ⟨_, hbirthA, _, hba, _⟩ := hcompat_of_valid birth stop hv
    by_cases heq : birth = a
    · subst birth
      rw [hfilterEmpty a]
      simp [birthCode, prefixChoice, ha]
    · have hlt : birth < a := lt_of_le_of_ne hba heq
      have hnot : birth ∉ active := by
        intro hi
        exact (not_lt_of_ge (hfirst birth hi)) hlt
      have hf : f birth = η birth := by simp [f, hbirthA]
      simp [birthCode, prefixChoice, heq, hlt, hnot, hf]
  have hsuffix (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      suffixChoice z f (stopCode stop) =
        (if stop ∈ active then 1 else -η stop) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop), (1 - f i) := by
    obtain ⟨_, _, hstopA, _, hze⟩ := hcompat_of_valid birth stop hv
    by_cases heq : stop = z
    · subst stop
      rw [hfilterEmpty z]
      simp [stopCode, suffixChoice, hz]
    · have hlt : z < stop := lt_of_le_of_ne hze (Ne.symm heq)
      have hnot : stop ∉ active := by
        intro hi
        exact (not_lt_of_ge (hlast stop hi)) hlt
      have hf : f stop = η stop := by simp [f, hstopA]
      simp [stopCode, suffixChoice, heq, hlt, hnot, hf]
  have hTformula (birth stop : Fin (n + 1))
      (hall : ∀ i ∈ active, h i = h a) :
      T (birthCode birth) (stopCode stop) =
        (p.val : ℝ)⁻¹ * prefixChoice a f (birthCode birth) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
            a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
          suffixChoice z f (stopCode stop) := by
    dsimp [T, activeSpanTerm, f]
    rw [ite_eq_left hall]
  have hpcast : (p.val : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne p.val)
  have hweight (birth stop : Fin (n + 1)) :
      Q.spanWeight g p (some (birth, stop)) = B⁻¹ * T (birthCode birth) (stopCode stop) := by
    by_cases hv : Q.spanValid g p (some (birth, stop))
    · obtain ⟨hall, hbirthA, hstopA, hba, hze⟩ := hcompat_of_valid birth stop hv
      rw [Erdos821.S2Core.ResiduePath.spanWeight, ite_eq_left hv, hprod birth stop hv]
      rw [hTformula birth stop hall, hprefix birth stop hv, hsuffix birth stop hv]
      rw [show baselinePrime F n p.val = B by rfl]
      dsimp [B]
      field_simp [hbase, hpcast]
      ring
    · rw [Erdos821.S2Core.ResiduePath.spanWeight, ite_eq_right hv]
      have hTzero : T (birthCode birth) (stopCode stop) = 0 := by
        by_cases hall : ∀ i ∈ active, h i = h a
        · by_contra hT
          have hprefixNe : prefixChoice a f (birthCode birth) ≠ 0 := by
            intro hzero
            apply hT
            rw [hTformula birth stop hall, hzero]
            simp
          have hsuffixNe : suffixChoice z f (stopCode stop) ≠ 0 := by
            intro hzero
            apply hT
            rw [hTformula birth stop hall, hzero]
            simp
          have hba : birth ≤ a := by
            by_cases heq : birth = a
            · simp [heq]
            · by_contra hnot
              have hlt : a < birth := lt_of_not_ge hnot
              have hcode : birthCode birth = some birth := by simp [birthCode, heq]
              apply hprefixNe
              rw [hcode]
              simp only [prefixChoice, ite_eq_right (not_lt_of_ge hlt.le)]
          have hze : z ≤ stop := by
            by_cases heq : stop = z
            · rw [heq]
            · by_contra hnot
              have hlt : stop < z := lt_of_not_ge hnot
              have hcode : stopCode stop = some stop := by simp [stopCode, heq]
              apply hsuffixNe
              rw [hcode]
              simp only [suffixChoice, ite_eq_right (not_lt_of_ge hlt.le)]
          have hbirthA : h birth = h a := by
            by_cases heq : birth = a
            · simp [heq]
            · have hlt : birth < a := lt_of_le_of_ne hba heq
              have hcode : birthCode birth = some birth := by simp [birthCode, heq]
              have hf : f birth ≠ 0 := by
                intro hf
                apply hprefixNe
                rw [hcode]
                rw [hprefixSome birth hlt, hf]
                simp
              by_contra hneq
              apply hf
              simp [f, hneq]
          have hstopA : h stop = h a := by
            by_cases heq : stop = z
            · subst stop
              exact hall z hz
            · have hlt : z < stop := lt_of_le_of_ne hze (Ne.symm heq)
              have hcode : stopCode stop = some stop := by simp [stopCode, heq]
              have hf : f stop ≠ 0 := by
                intro hf
                apply hsuffixNe
                rw [hcode]
                rw [hsuffixSome stop hlt, hf]
                simp
              by_contra hneq
              apply hf
              simp [f, hneq]
          have hvalid_from_T : Q.spanValid g p (some (birth, stop)) := by
            unfold Erdos821.S2Core.ResiduePath.spanValid
            refine ⟨le_trans hba (le_trans haz hze), ?_, ?_, ?_, ?_⟩
            · intro hempty
              exact (hnonempty hempty).elim
            · intro i hi
              exact ⟨le_trans hba (hfirst i hi), le_trans (hlast i hi) hze⟩
            · exact (hcast stop birth).mpr (hstopA.trans hbirthA.symm)
            · intro i hi
              exact (hcast i birth).mpr ((hall i hi).trans hbirthA.symm)
          exact hv hvalid_from_T
        · simp [T, activeSpanTerm, hall]
      simp [hTzero]
  have hnone : Q.spanWeight g p none = 0 := by
    simp [Erdos821.S2Core.ResiduePath.spanWeight, hnonempty]
  have hzero_birth (stop : Option (Fin (n + 1))) : T (some a) stop = 0 := by
    simp [T, activeSpanTerm, prefixChoice]
  have hzero_stop (birth : Option (Fin (n + 1))) : T birth (some z) = 0 := by
    simp [T, activeSpanTerm, suffixChoice]
  have hrecode :
      (∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop) =
        ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1),
          T (birthCode birth) (stopCode stop) := by
    calc
      _ = ∑ birth : Option (Fin (n + 1)), ∑ stop : Fin (n + 1),
          T birth (stopCode stop) := by
        apply Finset.sum_congr rfl
        intro birth _
        exact option_sum_recode z (T birth) (hzero_stop birth)
      _ = _ := by
        exact option_sum_recode a
          (fun birth : Option (Fin (n + 1)) =>
            ∑ stop : Fin (n + 1), T birth (stopCode stop))
          (by simp [hzero_birth])
  have hactiveSum :
      (∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop) =
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
    simpa [T, η, h, active] using
      Erdos821.S2Core.active_span_sum p.val (n + 1) η h active a z ha hz hfirst hlast
  have hscale :
      (∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1),
        B⁻¹ * T (birthCode birth) (stopCode stop)) =
        B⁻¹ * ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1),
          T (birthCode birth) (stopCode stop) := by
    calc
      _ = ∑ birth : Fin (n + 1), B⁻¹ * ∑ stop : Fin (n + 1),
          T (birthCode birth) (stopCode stop) := by
        apply Finset.sum_congr rfl
        intro birth _
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.mul_sum]
  calc
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
        B⁻¹ * ∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop := by
      rw [Fintype.sum_option, hnone]
      simp only [zero_add]
      rw [Fintype.sum_prod_type]
      simp_rw [hweight]
      calc
        _ = ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1),
            B⁻¹ * T (birthCode birth) (stopCode stop) := rfl
        _ = B⁻¹ * ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1),
            T (birthCode birth) (stopCode stop) := hscale
        _ = B⁻¹ * ∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)),
            T birth stop := congrArg (fun x : ℝ => B⁻¹ * x) hrecode.symm
    _ = _ := by
      rw [hactiveSum]
end Erdos821.P3Sum
namespace Erdos821.S2Core
theorem SpanSumTask_proof: SpanSumTask := by
  intro F P J m n A Q g p hbase
  by_cases hactive : Q.activeVisits g p = ∅
  · exact Erdos821.P3Sum.inactive_span_sum F P J m n A Q g p hbase hactive
  · exact Erdos821.P3Sum.active_span_sum_formula F P J m n A Q g p hbase hactive
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem historyStructure_of_reconstruction (hRec: HistoryReconstructionTask): HistoryStructureProofs :=
  ⟨SpanEdgeMemoryTask_proof, SpanBirthTask_proof, LifespanClassificationTask_proof,
    HistoryAnchorTask_proof, hRec⟩
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def initialMemoryBoundaryMass {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (_A : Model F P J m) (n : ℕ) : ℝ :=
  ∑ y : P.SmallResidues, ∑ a : P.Labels (J + F.ell),
    |P.memoryMass F J n (y, a, fun _ => 0)|
def MemoryTailTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (rho v theta CG CE : ℝ),
    1 ≤ v → 0 ≤ CG → 0 ≤ CE →
    (∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ≤ CG * P.memoryWeight v s) →
    (∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s) →
    ∀ B : ℕ,
      (∑' H : MemoryHistory A n,
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0) ≤
        (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def lowRankHistoryExpression {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))))) : ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      H.Weight rho theta else 0
def LowRankMemoryTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n B : ℕ) (A : Model F P J m)
    (rho theta CG CE CA : ℝ), 0 ≤ CG → 0 < CE → CE ≤ CA →
    (∀ s : P.MemoryState (J + F.ell), 0 ≤ P.memoryMass F J n s) →
    (∀ (i : Fin (n + 1))
      (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ),
      (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          (memoryGhostKernel F J n rho i phi)) CG) →
    (∀ (i : Fin n)
      (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ),
      (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          (memoryEdgeKernel A n rho theta i .all phi)) CA) →
    (∀ i : Fin n,
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          (memoryEdgeKernel A n rho theta i .all (fun _ _ _ => 1))) CE) →
    ∀ pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B)))),
      BirthCollection pi →
      ‖lowRankHistoryExpression A n B rho theta pi‖ ≤
        initialMemoryBoundaryMass A n * CG ^ (n + 1) * CE ^ n *
          (CA / CE) ^ (2 * birthRank pi)
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def MemoryEdgeAbsoluteTask (F: FixedData) (r: MemoryParameters F): Prop :=
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
    ∀ (theta : ℝ) (i : Fin (N x)),
      WeightedBounds (P.memoryMass F J (N x)) (P.memoryWeight r.v)
        (fun s t => (absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℂ))
        ((L x) ^ Ca)
def MemoryRareTask (F: FixedData) (r: MemoryParameters F): Prop :=
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ca : ℝ, ∀ J : ℕ, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
    0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
    ∀ (theta : ℝ) (i : Fin (N x)),
    ∀ phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ,
    (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J (N x))
        (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
          (memoryEdgeKernel A (N x) r.rho theta i .dirty phi))
        (2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J))
def MemoryCleanTask (F: FixedData) (r: MemoryParameters F): Prop :=
  ∃ Cs : ℝ, ∀ (m : ℕ) (C₁ : ℝ) (J : ℕ) (C₂ Eid : ℝ), 0 < Eid → ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
    0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
    (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
    ∀ (theta : ℝ) (i : Fin (N x)),
      NormBound (P.memoryMass F J (N x))
        (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
          (memoryEdgeKernel A (N x) r.rho theta i .clean (fun _ _ _ => 1)))
        (2 * (L x) ^ (-Eid + Cs))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def GhostAdjointTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F),
    (∀ g, 0 < P.V g) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    ∀ (d : ℝ), (d = 1 ∨ d = 2) → ∀ i : Fin (n + 1),
    ∀ s t : P.MemoryState (J + F.ell),
      P.memoryMass F J n s * absoluteScaledMemoryGhostKernel F J n r.rho d i s t =
        P.memoryMass F J n t * ghostReversalFactor d t s *
          absoluteScaledMemoryGhostKernel F J n r.rho d i t s
def GhostRowsTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F),
    (∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    (∀ g : P.BigGroup, (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) →
    ∀ (d : ℝ), (d = 1 ∨ d = 2) → ∀ i : Fin (n + 1),
    ∀ s : P.MemoryState (J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ≤
        (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card * P.memoryWeight r.v s ∧
      Summable (fun t => ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ∧
      (∑' t, ghostReversalFactor d s t * absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
        P.memoryWeight r.v t) ≤
        (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card * P.memoryWeight r.v s
def PairingFromMomentTask: Prop :=
  AbsolutePhysicalBounds → TransferenceEstimate → TransferencePairing
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def highRankHistoryExpression {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))))) : ℝ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      ‖H.Weight rho theta‖ else 0
def HighRankMemoryTask (F: FixedData) (r: MemoryParameters F): Prop :=
  GhostRowsTask → MemoryEdgeAbsoluteTask F r →
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ J : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
    ∀ theta : ℝ,
    ∀ pi : Finset (Finset
      (Fin (Fintype.card (BirthAddress P (J + F.ell) (N x) (memoryCutoff x))))),
      BirthCollection pi →
      highRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta pi ≤
        (L x) ^ (Ch * (N x + 1 : ℕ)) *
          (C / Real.exp ((L x) ^ F.c)) ^ birthRank pi
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem rankHistory_hasFiniteSupport {β: Type*} [Zero β]
    (A : Model F P J m) (n B : ℕ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B)))))
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        f H else 0) := by
  have hf : Set.Finite {H : MemoryHistory A n | H.Truncated B} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Truncated B}
      (truncated_history_finite A n B)
  apply hf.subset
  intro H hH
  change (if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
    f H else 0) ≠ 0 at hH
  by_contra hn
  exact hH (ite_eq_right (fun hp => hn hp.2.1))
theorem highRankHistoryExpression_summable (A: Model F P J m) (n B: ℕ)
    (rho theta : ℝ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))))) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        ‖H.Weight rho theta‖ else 0) :=
  summable_of_hasFiniteSupport (rankHistory_hasFiniteSupport A n B pi (fun H => ‖H.Weight rho theta‖))
theorem lowRankHistoryExpression_norm_le (A: Model F P J m) (n B: ℕ)
    (rho theta : ℝ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))))) :
    ‖lowRankHistoryExpression A n B rho theta pi‖ ≤
      highRankHistoryExpression A n B rho theta pi := by
  let f (H : MemoryHistory A n) : ℂ :=
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      H.Weight rho theta else 0
  have he (H : MemoryHistory A n) : ‖f H‖ =
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        ‖H.Weight rho theta‖ else 0 := by
    simp only [f, apply_ite norm, norm_zero]
  have hs : Summable (fun H => ‖f H‖) := by
    simp_rw [he]
    exact highRankHistoryExpression_summable A n B rho theta pi
  simpa only [lowRankHistoryExpression, highRankHistoryExpression, he] using
    norm_tsum_le_tsum_norm hs
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def truncatedHistories (A: Model F P J m) (n B: ℕ): Finset (MemoryHistory A n) :=
  (@Set.toFinite (MemoryHistory A n) {H | H.Truncated B}
    (truncated_history_finite A n B)).toFinset
theorem mem_truncatedHistories (A: Model F P J m) (n B: ℕ) (H: MemoryHistory A n) :
    H ∈ truncatedHistories A n B ↔ H.Truncated B := by
  simp only [truncatedHistories, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
def truncatedDistinctMemoryExpression (A: Model F P J m) (n B: ℕ) (rho theta: ℝ): ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0
theorem truncatedDistinctMemoryExpression_eq_sum (A: Model F P J m) (n B: ℕ)
    (rho theta : ℝ) :
    truncatedDistinctMemoryExpression A n B rho theta =
      ∑ H ∈ truncatedHistories A n B,
        if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0 := by
  unfold truncatedDistinctMemoryExpression
  rw [tsum_eq_sum (s := truncatedHistories A n B) (fun H hH =>
    ite_eq_right (fun hp => hH ((mem_truncatedHistories A n B H).mpr hp.2.1)))]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [(mem_truncatedHistories A n B H).mp hH, true_and]
theorem lowRankHistoryExpression_eq_sum (A: Model F P J m) (n B: ℕ) (rho theta: ℝ)
    (pi : Finset (Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))))) :
    lowRankHistoryExpression A n B rho theta pi =
      ∑ H ∈ truncatedHistories A n B,
        if H.Valid ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
          H.Weight rho theta else 0 := by
  unfold lowRankHistoryExpression
  rw [tsum_eq_sum (s := truncatedHistories A n B) (fun H hH =>
    ite_eq_right (fun hp => hH ((mem_truncatedHistories A n B H).mpr hp.2.1)))]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [(mem_truncatedHistories A n B H).mp hH, true_and]
theorem weighted_distinct_expansion {A: Model F P J m} {n: ℕ}
    (H : MemoryHistory A n) (B : ℕ) (hH : H.Truncated B) (w : ℂ) :
    (if H.DistinctBirths then w else 0) =
      ∑ pi ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius pi : ℂ) *
          if birthEvent (H.performedFin B) (H.valueFin B) pi then w else 0 := by
  have he := congrArg (fun z : ℤ => (z : ℂ) * w) (H.distinct_birth_expansion_history B hH)
  simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_mul,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero] using he
theorem truncatedDistinctMemoryExpression_rank_expansion (A: Model F P J m) (n B: ℕ)
    (rho theta : ℝ) :
    truncatedDistinctMemoryExpression A n B rho theta =
      ∑ pi ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius pi : ℂ) * lowRankHistoryExpression A n B rho theta pi := by
  rw [truncatedDistinctMemoryExpression_eq_sum]
  simp_rw [lowRankHistoryExpression_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H hH
  by_cases hv : H.Valid
  · simp only [hv, true_and]
    exact weighted_distinct_expansion H B ((mem_truncatedHistories A n B H).mp hH)
      (H.Weight rho theta)
  · simp only [hv, false_and, ite_false, mul_zero, Finset.sum_const_zero]
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem finite_support_schur {α: Type*} (mass w: α → ℝ) (K: α → α → ℂ) (R C: ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a (t : Finset α), ∑ b ∈ t, ‖K a b‖ * w b ≤ R * w a)
    (hcol : ∀ b (s : Finset α), ∑ a ∈ s, mass a * ‖K a b‖ * w a ≤ C * mass b * w b) :
    NormBound mass K (Real.sqrt (R * C)) := by
  classical
  have hK (a b : α) : 0 ≤ ‖K a b‖ := norm_nonneg _
  intro s t f g
  let U : ℝ := ∑ a ∈ s, mass a * ‖f a‖ ^ 2
  let V : ℝ := ∑ b ∈ t, mass b * ‖g b‖ ^ 2
  let S : Finset (α × α) := s.product t
  let rho (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * ‖f u.1‖ * ‖g u.2‖
  let F (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * w u.2 / w u.1 * ‖f u.1‖ ^ 2
  let G (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * w u.1 / w u.2 * ‖g u.2‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hV : 0 ≤ V := Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  have hF (u : α × α) : 0 ≤ F u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.2).le) (hw u.1).le) (sq_nonneg _)
  have hG (u : α × α) : 0 ≤ G u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.1).le) (hw u.2).le) (sq_nonneg _)
  have hsq (u : α × α) : rho u ^ 2 = F u * G u := by
    dsimp only [rho, F, G]
    field_simp [ne_of_gt (hw u.1), ne_of_gt (hw u.2)]
  have hrowT (a : α) : (∑ b ∈ t, ‖K a b‖ * w b) ≤ R * w a := hrow a t
  have hcolS (b : α) : (∑ a ∈ s, mass a * ‖K a b‖ * w a) ≤ C * mass b * w b := hcol b s
  have hFs : (∑ u ∈ S, F u) ≤ R * U := by
    calc
      (∑ u ∈ S, F u) = ∑ a ∈ s, ∑ b ∈ t, F (a, b) := Finset.sum_product s t F
      _ ≤ ∑ a ∈ s, R * (mass a * ‖f a‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        have ha : 0 ≤ mass a * ‖f a‖ ^ 2 / w a :=
          div_nonneg (mul_nonneg (hm a) (sq_nonneg _)) (hw a).le
        calc
          _ = (mass a * ‖f a‖ ^ 2 / w a) * (∑ b ∈ t, ‖K a b‖ * w b) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            dsimp only [F]
            simp only [div_eq_mul_inv]
            ring
          _ ≤ (mass a * ‖f a‖ ^ 2 / w a) * (R * w a) :=
            mul_le_mul_of_nonneg_left (hrowT a) ha
          _ = R * (mass a * ‖f a‖ ^ 2) := by
            field_simp [ne_of_gt (hw a)]
      _ = R * U := (Finset.mul_sum s (fun a => mass a * ‖f a‖ ^ 2) R).symm
  have hGs : (∑ u ∈ S, G u) ≤ C * V := by
    calc
      (∑ u ∈ S, G u) = ∑ a ∈ s, ∑ b ∈ t, G (a, b) := Finset.sum_product s t G
      _ = ∑ b ∈ t, ∑ a ∈ s, G (a, b) := Finset.sum_comm
      _ ≤ ∑ b ∈ t, C * (mass b * ‖g b‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro b _
        have hb : 0 ≤ ‖g b‖ ^ 2 / w b := div_nonneg (sq_nonneg _) (hw b).le
        calc
          _ = (‖g b‖ ^ 2 / w b) * (∑ a ∈ s, mass a * ‖K a b‖ * w a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            dsimp only [G]
            simp only [div_eq_mul_inv]
            ring
          _ ≤ (‖g b‖ ^ 2 / w b) * (C * mass b * w b) :=
            mul_le_mul_of_nonneg_left (hcolS b) hb
          _ = C * (mass b * ‖g b‖ ^ 2) := by
            field_simp [ne_of_gt (hw b)]
      _ = C * V := (Finset.mul_sum t (fun b => mass b * ‖g b‖ ^ 2) C).symm
  have hcs : (∑ u ∈ S, rho u) ^ 2 ≤ (∑ u ∈ S, F u) * (∑ u ∈ S, G u) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun u _ => hF u) (fun u _ => hG u) (fun u _ => (hsq u).le)
  have hnormEntry (a b : α) :
      ‖(mass a : ℂ) * star (f a) * K a b * g b‖ = rho (a, b) := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hm a)]
    dsimp only [rho]
    ring
  have hnorm :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        ∑ u ∈ S, rho u := by
    calc
      _ ≤ ∑ a ∈ s, ‖∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑ b ∈ t, ‖(mass a : ℂ) * star (f a) * K a b * g b‖ :=
        Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
      _ = ∑ a ∈ s, ∑ b ∈ t, rho (a, b) := by simp only [hnormEntry]
      _ = ∑ u ∈ S, rho u := (Finset.sum_product s t rho).symm
  have hpos : 0 ≤ ∑ u ∈ S, rho u := Finset.sum_nonneg (fun u _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (norm_nonneg _)) (norm_nonneg _))
  let B : ℝ := Real.sqrt (R * C) * Real.sqrt U * Real.sqrt V
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hBsq : B ^ 2 = (R * U) * (C * V) := by
    dsimp only [B]
    simp only [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), Real.sq_sqrt hU, Real.sq_sqrt hV]
    ring
  have hfinal :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ (∑ u ∈ S, rho u) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hpos).mpr hnorm
      _ ≤ (∑ u ∈ S, F u) * (∑ u ∈ S, G u) := hcs
      _ ≤ (R * U) * (C * V) := mul_le_mul hFs hGs
        (Finset.sum_nonneg (fun u _ => hG u)) (mul_nonneg hR hU)
      _ = B ^ 2 := hBsq.symm
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp hfinal
theorem weightedBounds_domination {α: Type*} (mass w: α → ℝ)
    (K H : α → α → ℂ) (C : ℝ) (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hC : 0 ≤ C) (hH : WeightedBounds mass w H C)
    (hKH : ∀ a b, ‖K a b‖ ≤ ‖H a b‖) : NormBound mass K C := by
  have hb := finite_support_schur mass w K C C hm hw hC hC
  have hrow (a : α) (t : Finset α) : ∑ b ∈ t, ‖K a b‖ * w b ≤ C * w a := by
    calc
      _ ≤ ∑ b ∈ t, ‖H a b‖ * w b := Finset.sum_le_sum
        (fun b _ => mul_le_mul_of_nonneg_right (hKH a b) (hw b).le)
      _ ≤ ∑' b, ‖H a b‖ * w b := (hH.1 a).1.sum_le_tsum t
        (fun b _ => mul_nonneg (norm_nonneg _) (hw b).le)
      _ ≤ _ := (hH.1 a).2
  have hcol (b : α) (s : Finset α) : ∑ a ∈ s, mass a * ‖K a b‖ * w a ≤ C * mass b * w b := by
    calc
      _ ≤ ∑ a ∈ s, mass a * ‖H a b‖ * w a := Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hKH a b) (hm a)) (hw a).le)
      _ ≤ ∑' a, mass a * ‖H a b‖ * w a := (hH.2 b).1.sum_le_tsum s
        (fun a _ => mul_nonneg (mul_nonneg (hm a) (norm_nonneg _)) (hw a).le)
      _ ≤ _ := (hH.2 b).2
  simpa only [Real.sqrt_mul_self hC] using hb hrow hcol
theorem normBound_add {α: Type*} (mass: α → ℝ) (K H: α → α → ℂ) (C D: ℝ)
    (hK : NormBound mass K C) (hH : NormBound mass H D) :
    NormBound mass (fun a b => K a b + H a b) (C + D) := by
  intro s t f g
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (hK s t f g) (hH s t f g)
    _ = _ := by ring
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def WholeEdgeContractionTask (F: FixedData) (r: MemoryParameters F): Prop :=
  MemoryRareTask F r → MemoryCleanTask F r →
  ∀ G : ℝ, 0 < G → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
      ∀ (theta : ℝ) (i : Fin (N x)),
        NormBound (P.memoryMass F J (N x))
          (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
            (memoryEdgeKernel A (N x) r.rho theta i .all (fun _ _ _ => 1)))
          ((L x) ^ (-G))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def GhostAnalyticParametersTask (F: FixedData) (r: MemoryParameters F): Prop :=
  ∃ Cv : ℝ, 0 ≤ Cv ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x →
    (∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax) ∧
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F (N x) p.val) ∧
    (∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2) ∧
    (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card ≤ (L x) ^ Cv
def EmptyBoundaryMassTask: Prop :=
  ∀ (F : FixedData) (J : ℕ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ m : ℕ, ∀ A : Model F P J m,
      initialMemoryBoundaryMass A (N x) ≤ 2
def BigPrimeNondivTask: Prop :=
  ∀ (F : FixedData) (C₂ : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ k : ℤ, 0 < |k| → (|k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ k
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def RestoredMemoryNormTask (F: FixedData) (r: MemoryParameters F): Prop :=
  GhostAnalyticParametersTask F r → EmptyBoundaryMassTask →
  MemoryEdgeAbsoluteTask F r → MemoryRareTask F r → MemoryCleanTask F r →
  WholeEdgeContractionTask F r → LowRankMemoryTask → HighRankMemoryTask F r →
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
      ∀ theta : ℝ,
        ‖truncatedDistinctMemoryExpression A (N x) (memoryCutoff x) r.rho theta‖ ≤
          (L x) ^ (-E * (N x : ℝ))
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def TailAbsorptionTask: Prop :=
  ∀ Ccap Cpath E : ℝ, 0 < Ccap → 0 ≤ Cpath → 0 < E →
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ cap : ℕ,
      (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x →
      (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) *
          (L x) ^ (Cpath * (N x + 1 : ℕ)) ≤
        (L x) ^ (-E * (N x : ℝ))
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def UniformTruncatedMemoryEstimate (F: FixedData) (r: MemoryParameters F): Prop :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
      ∀ theta : ℝ,
        ‖truncatedDistinctMemoryExpression A (N x) (memoryCutoff x) r.rho theta‖ ≤
          (L x) ^ (-E * (N x : ℝ))
def UniformFullMemoryEstimate (F: FixedData) (r: MemoryParameters F): Prop :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
      ∀ theta : ℝ,
        ‖distinctMemoryExpression A (N x) r.rho theta‖ ≤ (L x) ^ (-E * (N x : ℝ))
def FullMemoryNormTask (F: FixedData) (r: MemoryParameters F): Prop :=
  GhostAnalyticParametersTask F r → EmptyBoundaryMassTask → MemoryEdgeAbsoluteTask F r →
    UniformTruncatedMemoryEstimate F r → TailAbsorptionTask → UniformFullMemoryEstimate F r
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
theorem tiltedMu_big_pos (F: FixedData) (n: ℕ) (hV: ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (g : P.BigGroup) (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (P.prime g.val p.val p.property).pos
  exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) hp) (hb g p))
theorem groupMemoryMass_nonneg (F: FixedData) (n: ℕ) (g: P.BigGroup)
    (hmu : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) (z : P.Memory g.val) :
    0 ≤ P.groupMemoryMass F n g.val z := by
  unfold PrimeGroups.groupMemoryMass
  apply div_nonneg
  · apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hmu u.1
  · apply Finset.prod_nonneg
    intro u _
    positivity
theorem memoryMass_nonneg (F: FixedData) (J n: ℕ) (hV: ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryMass F J n s := by
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg (fun g _ => (zpow_pos (hV g.val) _).le)
      · apply Finset.prod_nonneg
        intro g _
        exact Finset.prod_nonneg (fun i _ => (tiltedMu_big_pos F n hV hb g _).le)
    · apply Finset.prod_nonneg
      intro g _
      exact groupMemoryMass_nonneg F n g (fun p => (tiltedMu_big_pos F n hV hb g p).le) _
  · exact le_refl 0
theorem scaled_ghost_domination_of_tasks (hAdj: GhostAdjointTask) (hRows: GhostRowsTask)
    (F : FixedData) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i : Fin (n + 1))
    (d : ℝ) (hd : d = 1 ∨ d = 2)
    (K : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ)
    (hbound : ∀ s t, ‖K s t‖ ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t) :
    NormBound (P.memoryMass F J n) K
      ((Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card) := by
  let C : ℝ := (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card
  have hC : 0 ≤ C := (pow_pos (Real.exp_pos _) _).le
  have hm := memoryMass_nonneg F J n (fun g => (hV g).1) hb
  have hw (s : P.MemoryState (J + F.ell)) : 0 < P.memoryWeight r.v s :=
    pow_pos (lt_trans zero_lt_one r.v_gt) _
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hr (s : P.MemoryState (J + F.ell)) := hRows F P J n r hV hb hmu d hd i s
  have hc (s t : P.MemoryState (J + F.ell)) :=
    hAdj F P J n r (fun g => (hV g).1) hb d hd i s t
  have hrow (s : P.MemoryState (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell))) :
      ∑ t ∈ S, ‖K s t‖ * P.memoryWeight r.v t ≤ C * P.memoryWeight r.v s := by
    calc
      _ ≤ ∑ t ∈ S, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hbound s t) (hw t).le)
      _ ≤ ∑' t, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t :=
        (hr s).1.sum_le_tsum S (fun t _ => mul_nonneg ((norm_nonneg _).trans (hbound s t)) (hw t).le)
      _ ≤ _ := (hr s).2.1
  have hcol (t : P.MemoryState (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell))) :
      ∑ s ∈ S, P.memoryMass F J n s * ‖K s t‖ * P.memoryWeight r.v s ≤
        C * P.memoryMass F J n t * P.memoryWeight r.v t := by
    calc
      _ ≤ ∑ s ∈ S, P.memoryMass F J n s *
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v s :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound s t) (hm s)) (hw s).le)
      _ = P.memoryMass F J n t * ∑ s ∈ S,
          ghostReversalFactor d t s * absoluteScaledMemoryGhostKernel F J n r.rho d i t s * P.memoryWeight r.v s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [hc s t]
        ring
      _ ≤ P.memoryMass F J n t * ∑' s,
          ghostReversalFactor d t s * absoluteScaledMemoryGhostKernel F J n r.rho d i t s * P.memoryWeight r.v s := by
        apply mul_le_mul_of_nonneg_left _ (hm t)
        apply (hr t).2.2.1.sum_le_tsum S
        intro s _
        have hfac : 0 ≤ ghostReversalFactor d t s := by
          apply Finset.prod_nonneg
          intro g _
          exact (zpow_pos (mul_pos hdpos (hV g.val).1) _).le
        exact mul_nonneg (mul_nonneg hfac ((norm_nonneg _).trans (hbound t s))) (hw s).le
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left (hr t).2.2.2 (hm t)
        simpa only [C, mul_assoc, mul_left_comm, mul_comm] using he
  simpa only [Real.sqrt_mul_self hC] using
    finite_support_schur (P.memoryMass F J n) (P.memoryWeight r.v)
      K C C hm hw hC hC hrow hcol
theorem ghost_norm_of_tasks (hAdj: GhostAdjointTask) (hRows: GhostRowsTask)
    (F : FixedData) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) :
    NormBound (P.memoryMass F J n) (memoryGhostKernel F J n r.rho i phi)
      ((Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card) := by
  apply scaled_ghost_domination_of_tasks hAdj hRows F J n r hV hb hmu i 1 (Or.inl rfl)
  intro s t
  have he : absoluteScaledMemoryGhostKernel F J n r.rho 1 i s t =
      absoluteMemoryGhostKernel F J n r.rho i s t := by
    simp only [absoluteScaledMemoryGhostKernel, absoluteMemoryGhostKernel, one_pow, mul_one]
  rw [he]
  exact memoryGhostKernel_norm_le F J n r.rho i phi hphi s t
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem normBound_project {α: Type*} (mass: α → ℝ) (K: α → α → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ a, 0 ≤ mass a)
    (hK : NormBound mass K C) (keep : α → Prop) :
    NormBound mass (projectKernel keep K) C := by
  intro s t f g
  have he :
      (∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * projectKernel keep K a b * g b) =
        ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
          (mass a : ℂ) * star (f a) * K a b * g b := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : keep a
    · simp only [ha, ite_true]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : keep b <;> simp [projectKernel, ha, hb]
    · simp [projectKernel, ha]
  rw [he]
  have hs : (∑ a ∈ s.filter keep, mass a * ‖f a‖ ^ 2) ≤
      ∑ a ∈ s, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => mul_nonneg (hm a) (sq_nonneg _))
  have ht : (∑ b ∈ t.filter keep, mass b * ‖g b‖ ^ 2) ≤
      ∑ b ∈ t, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ C * Real.sqrt (∑ a ∈ s.filter keep, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t.filter keep, mass b * ‖g b‖ ^ 2) := hK _ _ f g
    _ ≤ C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t.filter keep, mass b * ‖g b‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hC) (Real.sqrt_nonneg _)
    _ ≤ C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (mul_nonneg hC (Real.sqrt_nonneg _))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
def singleWeight {P: PrimeGroups} (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val) : ℝ :=
  (-eta F n i / rho) ^ A.card *
  (visitQ F.q n i / rho ^ (2 : ℕ)) ^
    ((zeroMemoryIndices s0).card - A.card) *
  ((b.val.factorial : ℝ)⁻¹) *
  (-eta F n i * P.V g.val / rho) ^ b.val *
  ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
def singleValid {P: PrimeGroups} (g: P.BigGroup) (s0 t0: P.Memory g.val)
    (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val) : Prop :=
  A ⊆ zeroMemoryIndices s0 ∧
    deleteMemoryIndices s0 A + zeroBirthBatch p = t0
def singleKernel {P: PrimeGroups} (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) : ℝ :=
  ∑ A : Finset (Fin s0.card), ∑ b : Fin (t0.card + 1),
    ∑ p : Fin b.val → P.Prime g.val,
      if singleValid g s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0
variable {P: PrimeGroups} (F: FixedData) (J n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
  (s t : P.MemoryState (J + F.ell))
lemma globalSummand_eq_prod (c: GhostChoice s t) :
    (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) =
    ∏ g : P.BigGroup,
      (if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| *
          d ^ (c.2.1 g).val
      else 0) := by
  by_cases hvalid : ghostChoiceValid c
  · rw [ite_eq_left hvalid]
    have hsingle : ∀ g, singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) := fun g => hvalid g
    rw [Finset.prod_congr rfl (fun g _ => ite_eq_left (hsingle g))]
    have hweight : ghostChoiceWeight F n rho i c =
        ∏ g, singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) := rfl
    rw [hweight, Finset.abs_prod]
    have hbirth : ghostBirthCount c = ∑ g : P.BigGroup, (c.2.1 g).val := rfl
    rw [hbirth, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_mul_distrib]
  · rw [ite_eq_right hvalid]
    have hneg : ∃ g0 : P.BigGroup, ¬ singleValid g0 (s.2.2 g0) (t.2.2 g0) (c.1 g0) (c.2.1 g0) (c.2.2 g0) := by
      by_contra hcon
      push Not at hcon
      apply hvalid
      intro g
      exact hcon g
    obtain ⟨g0, hg0⟩ := hneg
    have hzero : (∏ g : P.BigGroup,
      (if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| *
          d ^ (c.2.1 g).val
      else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ g0)
      rw [ite_eq_right hg0]
    rw [hzero]
lemma globalSum_split :
    (∑ c : GhostChoice s t,
      (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0)) =
    ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
    ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
    ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
      (∏ g : P.BigGroup,
        (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| *
            d ^ (b g).val
        else 0)) := by
  have hsplit : ∀ f : GhostChoice s t → ℝ,
    ∑ c, f c = ∑ A, ∑ b, ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val), f (A, ⟨b, p⟩) := by
    intro f
    simp only [GhostChoice]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro A _
    rw [Fintype.sum_sigma]
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  rw [globalSummand_eq_prod F J n rho d i s t (A, ⟨b, p⟩)]
lemma interchange_p (A: (g: P.BigGroup) → Finset (Fin (s.2.2 g).card))
    (b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) :
    (∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
      ∏ g : P.BigGroup,
        (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| *
            d ^ (b g).val
        else 0)) =
    ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
      (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val
      else 0) := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin (b g).val → P.Prime g.val)))
    (f := fun g : P.BigGroup => fun p_g : Fin (b g).val → P.Prime g.val =>
      (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val
      else 0))
  rw [Fintype.piFinset_univ] at h
  exact h.symm
lemma interchange_b
    (G : ∀ g : P.BigGroup, Fin ((t.2.2 g).card + 1) → ℝ) :
    (∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)), ∏ g, G g (b g)) =
    ∏ g, ∑ b_g : Fin ((t.2.2 g).card + 1), G g b_g := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin ((t.2.2 g).card + 1))))
    (f := fun g : P.BigGroup => fun b_g : Fin ((t.2.2 g).card + 1) => G g b_g)
  rw [Fintype.piFinset_univ] at h
  exact h.symm
lemma interchange_A (G: ∀ g: P.BigGroup, Finset (Fin (s.2.2 g).card) → ℝ) :
    (∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)), ∏ g, G g (A g)) =
    ∏ g, ∑ A_g : Finset (Fin (s.2.2 g).card), G g A_g := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Finset (Fin (s.2.2 g).card))))
    (f := fun g : P.BigGroup => fun A_g : Finset (Fin (s.2.2 g).card) => G g A_g)
  rw [Fintype.piFinset_univ] at h
  exact h.symm
lemma globalKernel_eq_prod (hcoord: s.1 = t.1 ∧ s.2.1 = t.2.1) :
    absoluteScaledMemoryGhostKernel F J n rho d i s t =
    ∏ g : P.BigGroup, singleKernel F n rho d i g (s.2.2 g) (t.2.2 g) := by
  unfold absoluteScaledMemoryGhostKernel singleKernel
  rw [ite_eq_left hcoord]
  rw [globalSum_split F J n rho d i s t]
  calc
    (∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
      ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
      ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
        ∏ g, (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| * d ^ (b g).val else 0))
      = ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
        ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
        ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
          (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro b _
        exact interchange_p F J n rho d i s t A b
    _ = ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
        ∏ g : P.BigGroup, ∑ b_g : Fin ((t.2.2 g).card + 1),
          ∑ p_g : Fin b_g.val → P.Prime g.val,
            (if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        exact interchange_b F J t
          (fun g b_g => ∑ p_g : Fin b_g.val → P.Prime g.val,
            (if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0))
    _ = ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (s.2.2 g).card),
        ∑ b_g : Fin ((t.2.2 g).card + 1),
        ∑ p_g : Fin b_g.val → P.Prime g.val,
          (if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0) := by
        exact interchange_A F J s
          (fun g A_g => ∑ b_g : Fin ((t.2.2 g).card + 1),
            ∑ p_g : Fin b_g.val → P.Prime g.val,
              (if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
                |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0))
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {P: PrimeGroups} {g: P.Group}
lemma count_eq_card_filter (z: P.Memory g) (u: P.Particle g) :
    z.count u = (Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = u)).card := by
  have hlen : z.toList.length = z.card := Multiset.length_toList z
  have hcount : z.count u = z.toList.count u := by
    conv_lhs => rw [← Multiset.coe_toList z]
    rw [Multiset.coe_count]
  rw [hcount]
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, by rw [hlen]⟩
  have hvec : v.toList.count u = z.toList.count u := rfl
  have hcard := Fin.card_filter_univ_eq_vector_get_eq_count u v
  have heq : ∀ i : Fin z.card, v.get i = Erdos821.S2Core.memoryEntry z i := by
    intro i
    unfold Erdos821.S2Core.memoryEntry
    rfl
  have hfilter : Finset.univ.filter (fun i : Fin z.card => v.get i = u) =
      Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = u) := by
    apply Finset.filter_congr
    intro i _
    rw [heq i]
  exact hvec.symm.trans (hcard.trans (congrArg Finset.card hfilter))
lemma delete_card (z: P.Memory g) (A: Finset (Fin z.card)) :
    (Erdos821.S2Core.deleteMemoryIndices z A).card = (Finset.univ \ A).card := by
  unfold Erdos821.S2Core.deleteMemoryIndices
  rw [Multiset.coe_card, List.length_map, Finset.length_toList]
lemma delete_count_eq (s: P.Memory g) (A: Finset (Fin s.card))
    (v : P.Particle g) :
    (Erdos821.S2Core.deleteMemoryIndices s A).count v =
    ((Finset.univ \ A).filter (fun i => Erdos821.S2Core.memoryEntry s i = v)).card := by
  unfold Erdos821.S2Core.deleteMemoryIndices
  have h1 : ((((Finset.univ \ A).toList.map (Erdos821.S2Core.memoryEntry s) : List (P.Particle g)) : P.Memory g))
      = (((Finset.univ \ A).val).map (Erdos821.S2Core.memoryEntry s)) := by
    rw [← Finset.coe_toList, Multiset.map_coe]
  rw [h1, Multiset.count_map]
  have hpred : (((Finset.univ \ A).val).filter (fun a => v = Erdos821.S2Core.memoryEntry s a))
      = (((Finset.univ \ A).val).filter (fun a => Erdos821.S2Core.memoryEntry s a = v)) := by
    apply Multiset.filter_congr
    intro a _
    exact eq_comm
  rw [hpred]
  have h2 : ((((Finset.univ \ A).val).filter (fun i => Erdos821.S2Core.memoryEntry s i = v)).card)
      = (((Finset.univ \ A).filter (fun i => Erdos821.S2Core.memoryEntry s i = v)).card) := by
    rw [← Finset.filter_val]
    rfl
  rw [h2]
lemma birth_card {b: ℕ} (p: Fin b → P.Prime g) :
    (Erdos821.S2Core.zeroBirthBatch (P := P) (g := g) p).card = b := by
  unfold Erdos821.S2Core.zeroBirthBatch
  rw [Multiset.coe_card]
  simp
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {F: FixedData} {n: ℕ} {rho: ℝ} {i: Fin (n + 1)}
  {g : P.BigGroup} {s0 t0 : P.Memory g.val}
  {A : Finset (Fin s0.card)} {b : Fin (t0.card + 1)}
  {p : Fin b.val → P.Prime g.val}
lemma eta_pos (F: FixedData) (n: ℕ) (i: Fin (n + 1)): 0 < eta F n i := by
  unfold eta
  have hq : visitQ F.q n i < 1 := by
    unfold visitQ
    by_cases h : i.val = 0 ∨ i.val = n
    · rw [ite_eq_left h]
      have hq0 : 0 < F.q := F.q_pos
      have hq1 : F.q < 1 := F.q_lt
      have hsqrt : Real.sqrt F.q < 1 := by
        have h := Real.sqrt_lt_sqrt hq0.le hq1
        simpa only [Real.sqrt_one] using h
      exact hsqrt
    · rw [ite_eq_right h]
      exact F.q_lt
  linarith
lemma visitQ_pos (F: FixedData) (n: ℕ) (i: Fin (n + 1)): 0 < visitQ F.q n i := by
  unfold visitQ
  by_cases h : i.val = 0 ∨ i.val = n
  · rw [ite_eq_left h]
    exact Real.sqrt_pos.mpr F.q_pos
  · rw [ite_eq_right h]
    exact F.q_pos
lemma tiltedMu_pos {P: PrimeGroups} {F: FixedData} {n: ℕ} {g: P.Group}
    {q : P.Prime g} (hV : 0 < P.V g)
    (hbase : 0 < baselinePrime F n q.val) :
    0 < tiltedMu F P n g q := by
  unfold tiltedMu
  apply inv_pos.mpr
  apply mul_pos
  apply mul_pos
  · exact hV
  · exact Nat.cast_pos.mpr (P.prime g q.val q.property).pos
  · exact hbase
end Erdos821.P3Adj
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.

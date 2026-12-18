import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 26, problem 466.
-- Counterexample construction based on Gabriel Fernandes, Renan Maneli Mezabarba,
-- and Vinicius de Oliveira Rodrigues, A discretely Lindelof space which is not
-- Lindelof, arXiv:2612.22947 (14 December 2026), together with an elementary
-- ZFC proof of the existence of a scale above the continuum.

open Set Topology Filter Cardinal Ordinal
open scoped Classical

noncomputable section

namespace DiscretelyLindelof466

/-! ### Section 1: Ordinal and cardinal helpers, and compact factor spaces -/

private abbrev OrdType (c : Cardinal.{0}) : Type := c.ord.ToType

private lemma mk_ordType (c : Cardinal.{0}) : #(OrdType c) = c := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private def ordVal {c : Cardinal.{0}} (x : OrdType c) : Ordinal.{0} :=
  ((Ordinal.ToType.mk (o := c.ord)).symm x).1

private lemma ordVal_lt {c : Cardinal.{0}} (x : OrdType c) : ordVal x < c.ord :=
  ((Ordinal.ToType.mk (o := c.ord)).symm x).2

private lemma ordVal_lt_iff {c : Cardinal.{0}} {x y : OrdType c} :
    ordVal x < ordVal y ↔ x < y := by
  change ((Ordinal.ToType.mk (o := c.ord)).symm x) < ((Ordinal.ToType.mk (o := c.ord)).symm y) ↔ x < y
  exact (Ordinal.ToType.mk (o := c.ord)).symm.lt_iff_lt

private lemma ordVal_le_iff {c : Cardinal.{0}} {x y : OrdType c} :
    ordVal x ≤ ordVal y ↔ x ≤ y := by
  change ((Ordinal.ToType.mk (o := c.ord)).symm x) ≤ ((Ordinal.ToType.mk (o := c.ord)).symm y) ↔ x ≤ y
  exact (Ordinal.ToType.mk (o := c.ord)).symm.le_iff_le

private lemma ordVal_inj {c : Cardinal.{0}} {x y : OrdType c} (h : ordVal x = ordVal y) : x = y :=
  le_antisymm (ordVal_le_iff.mp h.le) (ordVal_le_iff.mp h.ge)

private def ofOrd {c : Cardinal.{0}} (o : Ordinal.{0}) (ho : o < c.ord) : OrdType c :=
  Ordinal.ToType.mk ⟨o, ho⟩

private lemma ordVal_ofOrd {c : Cardinal.{0}} (o : Ordinal.{0}) (ho : o < c.ord) :
    ordVal (ofOrd o ho) = o := by
  simp [ordVal, ofOrd]

private lemma exists_gt_of_lt_regular {c : Cardinal.{0}} (hc : c.IsRegular)
    {ι : Type} (hι : #ι < c) (g : ι → OrdType c) :
    ∃ b : OrdType c, ∀ i, g i < b := by
  have hlt : ⨆ i, (ordVal (g i) + 1) < c.ord := by
    have h1 : ∀ i, ordVal (g i) < c.ord := fun i => ordVal_lt (g i)
    have h2 : #ι < c.ord.cof := by rwa [hc.cof_ord]
    exact Ordinal.iSup_add_one_lt_of_lt_cof h2 h1
  refine ⟨ofOrd (⨆ i, (ordVal (g i) + 1)) hlt, fun i => ?_⟩
  rw [← ordVal_lt_iff, ordVal_ofOrd]
  have hbdd : BddAbove (Set.range (fun j => ordVal (g j) + 1)) :=
    Ordinal.bddAbove_of_small
  exact lt_of_lt_of_le (Order.lt_succ (ordVal (g i))) (le_ciSup hbdd i)

private lemma exists_ge_of_lt_regular {c : Cardinal.{0}} (hc : c.IsRegular)
    {ι : Type} (hι : #ι < c) (g : ι → OrdType c) :
    ∃ b : OrdType c, ∀ i, g i ≤ b := by
  obtain ⟨b, hb⟩ := exists_gt_of_lt_regular hc hι g
  exact ⟨b, fun i => (hb i).le⟩

private def ordZero {c : Cardinal.{0}} (hc : c.IsRegular) : OrdType c :=
  ofOrd 0 hc.ord_pos

private lemma ordZero_le {c : Cardinal.{0}} (hc : c.IsRegular) (x : OrdType c) :
    ordZero hc ≤ x := by
  rw [← ordVal_le_iff, ordZero, ordVal_ofOrd]
  exact zero_le

private def ordSucc {c : Cardinal.{0}} (hc : c.IsRegular) (x : OrdType c) : OrdType c :=
  ofOrd (Order.succ (ordVal x)) (by
    have hlim : Order.IsSuccLimit c.ord := by
      rw [← Ordinal.one_lt_cof_iff, hc.cof_ord]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hc.aleph0_le
    exact hlim.succ_lt (ordVal_lt x))

private lemma lt_ordSucc {c : Cardinal.{0}} (hc : c.IsRegular) (x : OrdType c) :
    x < ordSucc hc x := by
  rw [← ordVal_lt_iff, ordSucc, ordVal_ofOrd]
  exact Order.lt_succ _

private lemma lt_ordSucc_iff {c : Cardinal.{0}} (hc : c.IsRegular) {x y : OrdType c} :
    y < ordSucc hc x ↔ y ≤ x := by
  rw [← ordVal_lt_iff, ← ordVal_le_iff, ordSucc, ordVal_ofOrd]
  exact Order.lt_succ_iff

private lemma card_Iio_ordType {c : Cardinal.{0}} (x : OrdType c) :
    #{y : OrdType c // y < x} < c := by
  let e : {y : OrdType c // y < x} ≃ (ordVal x).ToType :=
    { toFun := fun y => Ordinal.ToType.mk ⟨ordVal y.1, ordVal_lt_iff.mpr y.2⟩
      invFun := fun z =>
        let o := (Ordinal.ToType.mk (o := ordVal x)).symm z
        ⟨ofOrd o.1 (o.2.trans (ordVal_lt x)), by
          rw [← ordVal_lt_iff, ordVal_ofOrd]; exact o.2⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply ordVal_inj
        dsimp only
        rw [ordVal_ofOrd]
        exact congrArg Subtype.val ((Ordinal.ToType.mk (o := ordVal x)).symm_apply_apply
          ⟨ordVal y.1, ordVal_lt_iff.mpr y.2⟩)
      right_inv := fun z => by
        dsimp only
        have h1 : (⟨ordVal (ofOrd ((Ordinal.ToType.mk (o := ordVal x)).symm z).1
            (((Ordinal.ToType.mk (o := ordVal x)).symm z).2.trans (ordVal_lt x))),
            ordVal_lt_iff.mpr (by rw [← ordVal_lt_iff, ordVal_ofOrd]; exact
              ((Ordinal.ToType.mk (o := ordVal x)).symm z).2)⟩ : Set.Iio (ordVal x)) =
            (Ordinal.ToType.mk (o := ordVal x)).symm z := by
          apply Subtype.ext
          exact ordVal_ofOrd _ _
        rw [h1]
        exact (Ordinal.ToType.mk (o := ordVal x)).apply_symm_apply z }
  rw [Cardinal.mk_congr e, Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact ordVal_lt x

private lemma exists_cofinal_of_card_eq {c : Cardinal.{0}}
    {S : Set (OrdType c)} (hS : #S = c) (α : OrdType c) :
    ∃ β ∈ S, α ≤ β := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {y : OrdType c | y < α} := fun y hy => h y hy
  have hle : #S ≤ #{y : OrdType c // y < α} := Cardinal.mk_le_mk_of_subset hsub
  rw [hS] at hle
  exact not_lt_of_ge hle (card_Iio_ordType α)

/-! Compact linear order on `Factor c := WithTop (OrdType c)` -/

private abbrev Factor (c : Cardinal.{0}) : Type := WithTop (OrdType c)

private lemma factor_wf (c : Cardinal.{0}) : WellFounded (· < · : Factor c → Factor c → Prop) :=
  wellFounded_lt

private def factorInf {c : Cardinal.{0}} (s : Set (Factor c)) : Factor c :=
  if hs : s.Nonempty then (factor_wf c).min s hs else ⊤

private lemma factorInf_mem {c : Cardinal.{0}} {s : Set (Factor c)} (hs : s.Nonempty) :
    factorInf s ∈ s := by
  simp only [factorInf, hs, ↓reduceDIte]
  exact (factor_wf c).min_mem s hs

private lemma factorInf_le {c : Cardinal.{0}} {s : Set (Factor c)} {a : Factor c} (ha : a ∈ s) :
    factorInf s ≤ a := by
  have hs : s.Nonempty := ⟨a, ha⟩
  simp only [factorInf, hs, ↓reduceDIte]
  exact not_lt.mp fun hlt => (factor_wf c).not_lt_min s ha hlt

private lemma le_factorInf {c : Cardinal.{0}} {s : Set (Factor c)} {a : Factor c}
    (h : ∀ b ∈ s, a ≤ b) : a ≤ factorInf s := by
  by_cases hs : s.Nonempty
  · simp only [factorInf, hs, ↓reduceDIte]
    exact h _ ((factor_wf c).min_mem s hs)
  · simp only [factorInf, hs, ↓reduceDIte]
    exact le_top

private def factorSup {c : Cardinal.{0}} (s : Set (Factor c)) : Factor c :=
  factorInf {y : Factor c | ∀ x ∈ s, x ≤ y}

private lemma le_factorSup {c : Cardinal.{0}} {s : Set (Factor c)} {a : Factor c} (ha : a ∈ s) :
    a ≤ factorSup s :=
  le_factorInf fun _ hy => hy a ha

private lemma factorSup_le {c : Cardinal.{0}} {s : Set (Factor c)} {a : Factor c}
    (h : ∀ x ∈ s, x ≤ a) : factorSup s ≤ a :=
  factorInf_le h

private abbrev factorCCLO {c : Cardinal.{0}} (hc : c.IsRegular) :
    ConditionallyCompleteLinearOrder (Factor c) :=
  { (inferInstance : LinearOrder (Factor c)) with
    sup := max
    le_sup_left := le_max_left
    le_sup_right := le_max_right
    sup_le := fun _ _ _ => max_le
    inf := min
    inf_le_left := min_le_left
    inf_le_right := min_le_right
    le_inf := fun _ _ _ => le_min
    sSup := factorSup
    sInf := factorInf
    isLUB_csSup := fun _ _ _ => ⟨fun _ ha => le_factorSup ha, fun _ h => factorSup_le h⟩
    isGLB_csInf := fun _ _ _ => ⟨fun _ ha => factorInf_le ha, fun _ h => le_factorInf h⟩
    csSup_of_not_bddAbove := fun _ h => (h ⟨⊤, fun _ _ => le_top⟩).elim
    csInf_of_not_bddBelow := fun _ h =>
      (h ⟨(ordZero hc : Factor c), fun x _ => by
        cases x using WithTop.recTopCoe with
        | top => exact le_top
        | coe a => exact WithTop.coe_le_coe.mpr (ordZero_le hc a)⟩).elim }

private abbrev factorTop (c : Cardinal.{0}) : TopologicalSpace (Factor c) :=
  Preorder.topology (Factor c)

private lemma factorOrderTop (c : Cardinal.{0}) :
    @OrderTopology (Factor c) (factorTop c) _ := by
  let _ : TopologicalSpace (Factor c) := factorTop c
  exact ⟨rfl⟩

private lemma factorCompact {c : Cardinal.{0}} (hc : c.IsRegular) :
    @CompactSpace (Factor c) (factorTop c) := by
  let _ : ConditionallyCompleteLinearOrder (Factor c) := factorCCLO hc
  let _ : TopologicalSpace (Factor c) := factorTop c
  have _ : OrderTopology (Factor c) := factorOrderTop c
  have hcomp : IsCompact (Set.Icc (ordZero hc : Factor c) (⊤ : Factor c)) := isCompact_Icc
  have huniv : Set.Icc (ordZero hc : Factor c) (⊤ : Factor c) = Set.univ := by
    ext x
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    refine ⟨?_, le_top⟩
    cases x using WithTop.recTopCoe with
    | top => exact le_top
    | coe a => exact WithTop.coe_le_coe.mpr (ordZero_le hc a)
  rw [huniv] at hcomp
  exact isCompact_univ_iff.mp hcomp

private lemma factor_isClopen_Iic {c : Cardinal.{0}} (hc : c.IsRegular) (a : OrdType c) :
    @IsClopen (Factor c) (factorTop c) (Set.Iic (a : Factor c)) := by
  let _ : TopologicalSpace (Factor c) := factorTop c
  have _ : OrderTopology (Factor c) := factorOrderTop c
  refine ⟨isClosed_Iic, ?_⟩
  have heq : Set.Iic (a : Factor c) = Set.Iio (ordSucc hc a : Factor c) := by
    ext y
    cases y using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      simp only [Set.mem_Iic, Set.mem_Iio, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      exact (lt_ordSucc_iff hc).symm
  rw [heq]
  exact isOpen_Iio

private lemma factor_isClopen_Ioi {c : Cardinal.{0}} (hc : c.IsRegular) (a : OrdType c) :
    @IsClopen (Factor c) (factorTop c) (Set.Ioi (a : Factor c)) := by
  let _ : TopologicalSpace (Factor c) := factorTop c
  have _ : OrderTopology (Factor c) := factorOrderTop c
  have h : Set.Ioi (a : Factor c) = (Set.Iic (a : Factor c))ᶜ := by
    ext y; simp
  rw [h]
  exact (factor_isClopen_Iic hc a).compl

private lemma factor_exists_clopen_nhds {c : Cardinal.{0}} (hc : c.IsRegular)
    {z : Factor c} {U : Set (Factor c)}
    (hU : @IsOpen (Factor c) (factorTop c) U) (hz : z ∈ U) :
    ∃ V : Set (Factor c), @IsClopen (Factor c) (factorTop c) V ∧ z ∈ V ∧ V ⊆ U := by
  let _ : TopologicalSpace (Factor c) := factorTop c
  have _ : OrderTopology (Factor c) := factorOrderTop c
  have hmem : U ∈ nhds z := hU.mem_nhds hz
  cases z using WithTop.recTopCoe with
  | top =>
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds' hmem (WithTop.coe_lt_top (ordZero hc))
    cases a using WithTop.recTopCoe with
    | top => exact (lt_irrefl _ ha.2).elim
    | coe a₀ =>
      refine ⟨Set.Ioi (a₀ : Factor c), factor_isClopen_Ioi hc a₀, ha.2, ?_⟩
      intro y hy
      exact hsub ⟨hy, le_top⟩
  | coe z₀ =>
    by_cases hbot : z₀ = ordZero hc
    · subst hbot
      refine ⟨Set.Iic (ordZero hc : Factor c), factor_isClopen_Iic hc (ordZero hc),
        (le_rfl : (ordZero hc : Factor c) ≤ _), ?_⟩
      intro y hy
      cases y using WithTop.recTopCoe with
      | top => exact (not_le.mpr (WithTop.coe_lt_top (ordZero hc)) hy).elim
      | coe y₀ =>
        have : y₀ = ordZero hc := le_antisymm (WithTop.coe_le_coe.mp hy) (ordZero_le hc y₀)
        simpa [this] using hz
    · have hlt : (ordZero hc : Factor c) < (z₀ : Factor c) := by
        rw [WithTop.coe_lt_coe]
        exact lt_of_le_of_ne (ordZero_le hc z₀) (Ne.symm hbot)
      obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
        (mem_nhds_iff_exists_Ioo_subset'
          ⟨(ordZero hc : Factor c), hlt⟩
          ⟨(⊤ : Factor c), WithTop.coe_lt_top z₀⟩).mp hmem
      cases a using WithTop.recTopCoe with
      | top => exact (not_top_lt ha).elim
      | coe a₀ =>
        refine ⟨Set.Ioi (a₀ : Factor c) ∩ Set.Iic (z₀ : Factor c),
          (factor_isClopen_Ioi hc a₀).inter (factor_isClopen_Iic hc z₀),
          ⟨ha, (le_rfl : (z₀ : Factor c) ≤ _)⟩, ?_⟩
        intro y hy
        exact hsub ⟨hy.1, lt_of_le_of_lt hy.2 hb⟩

/-! ### Section 2: Elementary ZFC scale above the continuum -/

private def kap0 (n : ℕ) : Cardinal.{0} :=
  Order.succ^[n + 1] Cardinal.continuum.{0}

private lemma continuum_lt_kap0 : ∀ n : ℕ, Cardinal.continuum.{0} < kap0 n := by
  intro n
  induction n with
  | zero =>
    simp [kap0]
  | succ n ih =>
    have hstep : kap0 (n + 1) = Order.succ (kap0 n) := by
      simp [kap0, Function.iterate_succ_apply']
    rw [hstep]
    exact ih.trans (Order.lt_succ _)

private lemma aleph0_lt_kap0 (n : ℕ) : ℵ₀ < kap0 n :=
  lt_of_le_of_lt Cardinal.aleph0_le_continuum (continuum_lt_kap0 n)

private lemma kap0_regular (n : ℕ) : (kap0 n).IsRegular := by
  have hle : Cardinal.continuum.{0} ≤ Order.succ^[n] Cardinal.continuum.{0} := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Order.le_succ _)
  have hstep : kap0 n = Order.succ (Order.succ^[n] Cardinal.continuum.{0}) := by
    simp [kap0, Function.iterate_succ_apply']
  rw [hstep]
  exact Cardinal.isRegular_succ (Cardinal.aleph0_le_continuum.trans hle)

private lemma kap0_strictMono : StrictMono kap0 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hstep : kap0 (n + 1) = Order.succ (kap0 n) := by
    simp [kap0, Function.iterate_succ_apply']
  rw [hstep]
  exact Order.lt_succ _

private def mu0 : Cardinal.{0} := ⨆ n : ℕ, kap0 n

private lemma kap0_le_mu0 (n : ℕ) : kap0 n ≤ mu0 :=
  le_ciSup Cardinal.bddAbove_of_small n

private lemma kap0_lt_mu0 (n : ℕ) : kap0 n < mu0 :=
  (kap0_strictMono (Nat.lt_succ_self n)).trans_le (kap0_le_mu0 (n + 1))

private lemma continuum_lt_mu0 : Cardinal.continuum.{0} < mu0 :=
  (continuum_lt_kap0 0).trans (kap0_lt_mu0 0)

private lemma aleph0_lt_mu0 : ℵ₀ < mu0 :=
  (aleph0_lt_kap0 0).trans (kap0_lt_mu0 0)

private lemma mu0_not_isRegular : ¬ mu0.IsRegular := by
  intro hreg
  have hsum : Cardinal.sum kap0 < mu0 :=
    Cardinal.sum_lt_of_isRegular hreg (by simpa using aleph0_lt_mu0) kap0_lt_mu0
  have hle : mu0 ≤ Cardinal.sum kap0 :=
    ciSup_le fun n => Cardinal.le_sum kap0 n
  exact not_lt_of_ge hle hsum

private abbrev ProdK : Type := ∀ n : ℕ, OrdType (kap0 n)
private abbrev TopProdK : Type := ∀ n : ℕ, Factor (kap0 n)

private def liftK (f : ProdK) : TopProdK := fun n => (f n : Factor (kap0 n))

private def leFin (f g : TopProdK) : Prop := ∀ᶠ n in Filter.cofinite, f n ≤ g n
private def ltFin (f g : TopProdK) : Prop := ∀ᶠ n in Filter.cofinite, f n < g n
private def eqFin (f g : TopProdK) : Prop := ∀ᶠ n in Filter.cofinite, f n = g n
private def lneqFin (f g : TopProdK) : Prop := leFin f g ∧ ¬ leFin g f

private lemma leFin_refl (f : TopProdK) : leFin f f :=
  Eventually.of_forall fun _ => le_rfl

private lemma leFin_trans {f g h : TopProdK} (h1 : leFin f g) (h2 : leFin g h) : leFin f h :=
  (h1.and h2).mono fun _ ⟨a, b⟩ => a.trans b

private lemma ltFin_of_lt_le {f g h : TopProdK} (h1 : ltFin f g) (h2 : leFin g h) : ltFin f h :=
  (h1.and h2).mono fun _ ⟨a, b⟩ => lt_of_lt_of_le a b

private lemma ltFin_le {f g : TopProdK} (h : ltFin f g) : leFin f g :=
  h.mono fun _ a => a.le

private lemma eqFin_iff {f g : TopProdK} : eqFin f g ↔ leFin f g ∧ leFin g f := by
  constructor
  · intro h
    exact ⟨h.mono fun _ a => a.le, h.mono fun _ a => a.ge⟩
  · rintro ⟨h1, h2⟩
    exact (h1.and h2).mono fun _ ⟨a, b⟩ => le_antisymm a b

private lemma lneqFin_of_le_lneq {f g h : TopProdK} (h1 : leFin f g) (h2 : lneqFin g h) :
    lneqFin f h :=
  ⟨leFin_trans h1 h2.1, fun h3 => h2.2 (leFin_trans h3 h1)⟩

private lemma exists_eub_cofinite {θ : Cardinal.{0}} (hθ : θ.IsRegular)
    (hcont : Cardinal.continuum.{0} < θ)
    (f : OrdType θ → ProdK)
    (hf : ∀ α β, α < β → ltFin (liftK (f α)) (liftK (f β))) :
    ∃ g : TopProdK,
      (∀ α, leFin (liftK (f α)) g) ∧
      (∀ g' : TopProdK, ltFin g' g → ∃ α, ltFin g' (liftK (f α))) := by
  have hf_le : ∀ α β, α ≤ β → leFin (liftK (f α)) (liftK (f β)) := by
    intro α β h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact leFin_refl _
    · exact ltFin_le (hf α β hlt)
  have hbool_lt : #Bool < θ :=
    lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite Bool) hθ.aleph0_le
  have hlub : ∃ g : TopProdK,
      (∀ α, leFin (liftK (f α)) g) ∧
      (∀ g' : TopProdK, (∀ α, leFin (liftK (f α)) g') → leFin g g') := by
    by_contra hnolub
    push Not at hnolub
    have hstep_dec : ∀ g : TopProdK, (∀ α, leFin (liftK (f α)) g) →
        ∃ g' : TopProdK, (∀ α, leFin (liftK (f α)) g') ∧ lneqFin g' g := by
      intro g hg
      obtain ⟨u, hu, hnot⟩ := hnolub g hg
      refine ⟨fun n => min (g n) (u n), ?_, ?_, ?_⟩
      · intro α
        exact ((hg α).and (hu α)).mono fun n ⟨h1, h2⟩ => le_min h1 h2
      · exact Eventually.of_forall fun n => min_le_left _ _
      · intro hge
        apply hnot
        exact hge.mono fun n hn => hn.trans (min_le_right _ _)
    have hlimit : ∀ (ζ : OrdType ℵ₁) (gs : {ξ : OrdType ℵ₁ // ξ < ζ} → TopProdK),
        (∀ ξ, ∀ α, leFin (liftK (f α)) (gs ξ)) →
        (∃ ξ, gs ξ = fun _ => ⊤) →
        (∀ ξ₁ ξ₂ : {ξ : OrdType ℵ₁ // ξ < ζ}, ξ₁.1 < ξ₂.1 → lneqFin (gs ξ₂) (gs ξ₁)) →
        (∀ ξ : {ξ : OrdType ℵ₁ // ξ < ζ}, ∃ ξ' : {ξ : OrdType ℵ₁ // ξ < ζ}, ξ.1 < ξ'.1) →
        ∃ (g : TopProdK) (α₀ : OrdType θ),
          (∀ α, leFin (liftK (f α)) g) ∧
          (∀ ξ, lneqFin g (gs ξ)) ∧
          (∀ α, α₀ ≤ α → eqFin (fun n => factorInf {y : Factor (kap0 n) |
              (∃ ξ, gs ξ n = y) ∧ liftK (f α) n ≤ y}) g) := by
      intro ζ gs hgs_ub hgs_top hgs_dec hζ_lim
      let S : ∀ n : ℕ, Set (Factor (kap0 n)) := fun n => Set.range (fun ξ => gs ξ n)
      let h : OrdType θ → TopProdK := fun α n =>
        factorInf {y : Factor (kap0 n) | y ∈ S n ∧ liftK (f α) n ≤ y}
      have hh_mem : ∀ α n, h α n ∈ S n := by
        intro α n
        obtain ⟨ξ₀, hξ₀⟩ := hgs_top
        have hne : {y : Factor (kap0 n) | y ∈ S n ∧ liftK (f α) n ≤ y}.Nonempty :=
          ⟨⊤, ⟨ξ₀, by simp [hξ₀]⟩, le_top⟩
        exact (factorInf_mem hne).1
      have hh_ge_f : ∀ α n, liftK (f α) n ≤ h α n := by
        intro α n
        obtain ⟨ξ₀, hξ₀⟩ := hgs_top
        have hne : {y : Factor (kap0 n) | y ∈ S n ∧ liftK (f α) n ≤ y}.Nonempty :=
          ⟨⊤, ⟨ξ₀, by simp [hξ₀]⟩, le_top⟩
        exact (factorInf_mem hne).2
      have hh_mono : ∀ α β, α ≤ β → leFin (h α) (h β) := by
        intro α β hαβ
        exact (hf_le α β hαβ).mono fun n hn => by
          apply le_factorInf
          rintro y ⟨hyS, hyf⟩
          exact factorInf_le ⟨hyS, hn.trans hyf⟩
      let hSub : OrdType θ → (∀ n : ℕ, S n) := fun α n => ⟨h α n, hh_mem α n⟩
      have hcard_prod : #(∀ n : ℕ, S n) < θ := by
        have hSn : ∀ n, #(S n) ≤ ℵ₀ := by
          intro n
          have hlt : #{ξ : OrdType ℵ₁ // ξ < ζ} < Order.succ ℵ₀ := by
            simpa [Cardinal.succ_aleph0] using card_Iio_ordType ζ
          have hle : #{ξ : OrdType ℵ₁ // ξ < ζ} ≤ ℵ₀ := Order.le_of_lt_succ hlt
          exact (Cardinal.mk_range_le).trans hle
        calc #(∀ n : ℕ, S n) = Cardinal.prod (fun n => #(S n)) := Cardinal.mk_pi _
          _ ≤ Cardinal.prod (fun _ : ℕ => (ℵ₀ : Cardinal.{0})) :=
              Cardinal.prod_le_prod _ _ hSn
          _ = ℵ₀ ^ (ℵ₀ : Cardinal.{0}) := by simp [Cardinal.prod_const]
          _ = Cardinal.continuum.{0} := Cardinal.aleph0_power_aleph0
          _ < θ := hcont
      have hcard_dom : #(OrdType θ) = θ := mk_ordType θ
      obtain ⟨gSub, hgSub⟩ := Cardinal.infinite_pigeonhole hSub
        (by rw [hcard_dom]; exact hθ.aleph0_le)
        (by rw [hcard_dom, hθ.cof_ord]; exact hcard_prod)
      let g : TopProdK := fun n => (gSub n).1
      have hfib_card : #(hSub ⁻¹' {gSub}) = θ := by rwa [hcard_dom] at hgSub
      obtain ⟨α₀, hα₀, _⟩ := exists_cofinal_of_card_eq hfib_card (ordZero hθ)
      have hstab : ∀ α, α₀ ≤ α → eqFin (h α) g := by
        intro α hα
        obtain ⟨α₁, hα₁, hαle⟩ := exists_cofinal_of_card_eq hfib_card α
        have h0eq : h α₀ = g := by
          funext n; exact congrArg Subtype.val (congrFun hα₀ n)
        have h1eq : h α₁ = g := by
          funext n; exact congrArg Subtype.val (congrFun hα₁ n)
        rw [eqFin_iff]
        exact ⟨h1eq ▸ hh_mono α α₁ hαle, h0eq ▸ hh_mono α₀ α hα⟩
      refine ⟨g, α₀, ?_, ?_, hstab⟩
      · intro α
        obtain ⟨β, hβ⟩ := exists_ge_of_lt_regular hθ hbool_lt (fun b : Bool => if b then α else α₀)
        have h1 : leFin (liftK (f α)) (liftK (f β)) := hf_le α β (hβ true)
        have h2 : leFin (liftK (f β)) (h β) := Eventually.of_forall (hh_ge_f β)
        have h3 : leFin (h β) g := (eqFin_iff.mp (hstab β (hβ false))).1
        exact leFin_trans h1 (leFin_trans h2 h3)
      · intro ξ
        have hle_any : ∀ η : {x : OrdType ℵ₁ // x < ζ}, leFin g (gs η) := by
          intro η
          have h0eq : h α₀ = g := by
            funext n; exact congrArg Subtype.val (congrFun hα₀ n)
          rw [← h0eq]
          exact (hgs_ub η α₀).mono fun n hn => factorInf_le ⟨⟨η, rfl⟩, hn⟩
        obtain ⟨ξ', hξ'⟩ := hζ_lim ξ
        exact lneqFin_of_le_lneq (hle_any ξ') (hgs_dec ξ ξ' hξ')
    have hω1 : (ℵ₁ : Cardinal.{0}).IsRegular := Cardinal.isRegular_aleph_one
    have hexPred : ∀ (ζ : OrdType ℵ₁),
        ¬ (∀ ξ : OrdType ℵ₁, ξ < ζ → ∃ ξ' : OrdType ℵ₁, ξ < ξ' ∧ ξ' < ζ) →
        ∃ ξ : OrdType ℵ₁, ξ < ζ ∧ ∀ ξ' : OrdType ℵ₁, ξ' < ζ → ξ' ≤ ξ := by
      intro ζ hlim
      push Not at hlim
      obtain ⟨ξ, hξ, hmax⟩ := hlim
      exact ⟨ξ, hξ, fun ξ' hξ' => not_lt.mp fun hlt => not_lt.mpr (hmax ξ' hlt) hξ'⟩
    let recStep (ζ : OrdType ℵ₁) (prev : {x : OrdType ℵ₁ // x < ζ} → TopProdK × OrdType θ) :
        TopProdK × OrdType θ :=
      if h0 : ζ = ordZero hω1 then
        (fun _ => ⊤, ordZero hθ)
      else if hlim : ∀ ξ : OrdType ℵ₁, ξ < ζ → ∃ ξ' : OrdType ℵ₁, ξ < ξ' ∧ ξ' < ζ then
        if hvalid :
          (∀ ξ : {x : OrdType ℵ₁ // x < ζ}, ∀ α, leFin (liftK (f α)) (prev ξ).1) ∧
          (∃ ξ : {x : OrdType ℵ₁ // x < ζ}, (prev ξ).1 = fun _ => ⊤) ∧
          (∀ ξ₁ ξ₂ : {x : OrdType ℵ₁ // x < ζ}, ξ₁.1 < ξ₂.1 → lneqFin (prev ξ₂).1 (prev ξ₁).1)
        then
          let ex := hlimit ζ (fun ξ => (prev ξ).1) hvalid.1 hvalid.2.1 hvalid.2.2
            (fun ξ => by obtain ⟨ξ', h1, h2⟩ := hlim ξ.1 ξ.2; exact ⟨⟨ξ', h2⟩, h1⟩)
          (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
        else (fun _ => ⊤, ordZero hθ)
      else
        let ξ : {x : OrdType ℵ₁ // x < ζ} :=
          ⟨Classical.choose (hexPred ζ hlim), (Classical.choose_spec (hexPred ζ hlim)).1⟩
        if hub : ∀ α, leFin (liftK (f α)) (prev ξ).1 then
          (Classical.choose (hstep_dec (prev ξ).1 hub), ordZero hθ)
        else (fun _ => ⊤, ordZero hθ)
    let recSeq : OrdType ℵ₁ → TopProdK × OrdType θ :=
      WellFounded.fix wellFounded_lt fun ζ ih => recStep ζ (fun ξ => ih ξ.1 ξ.2)
    have hrec_eq : ∀ ζ : OrdType ℵ₁, recSeq ζ = recStep ζ (fun ξ => recSeq ξ.1) := by
      intro ζ
      change WellFounded.fix _ _ ζ = _
      rw [WellFounded.fix_eq]
    let G : OrdType ℵ₁ → TopProdK := fun ζ => (recSeq ζ).1
    let A : OrdType ℵ₁ → OrdType θ := fun ζ => (recSeq ζ).2
    have hG_zero : G (ordZero hω1) = fun _ => ⊤ := by
      change (recSeq (ordZero hω1)).1 = _
      rw [hrec_eq]
      simp [recStep]
    have hinv : ∀ ζ : OrdType ℵ₁,
        (∀ α, leFin (liftK (f α)) (G ζ)) ∧
        (∀ ξ, ξ < ζ → lneqFin (G ζ) (G ξ)) ∧
        ((ζ ≠ ordZero hω1 ∧ ∀ ξ, ξ < ζ → ∃ ξ', ξ < ξ' ∧ ξ' < ζ) →
          ∀ α, A ζ ≤ α → eqFin (fun n => factorInf {y : Factor (kap0 n) |
            (∃ ξ : {x : OrdType ℵ₁ // x < ζ}, G ξ.1 n = y) ∧ liftK (f α) n ≤ y}) (G ζ)) := by
      intro ζ
      induction ζ using WellFoundedLT.induction with
      | ind ζ ih =>
        by_cases h0 : ζ = ordZero hω1
        · subst h0
          refine ⟨?_, ?_, ?_⟩
          · intro α; rw [hG_zero]; exact Eventually.of_forall fun _ => le_top
          · intro ξ hξ; exact (not_lt_of_ge (ordZero_le hω1 ξ) hξ).elim
          · rintro ⟨hne, _⟩; exact (hne rfl).elim
        · by_cases hlim : ∀ ξ : OrdType ℵ₁, ξ < ζ → ∃ ξ' : OrdType ℵ₁, ξ < ξ' ∧ ξ' < ζ
          · have hvalid :
                (∀ ξ : {x : OrdType ℵ₁ // x < ζ}, ∀ α, leFin (liftK (f α)) (recSeq ξ.1).1) ∧
                (∃ ξ : {x : OrdType ℵ₁ // x < ζ}, (recSeq ξ.1).1 = fun _ => ⊤) ∧
                (∀ ξ₁ ξ₂ : {x : OrdType ℵ₁ // x < ζ}, ξ₁.1 < ξ₂.1 →
                  lneqFin (recSeq ξ₂.1).1 (recSeq ξ₁.1).1) :=
              ⟨fun ξ => (ih ξ.1 ξ.2).1,
               ⟨⟨ordZero hω1, lt_of_le_of_ne (ordZero_le hω1 ζ) (Ne.symm h0)⟩, hG_zero⟩,
               fun ξ₁ ξ₂ hlt => (ih ξ₂.1 ξ₂.2).2.1 ξ₁.1 hlt⟩
            have hrec : recSeq ζ =
                let ex := hlimit ζ (fun ξ => (recSeq ξ.1).1) hvalid.1 hvalid.2.1 hvalid.2.2
                  (fun ξ => by obtain ⟨ξ', h1, h2⟩ := hlim ξ.1 ξ.2; exact ⟨⟨ξ', h2⟩, h1⟩)
                (Classical.choose ex, Classical.choose (Classical.choose_spec ex)) := by
              rw [hrec_eq]
              dsimp only [recStep]
              rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hlim),
                  dite_eq_left_of_eq_true (eq_true hvalid)]
            have hspec := Classical.choose_spec (Classical.choose_spec (hlimit ζ
              (fun ξ => (recSeq ξ.1).1) hvalid.1 hvalid.2.1 hvalid.2.2
              (fun ξ => by obtain ⟨ξ', h1, h2⟩ := hlim ξ.1 ξ.2; exact ⟨⟨ξ', h2⟩, h1⟩)))
            have hGeq : G ζ = Classical.choose (hlimit ζ (fun ξ => (recSeq ξ.1).1)
              hvalid.1 hvalid.2.1 hvalid.2.2
              (fun ξ => by obtain ⟨ξ', h1, h2⟩ := hlim ξ.1 ξ.2; exact ⟨⟨ξ', h2⟩, h1⟩)) :=
              congrArg Prod.fst hrec
            have hAeq : A ζ = Classical.choose (Classical.choose_spec (hlimit ζ
              (fun ξ => (recSeq ξ.1).1) hvalid.1 hvalid.2.1 hvalid.2.2
              (fun ξ => by obtain ⟨ξ', h1, h2⟩ := hlim ξ.1 ξ.2; exact ⟨⟨ξ', h2⟩, h1⟩))) :=
              congrArg Prod.snd hrec
            refine ⟨hGeq ▸ hspec.1, fun ξ hξ => hGeq ▸ hspec.2.1 ⟨ξ, hξ⟩, fun _ α hα => ?_⟩
            rw [hGeq]
            exact hspec.2.2 α (hAeq ▸ hα)
          · let ξ := Classical.choose (hexPred ζ hlim)
            have hξ : ξ < ζ := (Classical.choose_spec (hexPred ζ hlim)).1
            have hmax : ∀ ξ' : OrdType ℵ₁, ξ' < ζ → ξ' ≤ ξ :=
              (Classical.choose_spec (hexPred ζ hlim)).2
            have hub : ∀ α, leFin (liftK (f α)) (recSeq ξ).1 := (ih ξ hξ).1
            have hGeq : G ζ = Classical.choose (hstep_dec (recSeq ξ).1 hub) := by
              change (recSeq ζ).1 = _
              rw [hrec_eq]
              dsimp only [recStep]
              rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlim),
                  dite_eq_left_of_eq_true (eq_true hub)]
            have hspec := Classical.choose_spec (hstep_dec (recSeq ξ).1 hub)
            refine ⟨hGeq ▸ hspec.1, ?_, fun ⟨_, hlim'⟩ => (hlim hlim').elim⟩
            intro ξ' hξ'
            rcases eq_or_lt_of_le (hmax ξ' hξ') with rfl | hlt
            · exact hGeq ▸ hspec.2
            · exact lneqFin_of_le_lneq (hGeq ▸ hspec.2.1) ((ih ξ hξ).2.1 ξ' hlt)
    have hω1_lt_θ : ℵ₁ < θ := by
      have h1 : (ℵ₁ : Cardinal.{0}) ≤ Cardinal.continuum.{0} := by
        rw [← Cardinal.succ_aleph0]
        exact Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
      exact lt_of_le_of_lt h1 hcont
    obtain ⟨αs, hαs⟩ := exists_ge_of_lt_regular hθ (by rw [mk_ordType]; exact hω1_lt_θ) A
    have hex_lim_gt : ∀ ζ : OrdType ℵ₁,
        ∃ η : OrdType ℵ₁, ζ < η ∧ η ≠ ordZero hω1 ∧
          ∀ ξ : OrdType ℵ₁, ξ < η → ∃ ξ' : OrdType ℵ₁, ξ < ξ' ∧ ξ' < η := by
      intro ζ
      let seq : ℕ → OrdType ℵ₁ := fun k => (ordSucc hω1)^[k + 1] ζ
      have hseq_mono : StrictMono seq := by
        refine strictMono_nat_of_lt_succ fun k => ?_
        simp only [seq, Function.iterate_succ_apply']
        exact lt_ordSucc hω1 _
      have hbd : ⨆ k : ℕ, ordVal (seq k) < (ℵ₁ : Cardinal.{0}).ord := by
        have hcof : #ℕ < (ℵ₁ : Cardinal.{0}).ord.cof := by
          rw [hω1.cof_ord, Cardinal.mk_denumerable]
          exact Cardinal.aleph0_lt_aleph_one
        exact Ordinal.iSup_lt_of_lt_cof hcof (fun k => ordVal_lt (seq k))
      let η : OrdType ℵ₁ := ofOrd (⨆ k : ℕ, ordVal (seq k)) hbd
      have hbdd : BddAbove (Set.range fun k => ordVal (seq k)) := Ordinal.bddAbove_of_small
      have hζ_lt : ζ < η := by
        rw [← ordVal_lt_iff, ordVal_ofOrd]
        exact lt_of_lt_of_le (ordVal_lt_iff.mpr (lt_ordSucc hω1 ζ)) (le_ciSup hbdd 0)
      refine ⟨η, hζ_lt, ?_, ?_⟩
      · intro heq
        exact not_lt_of_ge (ordZero_le hω1 ζ) (heq ▸ hζ_lt)
      · intro ξ hξ
        rw [← ordVal_lt_iff, ordVal_ofOrd] at hξ
        have hne : (Set.range fun k => ordVal (seq k)).Nonempty := ⟨_, 0, rfl⟩
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff hbdd hne).mp hξ
        have hk' : ξ < seq k := ordVal_lt_iff.mp hk
        have hlt_η : seq k < η := by
          rw [← ordVal_lt_iff, ordVal_ofOrd]
          exact lt_of_lt_of_le (ordVal_lt_iff.mpr (hseq_mono (Nat.lt_succ_self k)))
            (le_ciSup hbdd (k + 1))
        exact ⟨seq k, hk', hlt_η⟩
    let Hlim : OrdType ℵ₁ → TopProdK := fun ζ n =>
      factorInf {y : Factor (kap0 n) |
        (∃ ξ : {x : OrdType ℵ₁ // x < ζ}, G ξ.1 n = y) ∧ liftK (f αs) n ≤ y}
    have hH_anti : ∀ n (ζ₁ ζ₂ : OrdType ℵ₁), ζ₁ ≤ ζ₂ → Hlim ζ₂ n ≤ Hlim ζ₁ n := by
      intro n ζ₁ ζ₂ hle
      by_cases hne : {y : Factor (kap0 n) |
          (∃ ξ : {x : OrdType ℵ₁ // x < ζ₁}, G ξ.1 n = y) ∧ liftK (f αs) n ≤ y}.Nonempty
      · have hm := factorInf_mem hne
        apply factorInf_le
        refine ⟨?_, hm.2⟩
        obtain ⟨⟨ξ, hξ⟩, heq⟩ := hm.1
        exact ⟨⟨ξ, lt_of_lt_of_le hξ hle⟩, heq⟩
      · have h1 : Hlim ζ₁ n = ⊤ := by
          dsimp only [Hlim, factorInf]
          exact dite_eq_right_iff.mpr fun h => (hne h).elim
        rw [h1]; exact le_top
    have hstab_n : ∀ n : ℕ, ∃ ζn : OrdType ℵ₁, ∀ ζ : OrdType ℵ₁, ζn ≤ ζ → Hlim ζ n = Hlim ζn n := by
      intro n
      let R : Set (Factor (kap0 n)) := Set.range (fun ζ => Hlim ζ n)
      have hne : R.Nonempty := ⟨Hlim (ordZero hω1) n, ordZero hω1, rfl⟩
      obtain ⟨ζn, hζn⟩ := factorInf_mem hne
      have hζn' : Hlim ζn n = factorInf R := hζn
      refine ⟨ζn, fun ζ hle => le_antisymm (hH_anti n ζn ζ hle) ?_⟩
      rw [hζn']
      exact factorInf_le ⟨ζ, rfl⟩
    choose ζn hζn using hstab_n
    obtain ⟨ζb, hζb⟩ := exists_ge_of_lt_regular hω1
      (by rw [Cardinal.mk_denumerable]; exact Cardinal.aleph0_lt_aleph_one) ζn
    obtain ⟨η₁, hη₁_gt, hη₁_ne, hη₁_lim⟩ := hex_lim_gt ζb
    obtain ⟨η₂, hη₂_gt, hη₂_ne, hη₂_lim⟩ := hex_lim_gt η₁
    have hHeq : Hlim η₂ = Hlim η₁ := by
      funext n
      rw [hζn n η₂ ((hζb n).trans (hη₁_gt.trans hη₂_gt).le),
          hζn n η₁ ((hζb n).trans hη₁_gt.le)]
    have h1 := (hinv η₁).2.2 ⟨hη₁_ne, hη₁_lim⟩ αs (hαs η₁)
    have h2 := (hinv η₂).2.2 ⟨hη₂_ne, hη₂_lim⟩ αs (hαs η₂)
    have hGeq : eqFin (G η₂) (G η₁) := by
      have h1' : eqFin (Hlim η₁) (G η₁) := h1
      have h2' : eqFin (Hlim η₂) (G η₂) := h2
      rw [hHeq] at h2'
      exact (h2'.and h1').mono fun n ⟨a, b⟩ => a.symm.trans b
    exact (hinv η₂).2.1 η₁ hη₂_gt |>.2 (eqFin_iff.mp hGeq).2
  obtain ⟨g, hg_ub, hg_lub⟩ := hlub
  refine ⟨g, hg_ub, ?_⟩
  intro g' hlt
  let B : OrdType θ → Set ℕ := fun α => {n : ℕ | g' n < liftK (f α) n}
  have hcard_set : #(Set ℕ) < θ := by
    rw [Cardinal.mk_set, Cardinal.mk_denumerable, Cardinal.two_power_aleph0]
    exact hcont
  have hcard_dom : #(OrdType θ) = θ := mk_ordType θ
  obtain ⟨Bstar, hBstar⟩ := Cardinal.infinite_pigeonhole B
    (by rw [hcard_dom]; exact hθ.aleph0_le)
    (by rw [hcard_dom, hθ.cof_ord]; exact hcard_set)
  have hfib : #(B ⁻¹' {Bstar}) = θ := by rwa [hcard_dom] at hBstar
  obtain ⟨α₀, hα₀, _⟩ := exists_cofinal_of_card_eq hfib (ordZero hθ)
  have hB_stab : ∀ α, α₀ ≤ α → ∀ᶠ n in Filter.cofinite, n ∈ B α ↔ n ∈ Bstar := by
    intro α hα
    obtain ⟨α₁, hα₁, hαle⟩ := exists_cofinal_of_card_eq hfib α
    have h0 : B α₀ = Bstar := hα₀
    have h1 : B α₁ = Bstar := hα₁
    exact ((hf_le α₀ α hα).and (hf_le α α₁ hαle)).mono fun n ⟨h0a, ha1⟩ => by
      constructor
      · intro hn; rw [← h1]; exact lt_of_lt_of_le hn ha1
      · intro hn; rw [← h0] at hn; exact lt_of_lt_of_le hn h0a
  by_cases hfin : Bstarᶜ.Finite
  · refine ⟨α₀, ?_⟩
    have hcof : ∀ᶠ n in Filter.cofinite, n ∈ Bstar := Filter.mem_cofinite.mpr hfin
    exact hcof.mono fun n hn => by
      have h0 : B α₀ = Bstar := hα₀
      rw [← h0] at hn
      exact hn
  · let g'' : TopProdK := fun n => if n ∈ Bstar then g n else g' n
    have hg''_ub : ∀ α, leFin (liftK (f α)) g'' := by
      intro α
      obtain ⟨β, hβ⟩ := exists_ge_of_lt_regular hθ hbool_lt (fun b : Bool => if b then α else α₀)
      have h1 : leFin (liftK (f α)) (liftK (f β)) := hf_le α β (hβ true)
      have h2 : leFin (liftK (f β)) g'' := by
        exact ((hg_ub β).and (hB_stab β (hβ false))).mono fun n ⟨hgb, hbn⟩ => by
          by_cases hmem : n ∈ Bstar
          · simpa [g'', hmem] using hgb
          · simp only [g'', hmem, ↓reduceIte]
            have hnot : n ∉ B β := fun h => hmem (hbn.mp h)
            exact not_lt.mp hnot
      exact leFin_trans h1 h2
    have hle : leFin g g'' := hg_lub g'' hg''_ub
    have hbad : ∀ᶠ n in Filter.cofinite, n ∈ Bstar := by
      exact (hle.and hlt).mono fun n ⟨h1, h2⟩ => by
        by_contra hnot
        simp only [g'', hnot, ↓reduceIte] at h1
        exact not_lt_of_ge h1 h2
    exact (hfin (Filter.mem_cofinite.mp hbad)).elim

/-! Ultrafilter cofinalities, λ-directedness, and scale extraction -/

private abbrev NonPrincU : Type := {D : Ultrafilter ℕ // (D : Filter ℕ) ≤ Filter.cofinite}

private def nonPrincU_default : NonPrincU :=
  ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le Filter.cofinite⟩

private def ltU (D : NonPrincU) (f g : ProdK) : Prop :=
  {n : ℕ | f n < g n} ∈ D.1

private def leU (D : NonPrincU) (f g : ProdK) : Prop :=
  {n : ℕ | f n ≤ g n} ∈ D.1

private lemma ltU_of_ltFin (D : NonPrincU) {f g : ProdK} (h : ltFin (liftK f) (liftK g)) :
    ltU D f g :=
  D.2 (h.mono fun _ hn => WithTop.coe_lt_coe.mp hn)

private lemma ltU_of_le_lt {D : NonPrincU} {f g h : ProdK} (h1 : leU D f g) (h2 : ltU D g h) :
    ltU D f h :=
  Filter.mem_of_superset (Filter.inter_mem h1 h2) fun n ⟨a, b⟩ =>
    show f n < h n from lt_of_le_of_lt a b

private lemma ltU_irrefl (D : NonPrincU) (f : ProdK) : ¬ ltU D f f := by
  intro h
  have : (∅ : Set ℕ) ∈ D.1 := Filter.mem_of_superset h fun n (hn : f n < f n) => (lt_irrefl _ hn).elim
  exact D.1.empty_notMem this

private lemma leU_of_not_ltU (D : NonPrincU) {f g : ProdK} (h : ¬ ltU D f g) : leU D g f := by
  have hc : {n : ℕ | f n < g n}ᶜ ∈ D.1 := Ultrafilter.compl_mem_iff_notMem.mpr h
  exact Filter.mem_of_superset hc fun n (hn : ¬ f n < g n) => show g n ≤ f n from not_lt.mp hn

private def IsCofinalU (D : NonPrincU) (S : Set ProdK) : Prop :=
  ∀ f : ProdK, ∃ g ∈ S, ltU D f g

private def cofU (D : NonPrincU) : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ S : Set ProdK, #S = c ∧ IsCofinalU D S}

private lemma cofU_mem (D : NonPrincU) :
    ∃ S : Set ProdK, #S = cofU D ∧ IsCofinalU D S := by
  have hne : {c : Cardinal.{0} | ∃ S : Set ProdK, #S = c ∧ IsCofinalU D S}.Nonempty :=
    ⟨#ProdK, Set.univ, by simp, fun f =>
      ⟨fun n => ordSucc (kap0_regular n) (f n), mem_univ _,
       ltU_of_ltFin D (Eventually.of_forall fun n => WithTop.coe_lt_coe.mpr (lt_ordSucc _ _))⟩⟩
  exact csInf_mem hne

private lemma cofU_le_of_cofinal {D : NonPrincU} {S : Set ProdK} (hS : IsCofinalU D S) :
    cofU D ≤ #S :=
  csInf_le (OrderBot.bddBelow _) ⟨S, rfl, hS⟩

private lemma exists_bound_of_lt_mu0 {F : Set ProdK} (hF : #F < mu0) :
    ∃ g : ProdK, ∀ f ∈ F, ltFin (liftK f) (liftK g) := by
  have hex : ∃ k : ℕ, #F < kap0 k := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (ciSup_le h) hF
  obtain ⟨k, hk⟩ := hex
  have hg : ∀ n : ℕ, ∃ b : OrdType (kap0 n), k ≤ n → ∀ f : F, f.1 n < b := by
    intro n
    by_cases hn : k ≤ n
    · have hlt : #F < kap0 n := lt_of_lt_of_le hk (kap0_strictMono.monotone hn)
      obtain ⟨b, hb⟩ := exists_gt_of_lt_regular (kap0_regular n) hlt (fun f : F => f.1 n)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨ordZero (kap0_regular n), fun h => (hn h).elim⟩
  choose g hg using hg
  refine ⟨g, fun f hf => ?_⟩
  rw [ltFin, Filter.eventually_cofinite]
  apply (Set.finite_lt_nat k).subset
  intro n hn
  by_contra hge
  have hkn : k ≤ n := not_lt.mp hge
  exact hn (WithTop.coe_lt_coe.mpr (hg n hkn ⟨f, hf⟩))

private lemma mu0_le_cofU (D : NonPrincU) : mu0 ≤ cofU D := by
  obtain ⟨S, hScard, hScof⟩ := cofU_mem D
  by_contra hlt
  have hSlt : #S < mu0 := hScard.symm ▸ not_le.mp hlt
  obtain ⟨g, hg⟩ := exists_bound_of_lt_mu0 hSlt
  obtain ⟨f, hfS, hgf⟩ := hScof g
  have hfg : ltU D f g := ltU_of_ltFin D (hg f hfS)
  exact ltU_irrefl D g (ltU_of_le_lt (Filter.mem_of_superset hgf fun n (h : g n < f n) => show g n ≤ f n from h.le) hfg)

private lemma cofU_isRegular (D : NonPrincU) : (cofU D).IsRegular := by
  have hinf : ℵ₀ ≤ cofU D := aleph0_lt_mu0.le.trans (mu0_le_cofU D)
  refine ⟨hinf, ?_⟩
  by_contra hlt
  have hcof : (cofU D).ord.cof < cofU D := not_le.mp hlt
  obtain ⟨S, hScard, hScof⟩ := cofU_mem D
  let e : OrdType (cofU D) ≃ S := (Cardinal.eq.mp ((mk_ordType (cofU D)).trans hScard.symm)).some
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq (OrdType (cofU D))
  rw [Ordinal.cof_toType] at hC_card
  have hslice_bound : ∀ γ : C, ∃ b : ProdK, ∀ x : OrdType (cofU D), x ≤ γ.1 → leU D (e x).1 b := by
    intro γ
    let T : Set ProdK := (fun x => (e x).1) '' {x : OrdType (cofU D) | x ≤ γ.1}
    have hTlt : #T < cofU D := by
      have h1 : #T ≤ #{x : OrdType (cofU D) // x ≤ γ.1} := Cardinal.mk_image_le
      have h2 : #{x : OrdType (cofU D) // x ≤ γ.1} ≤ #{x : OrdType (cofU D) // x < γ.1} + 1 := by
        have hsub : {x : OrdType (cofU D) | x ≤ γ.1} ⊆ {x : OrdType (cofU D) | x < γ.1} ∪ {γ.1} :=
          fun x (hx : x ≤ γ.1) => lt_or_eq_of_le hx
        calc #{x : OrdType (cofU D) // x ≤ γ.1}
            ≤ #({x : OrdType (cofU D) | x < γ.1} ∪ {γ.1} : Set (OrdType (cofU D))) :=
              Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #({x : OrdType (cofU D) | x < γ.1} : Set (OrdType (cofU D))) +
              #({γ.1} : Set (OrdType (cofU D))) :=
              Cardinal.mk_union_le _ _
          _ = #{x : OrdType (cofU D) // x < γ.1} + 1 := by
              rw [Cardinal.mk_singleton]; rfl
      have h3 : #{x : OrdType (cofU D) // x < γ.1} + 1 < cofU D :=
        Cardinal.add_lt_of_lt hinf (card_Iio_ordType γ.1)
          (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinf)
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hnotcof : ¬ IsCofinalU D T := fun hc => not_lt_of_ge (cofU_le_of_cofinal hc) hTlt
    unfold IsCofinalU at hnotcof
    push Not at hnotcof
    obtain ⟨b, hb⟩ := hnotcof
    exact ⟨b, fun x hx => leU_of_not_ltU D (hb (e x).1 ⟨x, hx, rfl⟩)⟩
  choose b hb using hslice_bound
  have hBrange_lt : #(Set.range b) < cofU D := by
    calc #(Set.range b) ≤ #C := Cardinal.mk_range_le
      _ = (cofU D).ord.cof := hC_card
      _ < cofU D := hcof
  have hBnotcof : ¬ IsCofinalU D (Set.range b) :=
    fun hc => not_lt_of_ge (cofU_le_of_cofinal hc) hBrange_lt
  unfold IsCofinalU at hBnotcof
  push Not at hBnotcof
  obtain ⟨bstar, hbstar⟩ := hBnotcof
  let btop : ProdK := fun n => ordSucc (kap0_regular n) (bstar n)
  obtain ⟨g, hgS, hlt_g⟩ := hScof btop
  let x := e.symm ⟨g, hgS⟩
  obtain ⟨γ, hγC, hxγ⟩ := hC_cof x
  have h1 : leU D g (b ⟨γ, hγC⟩) := by
    have heq : (e x).1 = g := congrArg Subtype.val (e.apply_symm_apply ⟨g, hgS⟩)
    rw [← heq]
    exact hb ⟨γ, hγC⟩ x hxγ
  have h2 : leU D (b ⟨γ, hγC⟩) bstar := leU_of_not_ltU D (hbstar _ ⟨⟨γ, hγC⟩, rfl⟩)
  have h3 : ltU D bstar btop :=
    ltU_of_ltFin D (Eventually.of_forall fun n => WithTop.coe_lt_coe.mpr (lt_ordSucc _ _))
  have h4 : leU D g bstar :=
    Filter.mem_of_superset (Filter.inter_mem h1 h2) fun n ⟨(p : g n ≤ b ⟨γ, hγC⟩ n), (q : b ⟨γ, hγC⟩ n ≤ bstar n)⟩ =>
      show g n ≤ bstar n from p.trans q
  have h5 : ltU D g btop := ltU_of_le_lt h4 h3
  exact ltU_irrefl D btop (ltU_of_le_lt (Filter.mem_of_superset hlt_g fun n (h : btop n < g n) => show btop n ≤ g n from h.le) h5)

private lemma mu0_lt_cofU (D : NonPrincU) : mu0 < cofU D :=
  lt_of_le_of_ne (mu0_le_cofU D) fun heq => mu0_not_isRegular (heq ▸ cofU_isRegular D)

private def lam0 : Cardinal.{0} := sInf (Set.range cofU)

private lemma lam0_mem : ∃ D : NonPrincU, cofU D = lam0 :=
  csInf_mem (s := Set.range cofU) ⟨cofU nonPrincU_default, nonPrincU_default, rfl⟩

private lemma lam0_le (D : NonPrincU) : lam0 ≤ cofU D :=
  csInf_le (OrderBot.bddBelow _) ⟨D, rfl⟩

private lemma lam0_isRegular : lam0.IsRegular := by
  obtain ⟨D, hD⟩ := lam0_mem
  exact hD ▸ cofU_isRegular D

private lemma mu0_lt_lam0 : mu0 < lam0 := by
  obtain ⟨D, hD⟩ := lam0_mem
  exact hD ▸ mu0_lt_cofU D

private lemma continuum_lt_lam0 : Cardinal.continuum.{0} < lam0 :=
  continuum_lt_mu0.trans mu0_lt_lam0

private lemma exists_ultra_of_infinite {B : Set ℕ} (hB : B.Infinite) :
    ∃ D : NonPrincU, B ∈ D.1 := by
  let F : Filter ℕ := Filter.cofinite ⊓ Filter.principal B
  have hne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    have hUc : Uᶜ.Finite := Filter.mem_cofinite.mp hU
    have hdiff : (B \ Uᶜ).Infinite := hB.sdiff hUc
    obtain ⟨n, hnB, hnU⟩ := hdiff.nonempty
    exact ⟨n, not_not.mp hnU, hnB⟩
  refine ⟨⟨Ultrafilter.of F, le_trans (Ultrafilter.of_le F) inf_le_left⟩, ?_⟩
  exact Ultrafilter.of_le F (Filter.mem_inf_of_right (Filter.mem_principal_self B))

private lemma build_increasing_dom {θ : Cardinal.{0}} (hinf : ℵ₀ ≤ θ)
    (hstep : ∀ S : Set ProdK, #S < θ → ∃ g : ProdK, ∀ f ∈ S, ltFin (liftK f) (liftK g))
    (enum : OrdType θ → ProdK) :
    ∃ seq : OrdType θ → ProdK,
      (∀ α, ltFin (liftK (enum α)) (liftK (seq α))) ∧
      (∀ α β, α < β → ltFin (liftK (seq α)) (liftK (seq β))) := by
  have hcard : ∀ (α : OrdType θ) (prev : {x : OrdType θ // x < α} → ProdK),
      #(({enum α} ∪ Set.range prev : Set ProdK)) < θ := by
    intro α prev
    have h1 : #(({enum α} ∪ Set.range prev : Set ProdK)) ≤ 1 + #{x : OrdType θ // x < α} := by
      calc #(({enum α} ∪ Set.range prev : Set ProdK))
          ≤ #({enum α} : Set ProdK) + #(Set.range prev) := Cardinal.mk_union_le _ _
        _ ≤ 1 + #{x : OrdType θ // x < α} := by
            gcongr
            · simp
            · exact Cardinal.mk_range_le
    exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt hinf
      (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinf) (card_Iio_ordType α))
  let chooseNext (α : OrdType θ) (prev : {x : OrdType θ // x < α} → ProdK) : ProdK :=
    Classical.choose (hstep ({enum α} ∪ Set.range prev) (hcard α prev))
  have hchoose_spec (α : OrdType θ) (prev : {x : OrdType θ // x < α} → ProdK) :
      ∀ f ∈ ({enum α} ∪ Set.range prev), ltFin (liftK f) (liftK (chooseNext α prev)) :=
    Classical.choose_spec (hstep ({enum α} ∪ Set.range prev) (hcard α prev))
  let seq : OrdType θ → ProdK :=
    WellFounded.fix wellFounded_lt fun α recf =>
      chooseNext α (fun β => recf β.1 β.2)
  have hseq_eq : ∀ α : OrdType θ, seq α = chooseNext α (fun β => seq β.1) := by
    intro α
    change WellFounded.fix _ _ α = _
    rw [WellFounded.fix_eq]
  refine ⟨seq, ?_, ?_⟩
  · intro α
    rw [hseq_eq α]
    exact hchoose_spec α (fun β => seq β.1) (enum α) (Or.inl rfl)
  · intro α β hαβ
    rw [hseq_eq β]
    exact hchoose_spec β (fun γ => seq γ.1) (seq α) (Or.inr ⟨⟨α, hαβ⟩, rfl⟩)

private lemma directed_ltFin :
    ∀ θ : Cardinal.{0}, θ < lam0 → ∀ F : Set ProdK, #F ≤ θ →
      ∃ g : ProdK, ∀ f ∈ F, ltFin (liftK f) (liftK g) := by
  intro θ
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    intro hθ_lt F hFcard
    by_cases hFne : F.Nonempty
    · by_cases hlt_mu : θ < mu0
      · exact exists_bound_of_lt_mu0 (lt_of_le_of_lt hFcard hlt_mu)
      · have hmu_le : mu0 ≤ θ := not_lt.mp hlt_mu
        have hinf : ℵ₀ ≤ θ := aleph0_lt_mu0.le.trans hmu_le
        have hsurj : ∃ enum : OrdType θ → ProdK, ∀ f ∈ F, ∃ α, enum α = f := by
          have hle : #F ≤ #(OrdType θ) := by rwa [mk_ordType]
          obtain ⟨ι⟩ := (Cardinal.le_def F (OrdType θ)).mp hle
          let enum : OrdType θ → ProdK := fun α =>
            if h : ∃ y : F, ι y = α then (Classical.choose h).1 else hFne.some
          refine ⟨enum, fun f hf => ⟨ι ⟨f, hf⟩, ?_⟩⟩
          have hex : ∃ y : F, ι y = ι ⟨f, hf⟩ := ⟨⟨f, hf⟩, rfl⟩
          simp only [enum, hex, ↓reduceDIte]
          exact congrArg Subtype.val (ι.injective (Classical.choose_spec hex))
        obtain ⟨enum, henum⟩ := hsurj
        obtain ⟨seq, hseq_dom, hseq_inc⟩ := build_increasing_dom hinf
          (fun S hS => ih #S hS (hS.trans hθ_lt) S le_rfl) enum
        by_cases hreg : θ.IsRegular
        · have hmu_lt : mu0 < θ := lt_of_le_of_ne hmu_le fun heq => mu0_not_isRegular (heq ▸ hreg)
          have hcont_lt : Cardinal.continuum.{0} < θ := continuum_lt_mu0.trans hmu_lt
          obtain ⟨g, hg_ub, hg_eub⟩ := exists_eub_cofinite hreg hcont_lt seq hseq_inc
          let B : Set ℕ := {n : ℕ | g n = ⊤}
          have hBfin : B.Finite := by
            by_contra hBinf
            obtain ⟨D, hBD⟩ := exists_ultra_of_infinite hBinf
            have hcofD : IsCofinalU D (Set.range seq) := by
              intro u
              let u' : TopProdK := fun n =>
                if n ∈ B then (u n : Factor (kap0 n)) else (ordZero (kap0_regular n) : Factor (kap0 n))
              have h0lt : ∀ᶠ n in Filter.cofinite, (ordZero (kap0_regular n) : Factor (kap0 n)) < g n := by
                have h1 : ltFin (liftK (seq (ordZero hreg))) (liftK (seq (ordSucc hreg (ordZero hreg)))) :=
                  hseq_inc _ _ (lt_ordSucc hreg _)
                have h2 : leFin (liftK (seq (ordSucc hreg (ordZero hreg)))) g := hg_ub _
                exact (ltFin_of_lt_le h1 h2).mono fun n hn =>
                  lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ordZero_le (kap0_regular n) _)) hn
              have hu'_lt : ltFin u' g := by
                exact h0lt.mono fun n hn => by
                  by_cases hnB : n ∈ B
                  · simp only [u', hnB, ↓reduceIte]
                    rw [hnB]
                    exact WithTop.coe_lt_top _
                  · simpa only [u', hnB, ↓reduceIte] using hn
              obtain ⟨α, hα⟩ := hg_eub u' hu'_lt
              refine ⟨seq α, ⟨α, rfl⟩, ?_⟩
              have hmem1 : {n : ℕ | u' n < liftK (seq α) n} ∈ D.1 := D.2 hα
              exact Filter.mem_of_superset (Filter.inter_mem hBD hmem1) fun n ⟨hnB, hnlt⟩ => by
                simp only [mem_ofPred_eq, u', hnB, ↓reduceIte, liftK, WithTop.coe_lt_coe] at hnlt ⊢
                exact hnlt
            have hle_θ : cofU D ≤ θ := by
              calc cofU D ≤ #(Set.range seq) := cofU_le_of_cofinal hcofD
                _ ≤ #(OrdType θ) := Cardinal.mk_range_le
                _ = θ := mk_ordType θ
            exact not_lt_of_ge ((lam0_le D).trans hle_θ) hθ_lt
          let g0 : ProdK := fun n =>
            WithTop.recTopCoe (ordZero (kap0_regular n)) (fun a => ordSucc (kap0_regular n) a) (g n)
          refine ⟨g0, fun f hf => ?_⟩
          obtain ⟨α, rfl⟩ := henum f hf
          have h1 : ltFin (liftK (enum α)) g := ltFin_of_lt_le (hseq_dom α) (hg_ub α)
          have hnotB : ∀ᶠ n in Filter.cofinite, n ∉ B := by
            rw [Filter.eventually_cofinite]
            simpa using hBfin
          exact (h1.and hnotB).mono fun n ⟨h1n, hnB⟩ => by
            cases hgn : g n using WithTop.recTopCoe with
            | top => exact (hnB hgn).elim
            | coe a =>
              simp only [liftK, g0, hgn, WithTop.recTopCoe_coe, WithTop.coe_lt_coe] at h1n ⊢
              exact h1n.trans (lt_ordSucc (kap0_regular n) a)
        · have hcof_lt : θ.ord.cof < θ := by
            by_contra hge
            exact hreg ⟨hinf, not_lt.mp hge⟩
          obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq (OrdType θ)
          rw [Ordinal.cof_toType] at hC_card
          let S : Set ProdK := seq '' C
          have hSlt : #S < θ := (Cardinal.mk_image_le).trans_lt (hC_card.symm ▸ hcof_lt)
          obtain ⟨g, hg⟩ := ih #S hSlt (hSlt.trans hθ_lt) S le_rfl
          refine ⟨g, fun f hf => ?_⟩
          obtain ⟨α, rfl⟩ := henum f hf
          obtain ⟨γ, hγC, hαγ⟩ := hC_cof α
          have h1 : ltFin (liftK (enum α)) (liftK (seq γ)) := by
            rcases eq_or_lt_of_le hαγ with rfl | hlt
            · exact hseq_dom α
            · exact ltFin_of_lt_le (hseq_dom α) (ltFin_le (hseq_inc α γ hlt))
          exact ltFin_of_lt_le h1 (ltFin_le (hg (seq γ) ⟨γ, hγC, rfl⟩))
    · refine ⟨fun n => ordZero (kap0_regular n), fun f hf => (hFne ⟨f, hf⟩).elim⟩

private def transportFactor {m n : ℕ} (h : m = n) (x : Factor (kap0 m)) : Factor (kap0 n) :=
  h ▸ x

private lemma transportFactor_lt_top {m n : ℕ} (h : m = n) (a : OrdType (kap0 m)) :
    transportFactor h (a : Factor (kap0 m)) < ⊤ := by
  subst h
  exact WithTop.coe_lt_top a

private structure ScaleData where
  κ : ℕ → Cardinal.{0}
  lam : Cardinal.{0}
  f : OrdType lam → (∀ n : ℕ, OrdType (κ n))
  κ_reg : ∀ n, (κ n).IsRegular
  κ_uncountable : ∀ n, ℵ₀ < κ n
  κ_strictMono : StrictMono κ
  lam_reg : lam.IsRegular
  sup_lt_lam : (⨆ n : ℕ, κ n) < lam
  f_strictMono : ∀ α β, α < β → ∀ᶠ n in Filter.cofinite, f α n < f β n
  f_cofinal : ∀ g : (∀ n : ℕ, OrdType (κ n)), ∃ α, ∀ᶠ n in Filter.cofinite, g n < f α n

private lemma exists_scale : Nonempty ScaleData := by
  obtain ⟨D0, hD0⟩ := lam0_mem
  obtain ⟨S0, hS0_card, hS0_cof⟩ := cofU_mem D0
  rw [hD0] at hS0_card
  let e : OrdType lam0 ≃ S0 := (Cardinal.eq.mp ((mk_ordType lam0).trans hS0_card.symm)).some
  let u : OrdType lam0 → ProdK := fun α => (e α).1
  obtain ⟨h, hh_dom, hh_inc⟩ := build_increasing_dom lam0_isRegular.aleph0_le
    (fun S hS => directed_ltFin #S hS S le_rfl) u
  obtain ⟨g, hg_ub, hg_eub⟩ := exists_eub_cofinite lam0_isRegular continuum_lt_lam0 h hh_inc
  let B : Set ℕ := {n : ℕ | g n = ⊤}
  have hBD0 : B ∈ D0.1 := by
    by_contra hnot
    have hcompl : Bᶜ ∈ D0.1 := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    let w : ProdK := fun n =>
      WithTop.recTopCoe (ordZero (kap0_regular n)) id (g n)
    obtain ⟨s, hsS0, hws⟩ := hS0_cof w
    let α := e.symm ⟨s, hsS0⟩
    have huα : u α = s := congrArg Subtype.val (e.apply_symm_apply ⟨s, hsS0⟩)
    have h1 : ltU D0 w (u α) := huα.symm ▸ hws
    have h2 : ltU D0 (u α) (h α) := ltU_of_ltFin D0 (hh_dom α)
    have h3 : {n : ℕ | liftK (h α) n ≤ g n} ∈ D0.1 := D0.2 (hg_ub α)
    have hbad : (∅ : Set ℕ) ∈ D0.1 := by
      refine Filter.mem_of_superset
        (Filter.inter_mem (Filter.inter_mem hcompl h3) (Filter.inter_mem h1 h2)) ?_
      intro n ⟨⟨hnB, hle⟩, ⟨h1n, h2n⟩⟩
      cases hgn : g n using WithTop.recTopCoe with
      | top => exact hnB hgn
      | coe a =>
        simp only [mem_ofPred_eq, w, hgn, WithTop.recTopCoe_coe, id_eq] at h1n
        simp only [mem_ofPred_eq, liftK, hgn, WithTop.coe_le_coe] at hle
        exact (lt_irrefl a ((h1n.trans h2n).trans_le hle)).elim
    exact D0.1.empty_notMem hbad
  have hBinf : B.Infinite := by
    intro hfin
    have hcompl : Bᶜ ∈ D0.1 := D0.2 (Filter.mem_cofinite.mpr (by simpa using hfin))
    have hemp : (∅ : Set ℕ) ∈ D0.1 :=
      Filter.mem_of_superset (Filter.inter_mem hBD0 hcompl) fun _ ⟨a, b⟩ => b a
    exact D0.1.empty_notMem hemp
  let emb : ℕ → ℕ := Nat.nth (· ∈ B)
  have hemb_mem : ∀ k : ℕ, emb k ∈ B := fun k => Nat.nth_mem_of_infinite hBinf k
  have hemb_strict : StrictMono emb := Nat.nth_strictMono hBinf
  have h0lt : ∀ᶠ n in Filter.cofinite, (ordZero (kap0_regular n) : Factor (kap0 n)) < g n := by
    have h1 : ltFin (liftK (h (ordZero lam0_isRegular)))
        (liftK (h (ordSucc lam0_isRegular (ordZero lam0_isRegular)))) :=
      hh_inc _ _ (lt_ordSucc lam0_isRegular _)
    have h2 : leFin (liftK (h (ordSucc lam0_isRegular (ordZero lam0_isRegular)))) g := hg_ub _
    exact (ltFin_of_lt_le h1 h2).mono fun n hn =>
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ordZero_le (kap0_regular n) _)) hn
  refine ⟨{
    κ := fun k => kap0 (emb k)
    lam := lam0
    f := fun α k => h α (emb k)
    κ_reg := fun k => kap0_regular (emb k)
    κ_uncountable := fun k => aleph0_lt_kap0 (emb k)
    κ_strictMono := kap0_strictMono.comp hemb_strict
    lam_reg := lam0_isRegular
    sup_lt_lam := by
      have hle : (⨆ k : ℕ, kap0 (emb k)) ≤ mu0 := ciSup_le fun k => kap0_le_mu0 (emb k)
      exact lt_of_le_of_lt hle mu0_lt_lam0
    f_strictMono := fun α β hαβ => by
      have hlt : ∀ᶠ n in Filter.cofinite, liftK (h α) n < liftK (h β) n := hh_inc α β hαβ
      rw [Filter.eventually_cofinite] at hlt ⊢
      have hsub : {k : ℕ | ¬ h α (emb k) < h β (emb k)} ⊆
          emb ⁻¹' {n : ℕ | ¬ liftK (h α) n < liftK (h β) n} := by
        intro k hk
        simpa [liftK, WithTop.coe_lt_coe] using hk
      exact (hlt.preimage hemb_strict.injective.injOn).subset hsub
    f_cofinal := fun v => by
      let v' : TopProdK := fun n =>
        if hn : ∃ k : ℕ, emb k = n then
          transportFactor (Classical.choose_spec hn) (v (Classical.choose hn) : Factor (kap0 (emb (Classical.choose hn))))
        else (ordZero (kap0_regular n) : Factor (kap0 n))
      have hv'_lt : ltFin v' g := by
        exact h0lt.mono fun n hn => by
          by_cases hex : ∃ k : ℕ, emb k = n
          · simp only [v', hex, ↓reduceDIte]
            have hgn : g n = ⊤ := (Classical.choose_spec hex) ▸ hemb_mem (Classical.choose hex)
            rw [hgn]
            exact transportFactor_lt_top (Classical.choose_spec hex) (v (Classical.choose hex))
          · simpa only [v', hex, ↓reduceDIte] using hn
      obtain ⟨α, hα⟩ := hg_eub v' hv'_lt
      refine ⟨α, ?_⟩
      have hα' : ∀ᶠ n in Filter.cofinite, v' n < liftK (h α) n := hα
      rw [Filter.eventually_cofinite] at hα' ⊢
      have hsub : {k : ℕ | ¬ v k < h α (emb k)} ⊆
          emb ⁻¹' {n : ℕ | ¬ v' n < liftK (h α) n} := by
        intro k hk
        change ¬ v' (emb k) < liftK (h α) (emb k)
        have hex : ∃ j : ℕ, emb j = emb k := ⟨k, rfl⟩
        have hv'k : v' (emb k) = (v k : Factor (kap0 (emb k))) := by
          simp only [v', hex, ↓reduceDIte]
          have hch : Classical.choose hex = k := hemb_strict.injective (Classical.choose_spec hex)
          generalize_proofs hp
          revert hp
          rw [hch]
          intro hp
          rfl
        rw [hv'k]
        simpa [liftK, WithTop.coe_lt_coe] using hk
      exact (hα'.preimage hemb_strict.injective.injOn).subset hsub
  }⟩

/-! ### Section 3: The space X, refined clopen topology, T35, and non-Lindelof -/

private abbrev SpaceK (S : ScaleData) : Type := ∀ n : ℕ, Factor (S.κ n)

private abbrev topK (S : ScaleData) : TopologicalSpace (SpaceK S) :=
  @Pi.topologicalSpace ℕ (fun n => Factor (S.κ n)) (fun n => factorTop (S.κ n))

private lemma compactK (S : ScaleData) : @CompactSpace (SpaceK S) (topK S) :=
  @Pi.compactSpace ℕ (fun n => Factor (S.κ n)) (fun n => factorTop (S.κ n))
    (fun n => factorCompact (S.κ_reg n))

private lemma t2K (S : ScaleData) : @T2Space (SpaceK S) (topK S) := by
  let _ : ∀ n, TopologicalSpace (Factor (S.κ n)) := fun n => factorTop (S.κ n)
  have _ : ∀ n, OrderTopology (Factor (S.κ n)) := fun n => factorOrderTop (S.κ n)
  exact @Pi.t2Space ℕ (fun n => Factor (S.κ n)) (fun n => factorTop (S.κ n)) (fun _ => inferInstance)

private def XSet (S : ScaleData) : Set (SpaceK S) :=
  {x : SpaceK S | {n : ℕ | x n < ⊤}.Infinite}

private abbrev SpaceX (S : ScaleData) : Type := XSet S

private def DSet (S : ScaleData) (β : OrdType S.lam) (n : ℕ) : Set (SpaceK S) :=
  {x : SpaceK S | x n ≤ (S.f β n : Factor (S.κ n))}

private def BSet (S : ScaleData) (β : OrdType S.lam) (m : ℕ) : Set (SpaceK S) :=
  {x : SpaceK S | ∀ n ≥ m, (S.f β n : Factor (S.κ n)) < x n}

private def HSet (S : ScaleData) (β : OrdType S.lam) : Set (SpaceK S) :=
  {x : SpaceK S | {n : ℕ | x n ≤ (S.f β n : Factor (S.κ n))}.Infinite}

private lemma DSet_isClopen_K (S : ScaleData) (β : OrdType S.lam) (n : ℕ) :
    @IsClopen (SpaceK S) (topK S) (DSet S β n) := by
  let _ : ∀ m, TopologicalSpace (Factor (S.κ m)) := fun m => factorTop (S.κ m)
  have hcl : IsClopen (Set.Iic (S.f β n : Factor (S.κ n))) :=
    factor_isClopen_Iic (S.κ_reg n) (S.f β n)
  exact hcl.preimage (continuous_apply n)

private lemma HSet_subset_XSet (S : ScaleData) (β : OrdType S.lam) :
    HSet S β ⊆ XSet S := by
  intro x hx
  exact hx.mono fun n hn => lt_of_le_of_lt hn (WithTop.coe_lt_top (S.f β n))

private lemma HSet_mono (S : ScaleData) {β γ : OrdType S.lam} (h : β ≤ γ) :
    HSet S β ⊆ HSet S γ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Subset.rfl
  · intro x hx
    have hev : ∀ᶠ n in Filter.cofinite, S.f β n < S.f γ n := S.f_strictMono β γ hlt
    have hfin : {n : ℕ | ¬ S.f β n < S.f γ n}.Finite := Filter.eventually_cofinite.mp hev
    refine (hx.sdiff hfin).mono ?_
    rintro n ⟨hnx, hnlt⟩
    exact le_trans hnx (WithTop.coe_le_coe.mpr (not_not.mp hnlt).le)

private lemma lt_of_mem_HSet_of_mem_BSet (S : ScaleData) {β γ : OrdType S.lam} {m : ℕ}
    {x : SpaceK S} (hxH : x ∈ HSet S β) (hxB : x ∈ BSet S γ m) : γ < β := by
  by_contra hle
  have hxHγ : x ∈ HSet S γ := HSet_mono S (not_lt.mp hle) hxH
  have hinf : ({n : ℕ | x n ≤ (S.f γ n : Factor (S.κ n))} \ {n : ℕ | n < m}).Infinite :=
    hxHγ.sdiff (Set.finite_lt_nat m)
  obtain ⟨n, hnx, hnm⟩ := hinf.nonempty
  have hge : m ≤ n := not_lt.mp hnm
  exact not_lt_of_ge hnx (hxB n hge)

private lemma mem_iUnion_HSet (S : ScaleData) (x : SpaceX S) :
    ∃ β : OrdType S.lam, x.1 ∈ HSet S β := by
  let g : ∀ n : ℕ, OrdType (S.κ n) := fun n =>
    WithTop.recTopCoe (ordZero (S.κ_reg n)) id (x.1 n)
  obtain ⟨β, hβ⟩ := S.f_cofinal g
  refine ⟨β, ?_⟩
  have hfin : {n : ℕ | ¬ g n < S.f β n}.Finite := Filter.eventually_cofinite.mp hβ
  refine (x.2.sdiff hfin).mono ?_
  rintro n ⟨hnlt, hng⟩
  cases hxn : x.1 n using WithTop.recTopCoe with
  | top =>
    have hnlt' : x.1 n < ⊤ := hnlt
    exact (lt_irrefl _ (hxn ▸ hnlt')).elim
  | coe a =>
    have hga : g n = a := by simp [g, hxn]
    have hlt : a < S.f β n := hga ▸ (not_not.mp hng)
    show x.1 n ≤ (S.f β n : Factor (S.κ n))
    rw [hxn]
    exact WithTop.coe_le_coe.mpr hlt.le

private structure BasicSpec (S : ScaleData) where
  r : ℕ
  V : ∀ n : Fin r, Set (Factor (S.κ n.1))
  hV : ∀ n : Fin r, @IsClopen (Factor (S.κ n.1)) (factorTop (S.κ n.1)) (V n)
  L : List (OrdType S.lam × ℕ)

private def basicCyl (S : ScaleData) (b : BasicSpec S) : Set (SpaceK S) :=
  {x : SpaceK S | ∀ n : Fin b.r, x n.1 ∈ b.V n}

private lemma basicCyl_isOpen_K (S : ScaleData) (b : BasicSpec S) :
    @IsOpen (SpaceK S) (topK S) (basicCyl S b) := by
  let _ : ∀ m, TopologicalSpace (Factor (S.κ m)) := fun m => factorTop (S.κ m)
  have heq : basicCyl S b = ⋂ n : Fin b.r, (fun x : SpaceK S => x n.1) ⁻¹' b.V n := by
    ext x; simp [basicCyl]
  rw [heq]
  exact isOpen_iInter_of_finite fun n => (b.hV n).isOpen.preimage (continuous_apply n.1)

private def basicSetK (S : ScaleData) (b : BasicSpec S) : Set (SpaceK S) :=
  basicCyl S b ∩ {x : SpaceK S | ∀ p ∈ b.L, x ∈ BSet S p.1 p.2}

private def basicSetX (S : ScaleData) (b : BasicSpec S) : Set (SpaceX S) :=
  Subtype.val ⁻¹' basicSetK S b

private def basisFamily (S : ScaleData) : Set (Set (SpaceX S)) :=
  Set.range (basicSetX S)

private abbrev topX (S : ScaleData) : TopologicalSpace (SpaceX S) :=
  TopologicalSpace.generateFrom (basisFamily S)

private def univBasicSpec (S : ScaleData) : BasicSpec S :=
  { r := 0
    V := fun n => Fin.elim0 n
    hV := fun n => Fin.elim0 n
    L := [] }

private def transportSet {S : ScaleData} {n m : ℕ} (h : n = m)
    (W : Set (Factor (S.κ n))) : Set (Factor (S.κ m)) :=
  h ▸ W

private lemma transportSet_isClopen {S : ScaleData} {n m : ℕ} (h : n = m)
    {W : Set (Factor (S.κ n))} (hW : @IsClopen (Factor (S.κ n)) (factorTop (S.κ n)) W) :
    @IsClopen (Factor (S.κ m)) (factorTop (S.κ m)) (transportSet h W) := by
  subst h; exact hW

private lemma mem_transportSet_iff {S : ScaleData} {n m : ℕ} (h : n = m)
    {W : Set (Factor (S.κ n))} (x : SpaceK S) :
    x m ∈ transportSet h W ↔ x n ∈ W := by
  subst h; rfl

private def coordClopenSpec (S : ScaleData) (n : ℕ) (W : Set (Factor (S.κ n)))
    (hW : @IsClopen (Factor (S.κ n)) (factorTop (S.κ n)) W) : BasicSpec S :=
  { r := n + 1
    V := fun k => if hk : n = k.1 then transportSet hk W else Set.univ
    hV := fun k => by
      by_cases hk : n = k.1
      · simp only [hk, ↓reduceDIte]
        exact transportSet_isClopen hk hW
      · simp only [hk, ↓reduceDIte]
        let _ : TopologicalSpace (Factor (S.κ k.1)) := factorTop (S.κ k.1)
        exact isClopen_univ
    L := [] }

private lemma mem_basicSetX_coordClopenSpec (S : ScaleData) (n : ℕ) (W : Set (Factor (S.κ n)))
    (hW : @IsClopen (Factor (S.κ n)) (factorTop (S.κ n)) W) (x : SpaceX S) :
    x ∈ basicSetX S (coordClopenSpec S n W hW) ↔ x.1 n ∈ W := by
  simp only [basicSetX, basicSetK, basicCyl, coordClopenSpec, mem_preimage, mem_inter_iff,
    mem_ofPred_eq, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · intro h
    have hn := h ⟨n, Nat.lt_succ_self n⟩
    simp only [↓reduceDIte] at hn
    exact (mem_transportSet_iff rfl x.1).mp hn
  · intro hx k
    by_cases hk : n = k.1
    · simp only [hk, ↓reduceDIte]
      exact (mem_transportSet_iff hk x.1).mpr hx
    · simp only [hk, ↓reduceDIte, mem_univ]

private def interBasicSpec (S : ScaleData) (b₁ b₂ : BasicSpec S) : BasicSpec S :=
  { r := max b₁.r b₂.r
    V := fun k =>
      (if h1 : k.1 < b₁.r then b₁.V ⟨k.1, h1⟩ else Set.univ) ∩
      (if h2 : k.1 < b₂.r then b₂.V ⟨k.1, h2⟩ else Set.univ)
    hV := fun k => by
      let _ : TopologicalSpace (Factor (S.κ k.1)) := factorTop (S.κ k.1)
      apply IsClopen.inter
      · by_cases h1 : k.1 < b₁.r
        · simp only [h1, ↓reduceDIte]; exact b₁.hV ⟨k.1, h1⟩
        · simp only [h1, ↓reduceDIte]; exact isClopen_univ
      · by_cases h2 : k.1 < b₂.r
        · simp only [h2, ↓reduceDIte]; exact b₂.hV ⟨k.1, h2⟩
        · simp only [h2, ↓reduceDIte]; exact isClopen_univ
    L := b₁.L ++ b₂.L }

private lemma basicSetX_inter (S : ScaleData) (b₁ b₂ : BasicSpec S) :
    basicSetX S (interBasicSpec S b₁ b₂) = basicSetX S b₁ ∩ basicSetX S b₂ := by
  ext x
  simp only [basicSetX, basicSetK, basicCyl, interBasicSpec, mem_preimage, mem_inter_iff,
    mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨hV, hL⟩
    refine ⟨⟨fun k => ?_, fun p hp => hL p (Or.inl hp)⟩,
            ⟨fun k => ?_, fun p hp => hL p (Or.inr hp)⟩⟩
    · have hk := (hV ⟨k.1, lt_of_lt_of_le k.2 (le_max_left _ _)⟩).1
      simpa [k.2] using hk
    · have hk := (hV ⟨k.1, lt_of_lt_of_le k.2 (le_max_right _ _)⟩).2
      simpa [k.2] using hk
  · rintro ⟨⟨hV1, hL1⟩, ⟨hV2, hL2⟩⟩
    refine ⟨fun k => ⟨?_, ?_⟩, fun p hp => hp.elim (hL1 p) (hL2 p)⟩
    · by_cases h1 : k.1 < b₁.r
      · simp only [h1, ↓reduceDIte]; exact hV1 ⟨k.1, h1⟩
      · simp only [h1, ↓reduceDIte, mem_univ]
    · by_cases h2 : k.1 < b₂.r
      · simp only [h2, ↓reduceDIte]; exact hV2 ⟨k.1, h2⟩
      · simp only [h2, ↓reduceDIte, mem_univ]

private lemma isBasis_topX (S : ScaleData) :
    @TopologicalSpace.IsTopologicalBasis (SpaceX S) (topX S) (basisFamily S) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ x hx
    exact ⟨basicSetX S (interBasicSpec S b₁ b₂), ⟨interBasicSpec S b₁ b₂, rfl⟩,
      by rw [basicSetX_inter]; exact hx, by rw [basicSetX_inter]⟩
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    refine ⟨basicSetX S (univBasicSpec S), ⟨univBasicSpec S, rfl⟩, ?_⟩
    simp [basicSetX, basicSetK, basicCyl, univBasicSpec]

private lemma basicSetX_isOpen (S : ScaleData) (b : BasicSpec S) :
    @IsOpen (SpaceX S) (topX S) (basicSetX S b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨b, rfl⟩

private lemma basicSetX_isClopen (S : ScaleData) (b : BasicSpec S) :
    @IsClopen (SpaceX S) (topX S) (basicSetX S b) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  refine ⟨?_, basicSetX_isOpen S b⟩
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, basicSetX, basicSetK, basicCyl, mem_preimage, mem_inter_iff,
    mem_ofPred_eq] at hx
  push Not at hx
  by_cases hcyl : ∀ n : Fin b.r, x.1 n.1 ∈ b.V n
  · obtain ⟨p, hpL, hnotB⟩ := hx hcyl
    simp only [BSet, mem_ofPred_eq] at hnotB
    push Not at hnotB
    obtain ⟨n, hnm, hle⟩ := hnotB
    let b' := coordClopenSpec S n (Set.Iic (S.f p.1 n : Factor (S.κ n)))
      (factor_isClopen_Iic (S.κ_reg n) (S.f p.1 n))
    refine ⟨basicSetX S b', ?_, basicSetX_isOpen S b', ?_⟩
    · intro y hy
      rw [mem_basicSetX_coordClopenSpec] at hy
      intro hyb
      exact not_lt_of_ge hy (hyb.2 p hpL n hnm)
    · rw [mem_basicSetX_coordClopenSpec]
      exact hle
  · push Not at hcyl
    obtain ⟨k, hk⟩ := hcyl
    let _ : TopologicalSpace (Factor (S.κ k.1)) := factorTop (S.κ k.1)
    let b' := coordClopenSpec S k.1 (b.V k)ᶜ (b.hV k).compl
    refine ⟨basicSetX S b', ?_, basicSetX_isOpen S b', ?_⟩
    · intro y hy
      rw [mem_basicSetX_coordClopenSpec] at hy
      intro hyb
      exact hy (hyb.1 k)
    · rw [mem_basicSetX_coordClopenSpec]
      exact hk

private lemma preimage_isOpen_topX (S : ScaleData) {U : Set (SpaceK S)}
    (hU : @IsOpen (SpaceK S) (topK S) U) :
    @IsOpen (SpaceX S) (topX S) (Subtype.val ⁻¹' U) := by
  let _ : ∀ n, TopologicalSpace (Factor (S.κ n)) := fun n => factorTop (S.κ n)
  let _ : TopologicalSpace (SpaceX S) := topX S
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, W, hW, hsub⟩ := hU x.1 hx
  have hcl : ∀ n : ℕ, ∃ V : Set (Factor (S.κ n)),
      @IsClopen (Factor (S.κ n)) (factorTop (S.κ n)) V ∧
      (n ∈ I → x.1 n ∈ V ∧ V ⊆ W n) := by
    intro n
    by_cases hn : n ∈ I
    · obtain ⟨V, hVcl, hVx, hVW⟩ := factor_exists_clopen_nhds (S.κ_reg n) (hW n hn).1 (hW n hn).2
      exact ⟨V, hVcl, fun _ => ⟨hVx, hVW⟩⟩
    · exact ⟨Set.univ, isClopen_univ, fun h => (hn h).elim⟩
  choose V hVcl hVspec using hcl
  let r := I.sup id + 1
  let b : BasicSpec S :=
    { r := r
      V := fun k => if k.1 ∈ I then V k.1 else Set.univ
      hV := fun k => by
        by_cases hk : k.1 ∈ I
        · simp only [hk, ↓reduceIte]; exact hVcl k.1
        · simp only [hk, ↓reduceIte]; exact isClopen_univ
      L := [] }
  refine ⟨basicSetX S b, ?_, basicSetX_isOpen S b, ?_⟩
  · intro y hy
    apply hsub
    intro n hnI
    have hlt : n < r := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnI)
    have hnI' : n ∈ I := Finset.mem_coe.mp hnI
    have hyn : y.1 n ∈ (if n ∈ I then V n else Set.univ) := hy.1 ⟨n, hlt⟩
    simp only [hnI', ↓reduceIte] at hyn
    exact (hVspec n hnI').2 hyn
  · refine ⟨fun k => ?_, fun _ h => (List.not_mem_nil h).elim⟩
    by_cases hk : k.1 ∈ I
    · simp only [b, hk, ↓reduceIte]; exact (hVspec k.1 hk).1
    · simp only [b, hk, ↓reduceIte, mem_univ]

private lemma t2X (S : ScaleData) : @T2Space (SpaceX S) (topX S) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  have _ : @T2Space (SpaceK S) (topK S) := t2K S
  refine ⟨fun x y hxy => ?_⟩
  have hval : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := @t2_separation (SpaceK S) (topK S) (t2K S) x.1 y.1 hval
  exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
    preimage_isOpen_topX S hU, preimage_isOpen_topX S hV,
    hxU, hyV, hdisj.preimage Subtype.val⟩

private lemma t35X (S : ScaleData) : @T35Space (SpaceX S) (topX S) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  have _ : T2Space (SpaceX S) := t2X S
  have hcr : CompletelyRegularSpace (SpaceX S) := by
    refine ⟨fun x F hF hxF => ?_⟩
    obtain ⟨U, ⟨b, rfl⟩, hxU, hUF⟩ := (isBasis_topX S).isOpen_iff.mp hF.isOpen_compl x hxF
    have hcl : IsClopen (basicSetX S b) := basicSetX_isClopen S b
    let φ : SpaceX S → unitInterval := fun y => if y ∈ basicSetX S b then 0 else 1
    refine ⟨φ, ?_, ?_, ?_⟩
    · rw [continuous_def]
      intro W _
      by_cases h0 : (0 : unitInterval) ∈ W <;> by_cases h1 : (1 : unitInterval) ∈ W
      · have : φ ⁻¹' W = Set.univ := by
          ext y; by_cases hy : y ∈ basicSetX S b <;> simp [φ, hy, h0, h1]
        rw [this]; exact isOpen_univ
      · have : φ ⁻¹' W = basicSetX S b := by
          ext y; by_cases hy : y ∈ basicSetX S b <;> simp [φ, hy, h0, h1]
        rw [this]; exact hcl.isOpen
      · have : φ ⁻¹' W = (basicSetX S b)ᶜ := by
          ext y; by_cases hy : y ∈ basicSetX S b <;> simp [φ, hy, h0, h1]
        rw [this]; exact hcl.isClosed.isOpen_compl
      · have : φ ⁻¹' W = ∅ := by
          ext y; by_cases hy : y ∈ basicSetX S b <;> simp [φ, hy, h0, h1]
        rw [this]; exact isOpen_empty
    · simp [φ, hxU]
    · intro y hyF
      have hyU : y ∉ basicSetX S b := fun h => hUF h hyF
      simp [φ, hyU]
  exact @T35Space.mk (SpaceX S) (topX S) inferInstance hcr

private lemma HSet_isClosed_X (S : ScaleData) (β : OrdType S.lam) :
    @IsClosed (SpaceX S) (topX S) (Subtype.val ⁻¹' HSet S β) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  rw [← isOpen_compl_iff]
  have heq : (Subtype.val ⁻¹' HSet S β)ᶜ =
      ⋃ m : ℕ, basicSetX S ⟨0, fun n => Fin.elim0 n, fun n => Fin.elim0 n, [(β, m)]⟩ := by
    ext x
    simp only [mem_compl_iff, mem_preimage, HSet, mem_ofPred_eq, mem_iUnion,
      basicSetX, basicSetK, basicCyl, BSet, List.mem_singleton, forall_eq,
      IsEmpty.forall_iff]
    constructor
    · intro hfin
      have hfin' : {n : ℕ | x.1 n ≤ (S.f β n : Factor (S.κ n))}.Finite := Set.not_infinite.mp hfin
      obtain ⟨m, hm⟩ := hfin'.bddAbove
      refine ⟨m + 1, trivial, fun n hn => ?_⟩
      by_contra hle
      have hnm : n ≤ m := hm (not_lt.mp hle)
      omega
    · rintro ⟨m, _, hm⟩ hinf
      apply hinf
      apply (Set.finite_lt_nat m).subset
      intro n hle
      by_contra hge
      exact not_lt_of_ge hle (hm n (not_lt.mp hge))
  rw [heq]
  exact isOpen_iUnion fun m => basicSetX_isOpen S _

private lemma not_lindelofX (S : ScaleData) : ¬ @LindelofSpace (SpaceX S) (topX S) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  intro hlind
  let ι := Σ n : ℕ, OrdType (S.κ n)
  let W : ι → Set (SpaceX S) := fun p =>
    basicSetX S (coordClopenSpec S p.1 (Set.Iic (p.2 : Factor (S.κ p.1)))
      (factor_isClopen_Iic (S.κ_reg p.1) p.2))
  have hWopen : ∀ p : ι, IsOpen (W p) := fun p => basicSetX_isOpen S _
  have hWcov : (Set.univ : Set (SpaceX S)) ⊆ ⋃ p : ι, W p := by
    intro x _
    obtain ⟨n, hn⟩ := x.2.nonempty
    cases hxn : x.1 n using WithTop.recTopCoe with
    | top =>
      have hn' : x.1 n < ⊤ := hn
      exact (lt_irrefl _ (hxn ▸ hn')).elim
    | coe a =>
      refine mem_iUnion.mpr ⟨⟨n, a⟩, ?_⟩
      rw [mem_basicSetX_coordClopenSpec]
      simp [hxn]
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    (isLindelof_iff_countable_subcover.mp (isLindelof_univ : IsLindelof (Set.univ : Set (SpaceX S))))
      W hWopen hWcov
  have hex : ∀ n : ℕ, ∃ β : OrdType (S.κ n), ∀ α : OrdType (S.κ n), (⟨n, α⟩ : ι) ∈ t → α < β := by
    intro n
    let tn : Set (OrdType (S.κ n)) := {α | (⟨n, α⟩ : ι) ∈ t}
    have htn_lt : #tn < S.κ n := by
      have hinj : Function.Injective (fun a : tn => (⟨⟨n, a.1⟩, a.2⟩ : t)) := by
        intro a b hab
        apply Subtype.ext
        have h1 : (⟨n, a.1⟩ : ι) = ⟨n, b.1⟩ := congrArg Subtype.val hab
        exact eq_of_heq (Sigma.mk.inj h1).2
      have hle : #tn ≤ #t := Cardinal.mk_le_of_injective hinj
      have ht_le : #t ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr ht_cnt
      exact lt_of_le_of_lt (hle.trans ht_le) (S.κ_uncountable n)
    obtain ⟨β, hβ⟩ := exists_gt_of_lt_regular (S.κ_reg n) htn_lt (fun a : tn => a.1)
    exact ⟨β, fun α hα => hβ ⟨α, hα⟩⟩
  choose β hβ using hex
  let xK : SpaceK S := fun n => (β n : Factor (S.κ n))
  have hxK : xK ∈ XSet S := by
    have : {n : ℕ | xK n < ⊤} = Set.univ := by
      ext n; simp [xK]
    rw [XSet, mem_ofPred_eq, this]
    exact Set.infinite_univ
  have hmem := ht_cov (mem_univ ⟨xK, hxK⟩)
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp hmem
  rw [mem_basicSetX_coordClopenSpec] at hxp
  exact not_lt_of_ge (WithTop.coe_le_coe.mp hxp) (hβ p.1 p.2 hpt)

/-! ### Section 4: Lemma 3.1 (each HSet S δ is Lindelof in topX S) -/

private lemma HSet_isLindelof (S : ScaleData) (δ : OrdType S.lam) :
    @IsLindelof (SpaceX S) (topX S) (Subtype.val ⁻¹' HSet S δ) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  rw [isLindelof_iff_countable_subcover]
  intro ι U hUopen hUcov
  by_contra hnocov
  let InIdeal : Set (SpaceK S) → Prop := fun A =>
    ∃ t : Set ι, t.Countable ∧ Subtype.val ⁻¹' A ⊆ ⋃ i ∈ t, U i
  have hI_empty : InIdeal ∅ := ⟨∅, countable_empty, by simp⟩
  have hI_mono : ∀ {A B : Set (SpaceK S)}, A ⊆ B → InIdeal B → InIdeal A := by
    rintro A B hAB ⟨t, ht, hcov⟩
    exact ⟨t, ht, (preimage_mono hAB).trans hcov⟩
  have hI_iUnion : ∀ {α : Type} [Countable α] (F : α → Set (SpaceK S)),
      (∀ a, InIdeal (F a)) → InIdeal (⋃ a, F a) := by
    intro α _ F hF
    choose t ht hcov using hF
    refine ⟨⋃ a, t a, countable_iUnion ht, ?_⟩
    intro x hx
    rw [mem_preimage, mem_iUnion] at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (hcov a ha)
    exact mem_iUnion₂.mpr ⟨i, mem_iUnion.mpr ⟨a, hit⟩, hxi⟩
  have hI_union : ∀ {A B : Set (SpaceK S)}, InIdeal A → InIdeal B → InIdeal (A ∪ B) := by
    intro A B hA hB
    have heq : A ∪ B = ⋃ b : Bool, if b then A else B := by
      ext x; simp [Bool.exists_bool, or_comm]
    rw [heq]
    exact hI_iUnion _ (fun b => by cases b <;> assumption)
  have hHδ_notI : ¬ InIdeal (HSet S δ) := hnocov
  -- Define b(A) for A ⊆ HSet S δ with ¬ InIdeal A
  have hb_nonempty : ∀ A : Set (SpaceK S), A ⊆ HSet S δ → ¬ InIdeal A →
      {β : OrdType S.lam | β ≤ δ ∧ {n : ℕ | ¬ InIdeal (A ∩ DSet S β n)}.Infinite}.Nonempty := by
    intro A hAsub hAnotI
    refine ⟨δ, le_rfl, ?_⟩
    intro hfin
    obtain ⟨m, hm⟩ := hfin.bddAbove
    have hA_eq : A = ⋃ k : ℕ, A ∩ DSet S δ (m + 1 + k) := by
      ext x
      constructor
      · intro hxA
        have hxH : x ∈ HSet S δ := hAsub hxA
        obtain ⟨n, hnx, hnm⟩ := (hxH.sdiff (Set.finite_lt_nat (m + 1))).nonempty
        have hge : m + 1 ≤ n := not_lt.mp hnm
        refine mem_iUnion.mpr ⟨n - (m + 1), hxA, ?_⟩
        have heq : m + 1 + (n - (m + 1)) = n := by omega
        rw [heq]; exact hnx
      · intro hx
        obtain ⟨k, hxk, _⟩ := mem_iUnion.mp hx
        exact hxk
    apply hAnotI
    rw [hA_eq]
    refine hI_iUnion _ fun k => ?_
    by_contra hnot
    have hle : m + 1 + k ≤ m := hm hnot
    omega
  let bVal (A : Set (SpaceK S)) : OrdType S.lam :=
    if h : A ⊆ HSet S δ ∧ ¬ InIdeal A then
      wellFounded_lt.min
        {β : OrdType S.lam | β ≤ δ ∧ {n : ℕ | ¬ InIdeal (A ∩ DSet S β n)}.Infinite}
        (hb_nonempty A h.1 h.2)
    else δ
  have hbVal_mem : ∀ {A}, A ⊆ HSet S δ → ¬ InIdeal A →
      bVal A ≤ δ ∧ {n : ℕ | ¬ InIdeal (A ∩ DSet S (bVal A) n)}.Infinite := by
    intro A hsub hnotI
    have h : A ⊆ HSet S δ ∧ ¬ InIdeal A := ⟨hsub, hnotI⟩
    simp only [bVal, h]
    exact wellFounded_lt.min_mem _ (hb_nonempty A hsub hnotI)
  have hbVal_le : ∀ {A} {β : OrdType S.lam}, A ⊆ HSet S δ → ¬ InIdeal A →
      β ≤ δ → {n : ℕ | ¬ InIdeal (A ∩ DSet S β n)}.Infinite → bVal A ≤ β := by
    intro A β hsub hnotI hβδ hinf
    have h : A ⊆ HSet S δ ∧ ¬ InIdeal A := ⟨hsub, hnotI⟩
    simp only [bVal, h]
    exact not_lt.mp fun hlt => wellFounded_lt.not_lt_min _
      (show β ∈ {β : OrdType S.lam | β ≤ δ ∧ {n : ℕ | ¬ InIdeal (A ∩ DSet S β n)}.Infinite}
        from ⟨hβδ, hinf⟩) hlt
  have hbVal_mono : ∀ {A₁ A₂ : Set (SpaceK S)}, A₁ ⊆ A₂ → A₂ ⊆ HSet S δ → ¬ InIdeal A₁ →
      bVal A₂ ≤ bVal A₁ := by
    intro A₁ A₂ h12 h2sub h1notI
    have h2notI : ¬ InIdeal A₂ := fun h => h1notI (hI_mono h12 h)
    have h1 := hbVal_mem (h12.trans h2sub) h1notI
    refine hbVal_le h2sub h2notI h1.1 ?_
    have hsub_n : {n : ℕ | ¬ InIdeal (A₁ ∩ DSet S (bVal A₁) n)} ⊆
        {n : ℕ | ¬ InIdeal (A₂ ∩ DSet S (bVal A₁) n)} :=
      fun n hn h2I => hn (hI_mono (inter_subset_inter_left _ h12) h2I)
    exact h1.2.mono hsub_n
  have hlt_bVal_ideal : ∀ {A : Set (SpaceK S)} {β : OrdType S.lam} (k : ℕ),
      A ⊆ HSet S δ → ¬ InIdeal A → β < bVal A →
      ∃ m ≥ k, InIdeal (A \ BSet S β m) := by
    intro A β k hsub hnotI hlt
    have hβδ : β ≤ δ := le_trans hlt.le (hbVal_mem hsub hnotI).1
    have hfin : {n : ℕ | ¬ InIdeal (A ∩ DSet S β n)}.Finite := by
      by_contra hinf
      exact not_le_of_gt hlt (hbVal_le hsub hnotI hβδ hinf)
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine ⟨max k (M + 1), le_max_left _ _, ?_⟩
    have hsub_u : A \ BSet S β (max k (M + 1)) ⊆ ⋃ j : ℕ, A ∩ DSet S β (max k (M + 1) + j) := by
      rintro x ⟨hxA, hnotB⟩
      simp only [BSet, mem_ofPred_eq] at hnotB
      push Not at hnotB
      obtain ⟨n, hnge, hnle⟩ := hnotB
      refine mem_iUnion.mpr ⟨n - max k (M + 1), hxA, ?_⟩
      have heq : max k (M + 1) + (n - max k (M + 1)) = n := by omega
      rw [heq]; exact hnle
    refine hI_mono hsub_u (hI_iUnion _ fun j => ?_)
    by_contra hnot
    have hle : max k (M + 1) + j ≤ M := hM hnot
    omega
  -- Construct countable family 𝒜 = ⋃ j, 𝒜_j
  let stepA : Set (Set (SpaceK S)) → Set (Set (SpaceK S)) := fun F =>
    {C : Set (SpaceK S) | ∃ A ∈ F, ∃ n : ℕ, C = A ∩ DSet S (bVal A) n ∧ ¬ InIdeal C}
  let fam : ℕ → Set (Set (SpaceK S)) := fun j => Nat.rec {HSet S δ} (fun _ prev => stepA prev) j
  have hfam_cnt : ∀ j : ℕ, (fam j).Countable := by
    intro j
    induction j with
    | zero => exact countable_singleton _
    | succ j ih =>
      have hsub : fam (j + 1) ⊆ ⋃ A ∈ fam j, Set.range (fun n : ℕ => A ∩ DSet S (bVal A) n) := by
        rintro C ⟨A, hA, n, rfl, _⟩
        exact mem_iUnion₂.mpr ⟨A, hA, n, rfl⟩
      exact (ih.biUnion fun A _ => countable_range _).mono hsub
  have hfam_good : ∀ j : ℕ, ∀ A ∈ fam j, A ⊆ HSet S δ ∧ ¬ InIdeal A := by
    intro j
    induction j with
    | zero =>
      rintro A rfl
      exact ⟨Subset.rfl, hHδ_notI⟩
    | succ j ih =>
      rintro C ⟨A, hA, n, rfl, hnotI⟩
      exact ⟨inter_subset_left.trans (ih A hA).1, hnotI⟩
  let famAll : Set (Set (SpaceK S)) := ⋃ j : ℕ, fam j
  have hfamAll_cnt : famAll.Countable := countable_iUnion hfam_cnt
  let Sord : Set (OrdType S.lam) := bVal '' famAll
  have hSord_cnt : Sord.Countable := hfamAll_cnt.image bVal
  have hSord_le : ∀ β ∈ Sord, β ≤ δ := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hA
    exact (hbVal_mem (hfam_good j A hj).1 (hfam_good j A hj).2).1
  -- Every nonempty subset of Sord has a unique LUB in OrdType S.lam, and the set Tord of LUBs is countable
  let lubOf (E : Set (OrdType S.lam)) : OrdType S.lam :=
    if h : {y : OrdType S.lam | ∀ x ∈ E, x ≤ y}.Nonempty then
      wellFounded_lt.min {y : OrdType S.lam | ∀ x ∈ E, x ≤ y} h
    else δ
  have hlubOf_spec : ∀ {E : Set (OrdType S.lam)}, (∀ x ∈ E, x ≤ δ) →
      IsLUB E (lubOf E) := by
    intro E hE
    have hne : {y : OrdType S.lam | ∀ x ∈ E, x ≤ y}.Nonempty := ⟨δ, hE⟩
    simp only [lubOf, hne, ↓reduceDIte]
    refine ⟨wellFounded_lt.min_mem _ hne, fun y hy => ?_⟩
    exact not_lt.mp fun hlt => wellFounded_lt.not_lt_min _ hy hlt
  let Tord : Set (OrdType S.lam) :=
    {ρ : OrdType S.lam | ∃ E : Set (OrdType S.lam), E.Nonempty ∧ E ⊆ Sord ∧ ρ = lubOf E}
  have hTord_ne : Tord.Nonempty := by
    have hmem : bVal (HSet S δ) ∈ Sord := ⟨HSet S δ, mem_iUnion.mpr ⟨0, rfl⟩, rfl⟩
    refine ⟨lubOf {bVal (HSet S δ)}, {bVal (HSet S δ)}, singleton_nonempty _,
      singleton_subset_iff.mpr hmem, rfl⟩
  have hTord_cnt : Tord.Countable := by
    -- Inject Tord into Option Sord via initial segment L_ρ = {ξ ∈ Sord | ξ ≤ ρ}
    let phi : Tord → Option Sord := fun ρ =>
      if h : {ξ : OrdType S.lam | ξ ∈ Sord ∧ ρ.1 < ξ}.Nonempty then
        some ⟨wellFounded_lt.min _ h, (wellFounded_lt.min_mem _ h).1⟩
      else none
    have hphi_inj : Function.Injective phi := by
      intro ρ₁ ρ₂ hEq
      have hsame : ∀ ξ ∈ Sord, ξ ≤ ρ₁.1 ↔ ξ ≤ ρ₂.1 := by
        intro ξ hξ
        by_cases h1 : {ζ : OrdType S.lam | ζ ∈ Sord ∧ ρ₁.1 < ζ}.Nonempty
        · by_cases h2 : {ζ : OrdType S.lam | ζ ∈ Sord ∧ ρ₂.1 < ζ}.Nonempty
          · simp only [phi, h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
            constructor
            · intro hle1
              by_contra hgt2
              have hmin2 : wellFounded_lt.min _ h2 ≤ ξ :=
                not_lt.mp fun hlt => wellFounded_lt.not_lt_min _
                  (show ξ ∈ {ζ : OrdType S.lam | ζ ∈ Sord ∧ ρ₂.1 < ζ} from ⟨hξ, not_le.mp hgt2⟩) hlt
              have hmin1_gt : ρ₁.1 < wellFounded_lt.min _ h1 := (wellFounded_lt.min_mem _ h1).2
              rw [hEq] at hmin1_gt
              exact not_lt_of_ge hle1 (hmin1_gt.trans_le hmin2)
            · intro hle2
              by_contra hgt1
              have hmin1 : wellFounded_lt.min _ h1 ≤ ξ :=
                not_lt.mp fun hlt => wellFounded_lt.not_lt_min _
                  (show ξ ∈ {ζ : OrdType S.lam | ζ ∈ Sord ∧ ρ₁.1 < ζ} from ⟨hξ, not_le.mp hgt1⟩) hlt
              have hmin2_gt : ρ₂.1 < wellFounded_lt.min _ h2 := (wellFounded_lt.min_mem _ h2).2
              rw [← hEq] at hmin2_gt
              exact not_lt_of_ge hle2 (hmin2_gt.trans_le hmin1)
          · simp only [phi, h1, h2, ↓reduceDIte] at hEq
            cases hEq
        · by_cases h2 : {ζ : OrdType S.lam | ζ ∈ Sord ∧ ρ₂.1 < ζ}.Nonempty
          · simp only [phi, h1, h2, ↓reduceDIte] at hEq
            cases hEq
          · constructor
            · intro _
              by_contra hgt2
              exact h2 ⟨ξ, hξ, not_le.mp hgt2⟩
            · intro _
              by_contra hgt1
              exact h1 ⟨ξ, hξ, not_le.mp hgt1⟩
      obtain ⟨E₁, _, hE₁S, hE₁eq⟩ := ρ₁.2
      obtain ⟨E₂, _, hE₂S, hE₂eq⟩ := ρ₂.2
      have hlub1 : IsLUB E₁ ρ₁.1 := hE₁eq ▸ hlubOf_spec fun x hx => hSord_le x (hE₁S hx)
      have hlub2 : IsLUB E₂ ρ₂.1 := hE₂eq ▸ hlubOf_spec fun x hx => hSord_le x (hE₂S hx)
      apply Subtype.ext
      apply le_antisymm
      · exact hlub1.2 fun x hx => (hsame x (hE₁S hx)).mp (hlub1.1 hx)
      · exact hlub2.2 fun x hx => (hsame x (hE₂S hx)).mpr (hlub2.1 hx)
    have _ : Countable Sord := hSord_cnt.to_subtype
    have _ : Countable Tord := Function.Injective.countable hphi_inj
    exact Set.to_countable Tord
  -- Enumerate Tord hitting every element infinitely often
  obtain ⟨enumT, henumT⟩ := hTord_cnt.exists_surjective hTord_ne
  let θ : ℕ → OrdType S.lam := fun i => (enumT (Nat.unpair i).1).1
  have hθ_inf : ∀ ρ ∈ Tord, {i : ℕ | θ i = ρ}.Infinite := by
    intro ρ hρ
    obtain ⟨a, ha⟩ := henumT ⟨ρ, hρ⟩
    have hinj : Function.Injective (fun b : ℕ => Nat.pair a b) :=
      fun b₁ b₂ h => by
        have := congrArg (fun k => (Nat.unpair k).2) h
        simpa [Nat.unpair_pair] using this
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨b, rfl⟩
    simp [θ, Nat.unpair_pair, ha]
  -- Recursively choose (A_i, n_i)
  have hstep_seq : ∀ (i : ℕ) (A : Set (SpaceK S)) (nprev : ℕ),
      A ∈ fam i →
      ∃ n : ℕ, (i = 0 ∨ nprev < n) ∧
        (A ∩ DSet S (bVal A) n) ∈ fam (i + 1) ∧
        (bVal A ≤ θ i → DSet S (bVal A) n ⊆ DSet S (θ i) n) := by
    intro i A nprev hAi
    have hgood := hfam_good i A hAi
    have hinf := (hbVal_mem hgood.1 hgood.2).2
    have hM : ∃ M : ℕ, ∀ n ≥ M, bVal A ≤ θ i → DSet S (bVal A) n ⊆ DSet S (θ i) n := by
      by_cases hle : bVal A ≤ θ i
      · rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨0, fun n _ _ => by rw [heq]⟩
        · have hev := S.f_strictMono (bVal A) (θ i) hlt
          have hfin : {n : ℕ | ¬ S.f (bVal A) n < S.f (θ i) n}.Finite :=
            Filter.eventually_cofinite.mp hev
          obtain ⟨M, hM⟩ := hfin.bddAbove
          refine ⟨M + 1, fun n hn _ x hx => ?_⟩
          have hlt_n : S.f (bVal A) n < S.f (θ i) n := by
            by_contra hnot
            have : n ≤ M := hM hnot
            omega
          exact le_trans hx (WithTop.coe_le_coe.mpr hlt_n.le)
      · exact ⟨0, fun _ _ h => (hle h).elim⟩
    obtain ⟨M, hM⟩ := hM
    let N0 := max M (nprev + 1)
    obtain ⟨n, hnnotI, hnge⟩ := (hinf.sdiff (Set.finite_lt_nat N0)).nonempty
    have hge : N0 ≤ n := not_lt.mp hnge
    refine ⟨n, Or.inr (lt_of_lt_of_le (Nat.lt_succ_self nprev) (le_trans (le_max_right _ _) hge)),
      ⟨A, hAi, n, rfl, hnnotI⟩, hM n (le_trans (le_max_left _ _) hge)⟩
  -- Build (A_i, n_i) cleanly via Nat.rec on Dependent Σ
  let State (i : ℕ) := {p : Set (SpaceK S) × ℕ // p.1 ∈ fam i}
  let seqState : ∀ i : ℕ, State i := fun i =>
    Nat.rec ⟨(HSet S δ, 0), rfl⟩
      (fun k prev =>
        let ex := hstep_seq k prev.1.1 prev.1.2 prev.2
        ⟨(prev.1.1 ∩ DSet S (bVal prev.1.1) (Classical.choose ex), Classical.choose ex),
          (Classical.choose_spec ex).2.1⟩) i
  let Aseq (i : ℕ) : Set (SpaceK S) := (seqState i).1.1
  let nseq (i : ℕ) : ℕ := (seqState (i + 1)).1.2
  have hA_mem : ∀ i : ℕ, Aseq i ∈ fam i := fun i => (seqState i).2
  have hA_good : ∀ i : ℕ, Aseq i ⊆ HSet S δ ∧ ¬ InIdeal (Aseq i) :=
    fun i => hfam_good i (Aseq i) (hA_mem i)
  have hA_succ : ∀ i : ℕ, Aseq (i + 1) = Aseq i ∩ DSet S (bVal (Aseq i)) (nseq i) := fun _ => rfl
  have hA_anti : Antitone Aseq := antitone_nat_of_succ_le fun i => by
    rw [hA_succ i]; exact inter_subset_left
  have hn_strict : StrictMono nseq := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have hspec := Classical.choose_spec (hstep_seq (i + 1) (seqState (i + 1)).1.1
      (seqState (i + 1)).1.2 (seqState (i + 1)).2)
    rcases hspec.1 with h0 | hlt
    · exact (Nat.succ_ne_zero i h0).elim
    · exact hlt
  have hA_theta : ∀ i : ℕ, bVal (Aseq i) ≤ θ i →
      DSet S (bVal (Aseq i)) (nseq i) ⊆ DSet S (θ i) (nseq i) := fun i =>
    (Classical.choose_spec (hstep_seq i (seqState i).1.1 (seqState i).1.2 (seqState i).2)).2.2
  -- Define ρ = sup_i bVal (Aseq i) ∈ Tord
  let Eseq : Set (OrdType S.lam) := Set.range (fun i : ℕ => bVal (Aseq i))
  have hEseq_sub : Eseq ⊆ Sord := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Aseq i, mem_iUnion.mpr ⟨i, hA_mem i⟩, rfl⟩
  let ρ : OrdType S.lam := lubOf Eseq
  have hρ_T : ρ ∈ Tord := ⟨Eseq, ⟨_, 0, rfl⟩, hEseq_sub, rfl⟩
  have hρ_lub : IsLUB Eseq ρ := hlubOf_spec fun x hx => hSord_le x (hEseq_sub hx)
  have hρ_le_δ : ρ ≤ δ := hρ_lub.2 fun x hx => hSord_le x (hEseq_sub hx)
  -- Use compactness of K to pick x ∈ ⋂ i, ⋂ J ∈ InIdeal, closure_K (Aseq i \ J)
  let _ : TopologicalSpace (SpaceK S) := topK S
  have _ : CompactSpace (SpaceK S) := compactK S
  let Idx := {p : ℕ × Set (SpaceK S) // InIdeal p.2}
  let Fset : Idx → Set (SpaceK S) := fun p => @closure (SpaceK S) (topK S) (Aseq p.1.1 \ p.1.2)
  let FinIdx := Finset Idx
  let Gset : FinIdx → Set (SpaceK S) := fun s => ⋂ p ∈ s, Fset p
  have hG_dir : Directed (fun a b => a ⊇ b) Gset := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro y hy; simp only [Gset, mem_iInter] at hy ⊢
      intro p hp; exact hy p (Finset.mem_union_left s₂ hp)
    · intro y hy; simp only [Gset, mem_iInter] at hy ⊢
      intro p hp; exact hy p (Finset.mem_union_right s₁ hp)
  have hG_ne : ∀ s : FinIdx, (Gset s).Nonempty := by
    intro s
    let imax : ℕ := s.sup (fun p => p.1.1)
    let Junion : Set (SpaceK S) := ⋃ p ∈ s, p.1.2
    have hJ_ideal : InIdeal Junion := by
      have heq : Junion = ⋃ p : s, p.1.1.2 := by
        ext z; simp [Junion]
      rw [heq]
      exact hI_iUnion _ fun p => p.1.2
    have hdiff_ne : (Aseq imax \ Junion).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact (hA_good imax).2 (hI_mono hemp hJ_ideal)
    obtain ⟨y, hyA, hyJ⟩ := hdiff_ne
    refine ⟨y, mem_iInter₂.mpr fun p hp => ?_⟩
    apply @subset_closure (SpaceK S) (topK S)
    refine ⟨hA_anti (Finset.le_sup (f := fun q : Idx => q.1.1) hp) hyA, ?_⟩
    intro hyp
    exact hyJ (mem_iUnion₂.mpr ⟨p, hp, hyp⟩)
  have hG_closed : ∀ s : FinIdx, @IsClosed (SpaceK S) (topK S) (Gset s) :=
    fun s => isClosed_biInter fun p _ => isClosed_closure
  have hG_compact : ∀ s : FinIdx, @IsCompact (SpaceK S) (topK S) (Gset s) :=
    fun s => (hG_closed s).isCompact
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Gset hG_dir hG_ne hG_compact hG_closed
  have hx_mem : ∀ (i : ℕ) (J : Set (SpaceK S)), InIdeal J →
      x ∈ @closure (SpaceK S) (topK S) (Aseq i \ J) := by
    intro i J hJ
    have h1 := mem_iInter.mp hx {⟨(i, J), hJ⟩}
    exact mem_iInter₂.mp h1 ⟨(i, J), hJ⟩ (Finset.mem_singleton_self _)
  -- Every K-open neighborhood O of x has ¬ InIdeal (Aseq i ∩ O)
  have hx_nhds : ∀ (i : ℕ) (O : Set (SpaceK S)),
      @IsOpen (SpaceK S) (topK S) O → x ∈ O → ¬ InIdeal (Aseq i ∩ O) := by
    intro i O hO hxO hIO
    have hcl := hx_mem i (Aseq i ∩ O) hIO
    have hsub : Aseq i \ (Aseq i ∩ O) ⊆ Oᶜ := fun y ⟨_, hnot⟩ hyO => hnot ⟨‹_›, hyO⟩
    have hxC : x ∈ Oᶜ :=
      (closure_minimal hsub hO.isClosed_compl) hcl
    exact hxC hxO
  -- Show x ∈ HSet S ρ ⊆ HSet S δ
  have hx_Hρ : x ∈ HSet S ρ := by
    have hinf_idx : {i : ℕ | θ i = ρ}.Infinite := hθ_inf ρ hρ_T
    have hinf_n : (nseq '' {i : ℕ | θ i = ρ}).Infinite :=
      hinf_idx.image hn_strict.injective.injOn
    refine hinf_n.mono ?_
    rintro _ ⟨i, hi, rfl⟩
    have hxcl : x ∈ @closure (SpaceK S) (topK S) (Aseq (i + 1) \ ∅) := hx_mem (i + 1) ∅ hI_empty
    rw [sdiff_empty] at hxcl
    have hsub : Aseq (i + 1) ⊆ DSet S ρ (nseq i) := by
      rw [hA_succ i]
      have hle : bVal (Aseq i) ≤ θ i := by
        rw [hi]; exact hρ_lub.1 ⟨i, rfl⟩
      exact inter_subset_right.trans (hi ▸ hA_theta i hle)
    exact (closure_minimal hsub (DSet_isClopen_K S ρ (nseq i)).isClosed) hxcl
  have hx_Hδ : x ∈ HSet S δ := HSet_mono S hρ_le_δ hx_Hρ
  have hxX : x ∈ XSet S := HSet_subset_XSet S δ hx_Hδ
  -- Choose U idx containing ⟨x, hxX⟩ and basic neighborhood inside U idx
  obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hUcov (show (⟨x, hxX⟩ : SpaceX S) ∈ Subtype.val ⁻¹' HSet S δ from hx_Hδ))
  obtain ⟨W, ⟨b, rfl⟩, hxb, hbU⟩ := (isBasis_topX S).isOpen_iff.mp (hUopen idx) ⟨x, hxX⟩ hidx
  -- For each p ∈ b.L, p.1 < ρ, hence p.1 < bVal (Aseq i_p) for some i_p
  have hlt_i : ∀ p ∈ b.L, ∃ i : ℕ, p.1 < bVal (Aseq i) := by
    intro p hpL
    have hp_lt : p.1 < ρ := lt_of_mem_HSet_of_mem_BSet S hx_Hρ (hxb.2 p hpL)
    by_contra h
    push Not at h
    have hub : ρ ≤ p.1 := hρ_lub.2 (by rintro _ ⟨i, rfl⟩; exact h i)
    exact not_lt_of_ge hub hp_lt
  -- Find a single i0 with p.1 < bVal (Aseq i0) for all p ∈ b.L
  have hex_i0 : ∃ i0 : ℕ, ∀ p ∈ b.L, p.1 < bVal (Aseq i0) := by
    have hchoose : ∀ p : {q // q ∈ b.L}, ∃ i : ℕ, p.1.1 < bVal (Aseq i) :=
      fun p => hlt_i p.1 p.2
    choose idxp hidxp using hchoose
    let i0 : ℕ := (b.L.attach.map idxp).foldr max 0
    have hle_foldr : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
      intro l a ha
      induction l with
      | nil => exact (List.not_mem_nil ha).elim
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp ha with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    have hle_i0 : ∀ p : {q // q ∈ b.L}, idxp p ≤ i0 := fun p =>
      hle_foldr (b.L.attach.map idxp) (idxp p) (List.mem_map_of_mem (List.mem_attach _ p))
    refine ⟨i0, fun p hpL => ?_⟩
    have h1 := hidxp ⟨p, hpL⟩
    have h2 : bVal (Aseq (idxp ⟨p, hpL⟩)) ≤ bVal (Aseq i0) :=
      hbVal_mono (hA_anti (hle_i0 ⟨p, hpL⟩)) (hA_good _).1 (hA_good i0).2
    exact lt_of_lt_of_le h1 h2
  obtain ⟨i0, hi0⟩ := hex_i0
  have hex_m : ∀ p : {q // q ∈ b.L}, ∃ m ≥ p.1.2, InIdeal (Aseq i0 \ BSet S p.1.1 m) :=
    fun p => hlt_bVal_ideal p.1.2 (hA_good i0).1 (hA_good i0).2 (hi0 p.1 p.2)
  choose mp hmp_ge hmp_I using hex_m
  -- Form the K-open neighborhood O of x
  let O : Set (SpaceK S) :=
    basicCyl S b ∩ ⋂ p : {q // q ∈ b.L}, ⋂ n : Finset.Ico p.1.2 (mp p), (DSet S p.1.1 n.1)ᶜ
  have hO_open : @IsOpen (SpaceK S) (topK S) O := by
    refine (basicCyl_isOpen_K S b).inter ?_
    have _ : Finite {q // q ∈ b.L} := List.finite_toSet b.L
    refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun n => ?_
    exact (DSet_isClopen_K S p.1.1 n.1).isClosed.isOpen_compl
  have hx_O : x ∈ O := by
    refine ⟨hxb.1, mem_iInter.mpr fun p => mem_iInter.mpr fun n => ?_⟩
    have hge : p.1.2 ≤ n.1 := (Finset.mem_Ico.mp n.2).1
    exact not_le_of_gt (hxb.2 p.1 p.2 n.1 hge)
  have hAO_sub : Aseq i0 ∩ O ⊆
      (Subtype.val '' U idx) ∪ ⋃ p : {q // q ∈ b.L}, (Aseq i0 \ BSet S p.1.1 (mp p)) := by
    rintro y ⟨hyA, hyO⟩
    by_cases hall : ∀ p : {q // q ∈ b.L}, y ∈ BSet S p.1.1 (mp p)
    · left
      have hyX : y ∈ XSet S := HSet_subset_XSet S δ ((hA_good i0).1 hyA)
      refine ⟨⟨y, hyX⟩, hbU ⟨hyO.1, fun p hpL n hn => ?_⟩, rfl⟩
      by_cases hlt : n < mp ⟨p, hpL⟩
      · have hnotD := mem_iInter.mp (mem_iInter.mp hyO.2 ⟨p, hpL⟩)
          ⟨n, Finset.mem_Ico.mpr ⟨hn, hlt⟩⟩
        exact not_le.mp hnotD
      · exact hall ⟨p, hpL⟩ n (not_lt.mp hlt)
    · right
      push Not at hall
      obtain ⟨p, hp⟩ := hall
      exact mem_iUnion.mpr ⟨p, hyA, hp⟩
  have hU_ideal : InIdeal (Subtype.val '' U idx) := by
    refine ⟨{idx}, countable_singleton idx, ?_⟩
    intro z hz
    rw [mem_preimage] at hz
    obtain ⟨w, hwU, hwz⟩ := hz
    have hweq : w = z := Subtype.ext hwz
    exact mem_iUnion₂.mpr ⟨idx, rfl, hweq ▸ hwU⟩
  have hrest_ideal : InIdeal (⋃ p : {q // q ∈ b.L}, (Aseq i0 \ BSet S p.1.1 (mp p))) := by
    have _ : Finite {q // q ∈ b.L} := List.finite_toSet b.L
    exact hI_iUnion _ hmp_I
  exact hx_nhds i0 O hO_open hx_O (hI_mono hAO_sub (hI_union hU_ideal hrest_ideal))

/-! ### Section 5: Lemma 3.2 (every discrete subspace has Lindelof closure) -/

private lemma pref_eq_coord {S : ScaleData} {m₁ m₂ : ℕ}
    {s₁ : ∀ k : Fin m₁, Factor (S.κ k.1)} {s₂ : ∀ k : Fin m₂, Factor (S.κ k.1)}
    (h : (⟨m₁, s₁⟩ : Σ m : ℕ, ∀ k : Fin m, Factor (S.κ k.1)) = ⟨m₂, s₂⟩) (k : Fin m₁) :
    s₁ k = s₂ ⟨k.1, (show m₁ = m₂ from congrArg Sigma.fst h) ▸ k.2⟩ := by
  cases h; rfl

private lemma list_attach_map_val {α : Type*} (l : List α) :
    l.attach.map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

private lemma discrete_closure_isLindelof (S : ScaleData) (D : Set (SpaceX S))
    (hD : @DiscreteTopology D (@instTopologicalSpaceSubtype (SpaceX S) (· ∈ D) (topX S))) :
    @IsLindelof (SpaceX S) (topX S) (@closure (SpaceX S) (topX S) D) := by
  let _ : TopologicalSpace (SpaceX S) := topX S
  have _ : DiscreteTopology D := hD
  -- For each x ∈ D, pick a basic neighborhood N_x with N_x ∩ D = {x} and r_x ≥ 1
  have hspec : ∀ x : D, ∃ b : BasicSpec S, 1 ≤ b.r ∧
      x.1 ∈ basicSetX S b ∧ ∀ y ∈ D, y ∈ basicSetX S b → y = x.1 := by
    intro x
    have hsing : IsOpen ({x} : Set D) := isOpen_discrete {x}
    rw [isOpen_induced_iff] at hsing
    obtain ⟨U, hUopen, hUeq⟩ := hsing
    have hxU : x.1 ∈ U := by
      have : x ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ mem_singleton x
      exact this
    obtain ⟨W, ⟨b₀, rfl⟩, hxb₀, hb₀U⟩ := (isBasis_topX S).isOpen_iff.mp hUopen x.1 hxU
    by_cases hr : 1 ≤ b₀.r
    · refine ⟨b₀, hr, hxb₀, fun y hyD hyb => ?_⟩
      have hyU : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' U := hb₀U hyb
      rw [hUeq, mem_singleton_iff] at hyU
      exact congrArg Subtype.val hyU
    · have hr0 : b₀.r = 0 := by omega
      let b : BasicSpec S :=
        { r := 1
          V := fun _ => Set.univ
          hV := fun k => by
            let _ : TopologicalSpace (Factor (S.κ k.1)) := factorTop (S.κ k.1)
            exact isClopen_univ
          L := b₀.L }
      have hb_eq : basicSetX S b = basicSetX S b₀ := by
        ext y
        simp only [b, basicSetX, basicSetK, basicCyl, mem_preimage, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨fun k => (Nat.not_lt_zero k.1 (hr0 ▸ k.2)).elim, h.2⟩,
               fun h => ⟨fun _ => mem_univ _, h.2⟩⟩
      refine ⟨b, le_rfl, hb_eq.symm ▸ hxb₀, fun y hyD hyb => ?_⟩
      have hyU : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' U := hb₀U (hb_eq ▸ hyb)
      rw [hUeq, mem_singleton_iff] at hyU
      exact congrArg Subtype.val hyU
  choose bOf hr_ge hx_in hb_iso using hspec
  -- Prefix type P = Σ m : ℕ, {s : (Fin m → ...) // ∃ x : D, (bOf x).r ≤ m ∧ ∀ k, s k = x.1.1 k.1}
  let PrefAt (m : ℕ) : Type :=
    {s : ∀ k : Fin m, Factor (S.κ k.1) // ∃ x : D, (bOf x).r ≤ m ∧ ∀ k : Fin m, s k = x.1.1 k.1}
  let Pref : Type := Σ m : ℕ, PrefAt m
  have hPrefAt_zero : IsEmpty (PrefAt 0) := by
    refine ⟨fun ⟨_, x, hle, _⟩ => ?_⟩
    have := hr_ge x
    omega
  have hPrefAt_card : ∀ m : ℕ, 1 ≤ m → #(PrefAt m) ≤ S.κ (m - 1) := by
    intro m hm
    have hle1 : #(PrefAt m) ≤ #(∀ k : Fin m, Factor (S.κ k.1)) := Cardinal.mk_subtype_le _
    have hfac : ∀ k : Fin m, #(Factor (S.κ k.1)) ≤ S.κ (m - 1) := by
      intro k
      have hk_le : k.1 ≤ m - 1 := by omega
      have hκ_le : S.κ k.1 ≤ S.κ (m - 1) := S.κ_strictMono.monotone hk_le
      have hinf : ℵ₀ ≤ S.κ k.1 := (S.κ_uncountable k.1).le
      have hcard_fac : #(Factor (S.κ k.1)) = S.κ k.1 := by
        change #(Option (OrdType (S.κ k.1))) = S.κ k.1
        rw [Cardinal.mk_option, mk_ordType, Cardinal.add_one_of_aleph0_le hinf]
      rw [hcard_fac]
      exact hκ_le
    calc #(PrefAt m) ≤ #(∀ k : Fin m, Factor (S.κ k.1)) := hle1
      _ = Cardinal.prod (fun k : Fin m => #(Factor (S.κ k.1))) := Cardinal.mk_pi _
      _ ≤ Cardinal.prod (fun _ : Fin m => S.κ (m - 1)) := Cardinal.prod_le_prod _ _ hfac
      _ = S.κ (m - 1) ^ (m : Cardinal.{0}) := by simp [Cardinal.prod_const]
      _ = S.κ (m - 1) := Cardinal.power_nat_eq (S.κ_uncountable (m - 1)).le hm
  let μ : Cardinal.{0} := ⨆ n : ℕ, S.κ n
  have hκ_le_μ : ∀ n : ℕ, S.κ n ≤ μ := fun n => le_ciSup Cardinal.bddAbove_of_small n
  have hPref_card : #Pref ≤ μ := by
    have hsum : #Pref = Cardinal.sum (fun m : ℕ => #(PrefAt m)) := Cardinal.mk_sigma _
    rw [hsum]
    have hterm : ∀ m : ℕ, #(PrefAt m) ≤ μ := by
      intro m
      by_cases hm : 1 ≤ m
      · exact (hPrefAt_card m hm).trans (hκ_le_μ (m - 1))
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
    calc Cardinal.sum (fun m : ℕ => #(PrefAt m))
        ≤ Cardinal.sum (fun _ : ℕ => μ) := Cardinal.sum_le_sum _ _ hterm
      _ = ℵ₀ * μ := by simp [Cardinal.sum_const]
      _ = μ := Cardinal.mul_eq_right (le_trans (S.κ_uncountable 0).le (hκ_le_μ 0))
          (le_trans (S.κ_uncountable 0).le (hκ_le_μ 0)) (by simp)
  -- Choose witness xOf p ∈ D for each p ∈ Pref
  let xOf (p : Pref) : D := Classical.choose p.2.2
  have hxOf_r (p : Pref) : (bOf (xOf p)).r ≤ p.1 := (Classical.choose_spec p.2.2).1
  have hxOf_eq (p : Pref) : ∀ k : Fin p.1, p.2.1 k = (xOf p).1.1 k.1 :=
    (Classical.choose_spec p.2.2).2
  -- Define g(n) bounding f(β, n) over all p with p.1 ≤ n and (β, k) ∈ (bOf (xOf p)).L
  have hex_g : ∀ n : ℕ, ∃ gn : OrdType (S.κ n),
      ∀ p : Pref, p.1 ≤ n → ∀ q ∈ (bOf (xOf p)).L, S.f q.1 n ≤ gn := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨ordZero (S.κ_reg 0), fun p hp => ?_⟩
      have hp0 : p.1 = 0 := Nat.eq_zero_of_le_zero hp
      exact (hPrefAt_zero.false (hp0 ▸ p.2)).elim
    · let J := Σ p : {p : Pref // p.1 ≤ n}, {q : OrdType S.lam × ℕ // q ∈ (bOf (xOf p.1)).L}
      have hJ_lt : #J < S.κ n := by
        have hP_le : #{p : Pref // p.1 ≤ n} ≤ S.κ (n - 1) := by
          let e : {p : Pref // p.1 ≤ n} ↪ Σ m : Fin (n + 1), PrefAt m.1 :=
            ⟨fun p => ⟨⟨p.1.1, Nat.lt_succ_of_le p.2⟩, p.1.2⟩, by
              rintro ⟨⟨m₁, s₁⟩, _⟩ ⟨⟨m₂, s₂⟩, _⟩ h
              simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at h
              obtain ⟨rfl, hs⟩ := h
              cases eq_of_heq hs
              rfl⟩
          have h1 : #{p : Pref // p.1 ≤ n} ≤ Cardinal.sum (fun m : Fin (n + 1) => #(PrefAt m.1)) := by
            rw [← Cardinal.mk_sigma]
            exact Cardinal.mk_le_of_injective e.injective
          have hterm : ∀ m : Fin (n + 1), #(PrefAt m.1) ≤ S.κ (n - 1) := by
            intro m
            by_cases hm : 1 ≤ m.1
            · exact (hPrefAt_card m.1 hm).trans (S.κ_strictMono.monotone (by omega))
            · have hm0 : m.1 = 0 := by omega
              rw [hm0]
              simp
          calc #{p : Pref // p.1 ≤ n}
              ≤ Cardinal.sum (fun m : Fin (n + 1) => #(PrefAt m.1)) := h1
            _ ≤ Cardinal.sum (fun _ : Fin (n + 1) => S.κ (n - 1)) := Cardinal.sum_le_sum _ _ hterm
            _ = ((n + 1 : ℕ) : Cardinal.{0}) * S.κ (n - 1) := by simp [Cardinal.sum_const]
            _ ≤ ℵ₀ * S.κ (n - 1) := by
                gcongr
                exact (Cardinal.natCast_lt_aleph0 (n := n + 1)).le
            _ = S.κ (n - 1) := Cardinal.mul_eq_right (S.κ_uncountable (n - 1)).le
                (S.κ_uncountable (n - 1)).le (by simp)
        have hJ_le : #J ≤ #{p : Pref // p.1 ≤ n} * ℵ₀ := by
          rw [Cardinal.mk_sigma]
          calc Cardinal.sum (fun p : {p : Pref // p.1 ≤ n} =>
                #{q : OrdType S.lam × ℕ // q ∈ (bOf (xOf p.1)).L})
              ≤ Cardinal.sum (fun _ : {p : Pref // p.1 ≤ n} => (ℵ₀ : Cardinal.{0})) := by
                apply Cardinal.sum_le_sum
                intro p
                exact Cardinal.le_aleph0_iff_set_countable.mpr (List.finite_toSet _).countable
            _ = #{p : Pref // p.1 ≤ n} * ℵ₀ := by simp [Cardinal.sum_const]
        have hmul_le : #{p : Pref // p.1 ≤ n} * ℵ₀ ≤ S.κ (n - 1) := by
          calc #{p : Pref // p.1 ≤ n} * ℵ₀
              ≤ S.κ (n - 1) * ℵ₀ := by gcongr
            _ = S.κ (n - 1) := Cardinal.mul_eq_left (S.κ_uncountable (n - 1)).le
                (S.κ_uncountable (n - 1)).le (by simp)
        exact lt_of_le_of_lt (hJ_le.trans hmul_le) (S.κ_strictMono (by omega : n - 1 < n))
      obtain ⟨gn, hgn⟩ := exists_ge_of_lt_regular (S.κ_reg n) hJ_lt (fun j : J => S.f j.2.1.1 n)
      exact ⟨gn, fun p hp q hq => hgn ⟨⟨p, hp⟩, ⟨q, hq⟩⟩⟩
  choose g hg using hex_g
  obtain ⟨γ, hγ⟩ := S.f_cofinal g
  -- Part 1: D \ H_γ ⊆ range xOf, so #(D \ H_γ) ≤ #Pref ≤ μ < S.lam
  let Dout : Set (SpaceX S) := D \ (Subtype.val ⁻¹' HSet S γ)
  have hDout_sub : Dout ⊆ Set.range (fun p : Pref => (xOf p).1) := by
    rintro y ⟨hyD, hnotH⟩
    have hfin1 : {n : ℕ | y.1 n ≤ (S.f γ n : Factor (S.κ n))}.Finite := Set.not_infinite.mp hnotH
    have hfin2 : {n : ℕ | ¬ g n < S.f γ n}.Finite := Filter.eventually_cofinite.mp hγ
    obtain ⟨m1, hm1⟩ := hfin1.bddAbove
    obtain ⟨m2, hm2⟩ := hfin2.bddAbove
    let m := max (max (m1 + 1) (m2 + 1)) (bOf ⟨y, hyD⟩).r
    have hrm : (bOf ⟨y, hyD⟩).r ≤ m := le_max_right _ _
    let s : PrefAt m := ⟨fun k => y.1 k.1, ⟨⟨y, hyD⟩, hrm, fun _ => rfl⟩⟩
    let p : Pref := ⟨m, s⟩
    refine ⟨p, ?_⟩
    symm
    apply hb_iso (xOf p) y hyD
    refine ⟨fun k => ?_, fun q hqL n hnq => ?_⟩
    · have hkm : k.1 < m := lt_of_lt_of_le k.2 (hxOf_r p)
      have heq : y.1 k.1 = (xOf p).1.1 k.1 := hxOf_eq p ⟨k.1, hkm⟩
      rw [heq]
      exact (hx_in (xOf p)).1 k
    · by_cases hnm : n < m
      · have heq : y.1 n = (xOf p).1.1 n := hxOf_eq p ⟨n, hnm⟩
        rw [heq]
        exact (hx_in (xOf p)).2 q hqL n hnq
      · have hmn : m ≤ n := not_lt.mp hnm
        have h1 : S.f q.1 n ≤ g n := hg n p hmn q hqL
        have h2 : g n < S.f γ n := by
          by_contra hnot
          have : n ≤ m2 := hm2 hnot
          omega
        have h3 : (S.f γ n : Factor (S.κ n)) < y.1 n := by
          by_contra hle
          have : n ≤ m1 := hm1 (not_lt.mp hle)
          omega
        exact lt_trans (WithTop.coe_lt_coe.mpr (lt_of_le_of_lt h1 h2)) h3
  have hDout_lt : #Dout < S.lam := by
    calc #Dout ≤ #(Set.range (fun p : Pref => (xOf p).1)) := Cardinal.mk_le_mk_of_subset hDout_sub
      _ ≤ #Pref := Cardinal.mk_range_le
      _ ≤ μ := hPref_card
      _ < S.lam := S.sup_lt_lam
  -- Part 2: Inject D ∩ H_γ into Pref × List ({β // β < γ} × ℕ)
  let Din : Set (SpaceX S) := D ∩ (Subtype.val ⁻¹' HSet S γ)
  let Iioγ := {β : OrdType S.lam // β < γ}
  let codeOf (x : Din) : Pref × List (Iioγ × ℕ) :=
    let xd : D := ⟨x.1, x.2.1⟩
    let p : Pref := ⟨(bOf xd).r, ⟨fun k => x.1.1 k.1, ⟨xd, le_rfl, fun _ => rfl⟩⟩⟩
    let L' : List (Iioγ × ℕ) := (bOf xd).L.attach.map fun q =>
      (⟨q.1.1, lt_of_mem_HSet_of_mem_BSet S x.2.2 ((hx_in xd).2 q.1 q.2)⟩, q.1.2)
    (p, L')
  have hcode_inj : Function.Injective codeOf := by
    intro x y hEq
    have hpEq : (codeOf x).1 = (codeOf y).1 := congrArg Prod.fst hEq
    have hLEq : (codeOf x).2 = (codeOf y).2 := congrArg Prod.snd hEq
    let xd : D := ⟨x.1, x.2.1⟩
    let yd : D := ⟨y.1, y.2.1⟩
    have hrEq : (bOf xd).r = (bOf yd).r := congrArg Sigma.fst hpEq
    have hvalEq : ∀ k : Fin (bOf xd).r, x.1.1 k.1 = y.1.1 k.1 := by
      intro k
      have hraw : (⟨(bOf xd).r, fun j => x.1.1 j.1⟩ : Σ m : ℕ, ∀ j : Fin m, Factor (S.κ j.1)) =
          ⟨(bOf yd).r, fun j => y.1.1 j.1⟩ :=
        congrArg (fun p : Pref => (⟨p.1, p.2.1⟩ : Σ m : ℕ, ∀ j : Fin m, Factor (S.κ j.1))) hpEq
      exact pref_eq_coord hraw k
    have hLraw : (bOf xd).L = (bOf yd).L := by
      have hmap : ((codeOf x).2).map (fun t => (t.1.1, t.2)) =
          ((codeOf y).2).map (fun t => (t.1.1, t.2)) := congrArg (List.map _) hLEq
      have hsimp : ∀ z : Din,
          ((codeOf z).2).map (fun t => (t.1.1, t.2)) = (bOf ⟨z.1, z.2.1⟩).L := by
        intro z
        simp only [codeOf, List.map_map]
        have : ((fun t : Iioγ × ℕ => (t.1.1, t.2)) ∘ fun q : {q // q ∈ (bOf ⟨z.1, z.2.1⟩).L} =>
            (⟨q.1.1, lt_of_mem_HSet_of_mem_BSet S z.2.2 ((hx_in ⟨z.1, z.2.1⟩).2 q.1 q.2)⟩, q.1.2)) =
            Subtype.val := by
          funext q; rfl
        rw [this, list_attach_map_val]
      rw [hsimp x, hsimp y] at hmap
      exact hmap
    apply Subtype.ext
    symm
    apply hb_iso xd y.1 y.2.1
    refine ⟨fun k => ?_, fun q hqL => ?_⟩
    · rw [← hvalEq k]
      exact (hx_in xd).1 k
    · rw [hLraw] at hqL
      exact (hx_in yd).2 q hqL
  have hDin_lt : #Din < S.lam := by
    have hlam_inf : ℵ₀ ≤ S.lam := S.lam_reg.aleph0_le
    have hIio_lt : #Iioγ < S.lam := card_Iio_ordType γ
    have hpair_lt : #(Iioγ × ℕ) < S.lam := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable ℕ]
      exact Cardinal.mul_lt_of_lt hlam_inf hIio_lt
        (lt_of_lt_of_le (S.κ_uncountable 0) ((hκ_le_μ 0).trans S.sup_lt_lam.le))
    have hlist_lt : #(List (Iioγ × ℕ)) < S.lam :=
      lt_of_le_of_lt (Cardinal.mk_list_le_max _)
        (max_lt (lt_of_lt_of_le (S.κ_uncountable 0) ((hκ_le_μ 0).trans S.sup_lt_lam.le)) hpair_lt)
    have hPref_lt : #Pref < S.lam := lt_of_le_of_lt hPref_card S.sup_lt_lam
    calc #Din ≤ #(Pref × List (Iioγ × ℕ)) := Cardinal.mk_le_of_injective hcode_inj
      _ = #Pref * #(List (Iioγ × ℕ)) := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ < S.lam := Cardinal.mul_lt_of_lt hlam_inf hPref_lt hlist_lt
  -- Conclude #D < S.lam, hence D ⊆ H_δ for some δ, hence closure D ⊆ H_δ is Lindelof
  have hD_lt : #D < S.lam := by
    have hsub : D ⊆ Din ∪ Dout := fun x hx => by
      by_cases hH : x ∈ Subtype.val ⁻¹' HSet S γ
      · exact Or.inl ⟨hx, hH⟩
      · exact Or.inr ⟨hx, hH⟩
    calc #D ≤ #(Din ∪ Dout : Set (SpaceX S)) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #Din + #Dout := Cardinal.mk_union_le _ _
      _ < S.lam := Cardinal.add_lt_of_lt S.lam_reg.aleph0_le hDin_lt hDout_lt
  have hmemH : ∀ x : D, ∃ β : OrdType S.lam, x.1.1 ∈ HSet S β := fun x => mem_iUnion_HSet S x.1
  choose βOf hβOf using hmemH
  obtain ⟨δ, hδ⟩ := exists_ge_of_lt_regular S.lam_reg hD_lt βOf
  have hD_sub : D ⊆ Subtype.val ⁻¹' HSet S δ := fun x hx =>
    HSet_mono S (hδ ⟨x, hx⟩) (hβOf ⟨x, hx⟩)
  have hcl_sub : closure D ⊆ Subtype.val ⁻¹' HSet S δ :=
    closure_minimal hD_sub (HSet_isClosed_X S δ)
  exact (HSet_isLindelof S δ).of_isClosed_subset isClosed_closure hcl_sub

end DiscretelyLindelof466

theorem Conjectures.Cuts.Refute06945d277a70eb7232a3c706 : ¬ (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T3Space X → (∀ D : Set (X), DiscreteTopology D → IsLindelof (closure D)) → LindelofSpace X) := by
  intro h
  obtain ⟨S⟩ := DiscretelyLindelof466.exists_scale
  let _ : TopologicalSpace (DiscretelyLindelof466.SpaceX S) := DiscretelyLindelof466.topX S
  have _ : T35Space (DiscretelyLindelof466.SpaceX S) := DiscretelyLindelof466.t35X S
  exact DiscretelyLindelof466.not_lindelofX S
    (h (DiscretelyLindelof466.SpaceX S) (DiscretelyLindelof466.topX S)
      inferInstance (DiscretelyLindelof466.discrete_closure_isLindelof S))

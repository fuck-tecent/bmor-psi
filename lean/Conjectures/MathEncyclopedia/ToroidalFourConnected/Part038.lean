import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part010
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part023
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part030
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part033
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusStrip
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
def sIdx (n : ℕ) (k : ℤ) : Fin (n + 1) :=
  ⟨(k % ((n : ℤ) + 1)).toNat, by
    have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
    have h1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

lemma sIdx_val (n : ℕ) (k : ℤ) : ((sIdx n k : ℕ) : ℤ) = k % ((n : ℤ) + 1) := by
  have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
  simp [sIdx, Int.toNat_of_nonneg h0]

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

 
def InSec (d : D) : Prop := ∃ i, d ∈ S.sector i

instance : DecidablePred S.InSec := fun _ => Fintype.decidableExistsFintype

 
def secInd (d : D) : ℤ := if S.InSec d then 1 else 0

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)

 

 
def CylStep (p q : D × ℤ × ℤ) : Prop := q = (S.cut.σ p.1, p.2) ∨ q = τ.cover.α p

 
def CylReach : D × ℤ × ℤ → D × ℤ × ℤ → Prop := Relation.ReflTransGen (τ.CylStep S)

 
def SameSV (p q : D × ℤ × ℤ) : Prop := p.2 = q.2 ∧ S.cut.σ.SameCycle p.1 q.1

 

 
abbrev SFace := τ.cover.Face × S.cut.Face

 
def sface (p : D × ℤ × ℤ) : τ.SFace S := (τ.cover.face p, S.cut.face p.1)

 
def SAt (X : τ.SFace S) (p : D × ℤ × ℤ) : Prop := X = τ.sface S p ∨ X = τ.sface S (τ.cover.α p)

 
def SAdj (X Y : τ.SFace S) : Prop :=
  X ≠ Y ∧ ∃ p q, SameSV S p q ∧ τ.SAt S X p ∧ τ.SAt S Y q

lemma SameSV.symm {p q : D × ℤ × ℤ} (h : SameSV S p q) : SameSV S q p := ⟨h.1.symm, h.2.symm⟩

 
def stripGraph : SimpleGraph (τ.SFace S) where
  Adj := τ.SAdj S
  symm := ⟨fun _ _ ⟨hne, p, q, hpq, hX, hY⟩ => ⟨hne.symm, q, p, hpq.symm, hY, hX⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

 
noncomputable def sdist (X Y : τ.SFace S) : ℕ := (τ.stripGraph S).dist X Y

 

 
noncomputable def sPos (k : ℤ) : ℤ × ℤ :=
  (k / ((n : ℤ) + 1)) • τ.curveCls S +
    ∑ i ∈ Finset.range (k % ((n : ℤ) + 1)).toNat, τ.segDisp S (sIdx n i)

 
noncomputable def lGap (k : ℤ) : τ.SFace S := τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))

 
noncomputable def rGap (T : ℤ × ℤ) (k : ℤ) : τ.SFace S := τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T)

 

 
def SLip (ψ : τ.cover.Face → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X.1 - ψ Y.1| ≤ 1

 
def SLip' (ψ : τ.SFace S → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X - ψ Y| ≤ 1

end TorusCoords

end GNW.CMap
end Source_TorusStrip

section Source_TorusFiveDiscQuot
open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm CMap


 

section Prod

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

 
abbrev prodPerm (A : Type*) (f : Perm X) : Perm (X × A) := Equiv.prodCongr f (Equiv.refl A)

lemma prodCongr_refl_pow (f : Perm X) (n : ℕ) (p : X × A) :
    ((prodPerm A f) ^ n) p = ((f ^ n) p.1, p.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

lemma sameCycle_prodCongr_iff (f : Perm X) (p q : X × A) :
    (prodPerm A f).SameCycle p q ↔ f.SameCycle p.1 q.1 ∧ p.2 = q.2 := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨n, hn⟩
    rw [prodCongr_refl_pow] at hn
    have e1 := congrArg Prod.fst hn
    have e2 := congrArg Prod.snd hn
    exact ⟨⟨n, e1⟩, e2⟩
  · rintro ⟨⟨n, hn⟩, h2⟩
    exact ⟨n, by rw [prodCongr_refl_pow, hn, h2]⟩

theorem numCycles_prodCongr_refl (f : Perm X) :
    numCycles (prodPerm A f) = numCycles f * Fintype.card A := by
  classical
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := A), ← Nat.card_prod]
  let Φ : Quotient (SameCycle.setoid (prodPerm A f)) →
      Quotient (SameCycle.setoid f) × A :=
    Quotient.lift (fun p : X × A => (Quotient.mk (SameCycle.setoid f) p.1, p.2))
      (fun p q h => by
        have h' := (sameCycle_prodCongr_iff f p q).1 h
        exact Prod.ext (Quotient.sound h'.1) h'.2)
  apply Nat.card_eq_of_bijective Φ
  constructor
  · intro q q' h
    induction q using Quotient.inductionOn with
    | h p =>
      induction q' using Quotient.inductionOn with
      | h p' =>
        have h' : ((Quotient.mk (SameCycle.setoid f) p.1, p.2) : Quotient (SameCycle.setoid f) × A) =
            (Quotient.mk (SameCycle.setoid f) p'.1, p'.2) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        have h1 : f.SameCycle p.1 p'.1 := Quotient.exact e1
        have h2 : p.2 = p'.2 := e2
        exact Quotient.sound ((sameCycle_prodCongr_iff f p p').2 ⟨h1, h2⟩)
  · rintro ⟨q, a⟩
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ (x, a), rfl⟩

end Prod

 

 
abbrev QA (L : ℕ) := ZMod L × ZMod L

 
def castZ (L : ℕ) (z : ℤ × ℤ) : QA L := ((z.1 : ZMod L), (z.2 : ZMod L))

@[simp] lemma castZ_add (L : ℕ) (z w : ℤ × ℤ) : castZ L (z + w) = castZ L z + castZ L w := by
  simp [castZ]

@[simp] lemma castZ_neg (L : ℕ) (z : ℤ × ℤ) : castZ L (-z) = -castZ L z := by
  simp [castZ]

@[simp] lemma castZ_sub (L : ℕ) (z w : ℤ × ℤ) : castZ L (z - w) = castZ L z - castZ L w := by
  simp [castZ]

@[simp] lemma castZ_zero (L : ℕ) : castZ L 0 = 0 := by simp [castZ]

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) (L : ℕ)
  [NeZero L]

 
def quotα : Perm (D × QA L) where
  toFun p := (M.α p.1, p.2 + castZ L (τ.ω p.1))
  invFun p := (M.α p.1, p.2 + castZ L (τ.ω p.1))
  left_inv p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]
  right_inv p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]

@[simp] lemma quotα_apply (p : D × QA L) :
    quotα τ L p = (M.α p.1, p.2 + castZ L (τ.ω p.1)) := rfl

 
def quotMap : CMap (D × QA L) where
  σ := prodPerm (QA L) M.σ
  α := quotα τ L
  α_α p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]
  α_ne p h := M.α_ne p.1 (congrArg Prod.fst h)

@[simp] lemma quotMap_σ_apply (p : D × QA L) : (quotMap τ L).σ p = (M.σ p.1, p.2) := rfl

@[simp] lemma quotMap_α_apply (p : D × QA L) :
    (quotMap τ L).α p = (M.α p.1, p.2 + castZ L (τ.ω p.1)) := rfl

lemma quotMap_φ_apply (p : D × QA L) :
    (quotMap τ L).φ p = (M.φ p.1, p.2 + castZ L (τ.ω p.1)) := rfl

 

theorem quotMap_numV : (quotMap τ L).numV = M.numV * Fintype.card (QA L) := by
  rw [numV_eq, numV_eq]
  exact numCycles_prodCongr_refl M.σ

theorem quotMap_numE : (quotMap τ L).numE = M.numE * Fintype.card (QA L) := by
  have h1 := (quotMap τ L).two_mul_numE
  have h2 := M.two_mul_numE
  rw [Fintype.card_prod] at h1
  rw [← h2] at h1
  have : 2 * (quotMap τ L).numE = 2 * (M.numE * Fintype.card (QA L)) := by
    rw [h1]; ring
  omega

theorem quotMap_numF : (quotMap τ L).numF = M.numF * Fintype.card (QA L) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  let Θ : Perm (D × QA L) :=
    { toFun := fun p => (p.1, p.2 - castZ L (G p.1))
      invFun := fun p => (p.1, p.2 + castZ L (G p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hcomm : ∀ p, Θ ((quotMap τ L).φ p) = (prodPerm (QA L) M.φ) (Θ p) := by
    rintro ⟨d, a⟩
    simp only [Θ, quotMap_φ_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map,
      Equiv.coe_refl, id_eq, hG, castZ_add]
    congr 1
    abel
  have := numCycles_semiconj (f := prodPerm (QA L) M.φ)
    (g := (quotMap τ L).φ) (ι := Θ) Θ.injective hcomm (fun _ => True)
    (fun x => ⟨fun _ => Θ.surjective x, fun _ => trivial⟩) (fun x h => absurd trivial h)
  rw [numF_eq, numF_eq, ← numCycles_prodCongr_refl M.φ, this]
  simp

theorem quotMap_euler (hM : M.euler = 0) : (quotMap τ L).euler = 0 := by
  unfold euler at hM ⊢
  rw [quotMap_numV, quotMap_numE, quotMap_numF]
  push_cast
  have : ((M.numV : ℤ) - M.numE + M.numF) * Fintype.card (QA L) = 0 := by rw [hM]; ring
  linarith

 

lemma quotMap_step_shift {p q : D × QA L} (h : (quotMap τ L).step p q) (c : QA L) :
    (quotMap τ L).step (p.1, p.2 + c) (q.1, q.2 + c) := by
  rcases h with rfl | rfl
  · left; rfl
  · right
    simp only [quotMap_α_apply]
    ext <;> simp [add_right_comm]

lemma quotMap_reach_shift {p q : D × QA L}
    (h : Relation.ReflTransGen (quotMap τ L).step p q) (c : QA L) :
    Relation.ReflTransGen (quotMap τ L).step (p.1, p.2 + c) (q.1, q.2 + c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (quotMap_step_shift τ L hst c)

lemma quotMap_lift_reach {d e : D} (h : Relation.ReflTransGen M.step d e) (a : QA L) :
    ∃ b, Relation.ReflTransGen (quotMap τ L).step (d, a) (e, b) := by
  induction h with
  | refl => exact ⟨a, Relation.ReflTransGen.refl⟩
  | @tail u v _ hst ih =>
    obtain ⟨b, hb⟩ := ih
    rcases hst with rfl | rfl
    · exact ⟨b, hb.tail (Or.inl rfl)⟩
    · exact ⟨b + castZ L (τ.ω u), hb.tail (Or.inr rfl)⟩

 
def detQ (u w : QA L) : ZMod L := u.1 * w.2 - u.2 * w.1

lemma detQ_castZ (v w : ℤ × ℤ) : detQ L (castZ L v) (castZ L w) = ((det v w : ℤ) : ZMod L) := by
  simp [detQ, castZ, det]

lemma cramer (u w c : QA L) : detQ L c w • u + detQ L u c • w = detQ L u w • c := by
  ext <;> simp [detQ] <;> ring

theorem quotMap_connected (hM : M.Connected) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)))
    (h₁ : Relation.ReflTransGen (quotMap τ L).step (d₁, 0) (d₁, castZ L v₁))
    (h₂ : Relation.ReflTransGen (quotMap τ L).step (d₂, 0) (d₂, castZ L v₂)) :
    (quotMap τ L).Connected := by
  set R := Relation.ReflTransGen (quotMap τ L).step with hR
  
  have hgen : ∀ (d₀ : D) (v : ℤ × ℤ), R (d₀, 0) (d₀, castZ L v) →
      ∀ (e : D) (a : QA L), R (e, a) (e, a + castZ L v) := by
    intro d₀ v hv e a
    obtain ⟨δ, hδ⟩ := quotMap_lift_reach τ L (hM e d₀) a
    have h1 := quotMap_reach_shift τ L hv δ
    simp only [zero_add] at h1
    have h2 := quotMap_reach_shift τ L ((quotMap τ L).reflTransGen_symm hδ) (castZ L v)
    simp only at h2
    rw [add_comm (castZ L v) δ] at h1
    exact (hδ.trans h1).trans h2
  have hmul : ∀ (e : D) (a : QA L) (n m : ℕ),
      R (e, a) (e, a + n • castZ L v₁ + m • castZ L v₂) := by
    intro e a n m
    induction n with
    | zero =>
      induction m with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.trans ?_
        have := hgen d₂ v₂ h₂ e (a + 0 • castZ L v₁ + m • castZ L v₂)
        rwa [succ_nsmul, ← add_assoc] at *
    | succ n ih =>
      refine ih.trans ?_
      have := hgen d₁ v₁ h₁ e (a + n • castZ L v₁ + m • castZ L v₂)
      have e1 : a + n • castZ L v₁ + m • castZ L v₂ + castZ L v₁ =
          a + (n + 1) • castZ L v₁ + m • castZ L v₂ := by rw [succ_nsmul]; abel
      rwa [e1] at this
  have hall : ∀ (e : D) (a b : QA L), R (e, a) (e, b) := by
    intro e a b
    have hu := hdet
    rw [← detQ_castZ] at hu
    set u := castZ L v₁
    set w := castZ L v₂
    set D₀ := detQ L u w
    set c := b - a
    set s := detQ L c w * hu.unit⁻¹
    set t := detQ L u c * hu.unit⁻¹
    have hc : s.val • u + t.val • w = c := by
      have h1 : (s.val : ZMod L) = s := ZMod.natCast_zmod_val s
      have h2 : (t.val : ZMod L) = t := ZMod.natCast_zmod_val t
      have e1 : s.val • u = s • u := by
        ext <;> simp [nsmul_eq_mul, h1]
      have e2 : t.val • w = t • w := by
        ext <;> simp [nsmul_eq_mul, h2]
      rw [e1, e2]
      have hcr := cramer L u w c
      have hD : (hu.unit⁻¹ : (ZMod L)ˣ).val * D₀ = 1 := hu.val_inv_mul
      calc s • u + t • w = (hu.unit⁻¹ : (ZMod L)ˣ).val • (detQ L c w • u + detQ L u c • w) := by
            simp only [s, t, smul_add, smul_smul, mul_comm]
        _ = c := by rw [hcr, smul_smul, hD, one_smul]
    have := hmul e a s.val t.val
    rwa [add_assoc, hc, add_sub_cancel] at this
  intro p q
  obtain ⟨b, hb⟩ := quotMap_lift_reach τ L (hM p.1 q.1) p.2
  exact hb.trans (hall q.1 b q.2)

theorem quotMap_psi (hM : M.IsTorus) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)))
    (h₁ : Relation.ReflTransGen (quotMap τ L).step (d₁, 0) (d₁, castZ L v₁))
    (h₂ : Relation.ReflTransGen (quotMap τ L).step (d₂, 0) (d₂, castZ L v₂)) :
    psi (quotMap τ L).σ (quotMap τ L).α = -2 := by
  have hc := quotMap_connected τ L hM.1 hdet h₁ h₂
  have : Nonempty (D × QA L) := ⟨(d₁, 0)⟩
  have h1 := ((quotMap τ L).connected_iff_numComponents_eq_one).1 hc
  rw [psi_cmap, quotMap_euler τ L hM.2, h1]
  norm_num

 
lemma quotMap_noLoop (hloop : ∀ d, ¬ M.σ.SameCycle d (M.α d)) (p : D × QA L) :
    ¬ (quotMap τ L).σ.SameCycle p ((quotMap τ L).α p) := by
  intro h
  exact hloop p.1 ((sameCycle_prodCongr_iff M.σ p ((quotMap τ L).α p)).1 h).1

end FiveDisc

end GNW
end Source_TorusFiveDiscQuot

section Source_TorusFiveDiscShape
open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

 
noncomputable def base (i : ℤ) : Rg.X := Classical.choose (Fr.exists_up i)

lemma row_base (i : ℤ) : Rg.row (Fr.base i) = i :=
  (Classical.choose_spec (Classical.choose_spec (Fr.exists_up i))).1

end CoverFrame

 
structure Shape (Fr : CoverFrame Rg G) where
  r₁ : ℤ
  h : ℕ
  hh : 1 ≤ h
  p : ℤ → Rg.X
  q : ℤ → Rg.X
  eb : Rg.X
  et : Rg.X
   
  be : Bool
  te : Bool
  R : Finset Rg.X
  hp : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (p i) = i
  hq : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (q i) = i
  hpq : ∀ i, r₁ ≤ i → i < r₁ + h → 0 < Rg.dist (p i) (q i)
  heb : Rg.row eb = r₁ - 1
  het : Rg.row et = r₁ + h
  hR : ∀ u, u ∈ R ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ (r₁ ≤ Rg.row u ∧
    Rg.row u < r₁ + h ∧ 0 ≤ Rg.dist (p (Rg.row u)) u ∧ 0 ≤ Rg.dist u (q (Rg.row u)))
  conn : ∀ u ∈ R, ∀ w ∈ R, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Fr.adj a b) u w

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

 

 
def mid (e : ℕ) : ℤ := Sh.r₁ - 1 + e

 
noncomputable def refL (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.p i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else Fr.base i

lemma row_refL (i : ℤ) : Rg.row (Sh.refL i) = i := by
  unfold refL
  split_ifs with h1 h2 h3
  · exact Sh.hp i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · exact Fr.row_base i

 
noncomputable def leftE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 1 + k) (leftE k).2
      (Sh.refL (Sh.r₁ + k)))

lemma leftE_zero : Sh.leftE 0 = Classical.choose (Fr.exists_far_left (Sh.r₁ - 2)
    (Fr.base (Sh.r₁ - 2)) (Sh.refL (Sh.r₁ - 1))) := by rw [leftE]

lemma leftE_succ (k : ℕ) : Sh.leftE (k + 1) = Classical.choose (Fr.exists_far_left
    (Sh.r₁ - 1 + k) (Sh.leftE k).2 (Sh.refL (Sh.r₁ + k))) := by rw [leftE]

lemma leftE_spec (k : ℕ) : Rg.row (Sh.leftE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.leftE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.leftE k).1 (Sh.leftE k).2 ∧
    0 < Rg.dist (Sh.leftE k).2 (Sh.refL (Sh.r₁ - 1 + k)) := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
    rw [leftE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refL]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
      (Sh.refL (Sh.r₁ + k)))
    rw [leftE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refL]; ring)
      convert h using 3
      push_cast; ring

lemma leftE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.leftE (k + 1)).1 (Sh.leftE k).2 := by
  have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
    (Sh.refL (Sh.r₁ + k)))
  rw [leftE_succ]
  exact this.2.2.2.1 (Sh.leftE_spec k).2.1

 
noncomputable def refR (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.q i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else if i = Sh.r₁ + Sh.h + 1 then (Sh.leftE (Sh.h + 2)).2
  else Fr.base i

lemma row_refR (i : ℤ) : Rg.row (Sh.refR i) = i := by
  unfold refR
  split_ifs with h1 h2 h3 h4
  · exact Sh.hq i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · rw [(Sh.leftE_spec _).2.1, h4]; push_cast; ring
  · exact Fr.row_base i

 
noncomputable def rightE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 1 + k) (rightE k).2
      (Sh.refR (Sh.r₁ + k)))

lemma rightE_zero : Sh.rightE 0 = Classical.choose (Fr.exists_far_right (Sh.r₁ - 2)
    (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1))) := by rw [rightE]

lemma rightE_succ (k : ℕ) : Sh.rightE (k + 1) = Classical.choose (Fr.exists_far_right
    (Sh.r₁ - 1 + k) (Sh.rightE k).2 (Sh.refR (Sh.r₁ + k))) := by rw [rightE]

lemma rightE_spec (k : ℕ) : Rg.row (Sh.rightE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.rightE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.rightE k).1 (Sh.rightE k).2 ∧
    0 < Rg.dist (Sh.refR (Sh.r₁ - 1 + k)) (Sh.rightE k).2 := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
      (Sh.refR (Sh.r₁ - 1)))
    rw [rightE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refR]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
      (Sh.refR (Sh.r₁ + k)))
    rw [rightE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refR]; ring)
      convert h using 3
      push_cast; ring

lemma rightE_lo0 : 0 ≤ Rg.dist (Sh.leftE 0).1 (Sh.rightE 0).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
    (Sh.refR (Sh.r₁ - 1)))
  rw [rightE_zero]
  exact this.2.2.2.1 (by rw [(Sh.leftE_spec 0).1]; simp)

lemma rightE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.rightE k).2 (Sh.rightE (k + 1)).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
    (Sh.refR (Sh.r₁ + k)))
  rw [rightE_succ]
  exact this.2.2.2.1 (Sh.rightE_spec k).2.1

 

lemma refL_eb : Sh.refL (Sh.r₁ - 1) = Sh.eb := by
  unfold refL; rw [if_neg (by omega), if_pos rfl]

lemma refR_eb : Sh.refR (Sh.r₁ - 1) = Sh.eb := by
  unfold refR; rw [if_neg (by omega), if_pos rfl]

lemma refL_et : Sh.refL (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refL; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]

lemma refR_et : Sh.refR (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refR; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]

lemma refL_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refL i = Sh.p i := by
  unfold refL; rw [if_pos ⟨h1, h2⟩]

lemma refR_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refR i = Sh.q i := by
  unfold refR; rw [if_pos ⟨h1, h2⟩]

lemma refL_refR (e : ℕ) (he : e ≤ Sh.h + 1) :
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, refL_eb, refR_eb, RowGraph.dist_self]
  · by_cases hle : e ≤ Sh.h
    · rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
      exact (Sh.hpq _ (by omega) (by omega)).le
    · rw [show Sh.r₁ - 1 + (e : ℤ) = Sh.r₁ + Sh.h by omega, refL_et, refR_et, RowGraph.dist_self]

lemma mid_row_refL (e : ℕ) : Rg.row (Sh.refL (Sh.mid e)) = Sh.mid e := Sh.row_refL _

 
lemma hi_lt (e : ℕ) : 0 < Rg.dist (Sh.leftE e).2 (Sh.refL (Sh.mid e)) := (Sh.leftE_spec e).2.2.2

 
lemma refR_lt (e : ℕ) : 0 < Rg.dist (Sh.refR (Sh.mid e)) (Sh.rightE e).2 := (Sh.rightE_spec e).2.2.2

 

 
noncomputable def piece (k : ℕ) : List Rg.X :=
  if k ≤ Sh.h + 1 then Rg.rpList (Sh.leftE k).2 (Sh.leftE (k + 1)).1
  else if k = Sh.h + 2 then Rg.rpList (Sh.leftE (Sh.h + 2)).2 (Sh.rightE (Sh.h + 2)).2
  else if k ≤ 2 * Sh.h + 4 then Rg.rpList (Sh.rightE (2 * Sh.h + 5 - k)).1
    (Sh.rightE (2 * Sh.h + 4 - k)).2
  else Rg.rpList (Sh.rightE 0).1 (Sh.leftE 0).1

 
noncomputable def ringL : List Rg.X := catUpTo Sh.piece (2 * Sh.h + 6)

lemma piece_ne_nil (k : ℕ) : Sh.piece k ≠ [] := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_ne_nil _ _

 
lemma mem_piece_left {k : ℕ} (hk : k ≤ Sh.h + 1) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid k ∧ 0 ≤ Rg.dist x (Sh.leftE k).2 := by
  unfold piece at hx
  rw [if_pos hk] at hx
  have hr : Rg.row (Sh.leftE k).2 = Rg.row (Sh.leftE (k + 1)).1 := by
    rw [(Sh.leftE_spec k).2.1, (Sh.leftE_spec (k + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.leftE_lo k
  have hanti := RowGraph.dist_antisymm hr
  have hanti2 := RowGraph.dist_antisymm (g := (Sh.leftE k).2) (h := x) hxr.symm
  refine ⟨by rw [hxr, (Sh.leftE_spec k).2.1]; rfl, ?_⟩
  omega

 
lemma mem_piece_right {k : ℕ} (hk1 : Sh.h + 3 ≤ k) (hk2 : k ≤ 2 * Sh.h + 4) {x : Rg.X}
    (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid (2 * Sh.h + 4 - k) ∧ 0 ≤ Rg.dist (Sh.rightE (2 * Sh.h + 4 - k)).2 x := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_pos hk2] at hx
  have he : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
  rw [he] at hx
  set e := 2 * Sh.h + 4 - k
  have hr : Rg.row (Sh.rightE (e + 1)).1 = Rg.row (Sh.rightE e).2 := by
    rw [(Sh.rightE_spec e).2.1, (Sh.rightE_spec (e + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.rightE_lo e
  have hanti := RowGraph.dist_antisymm hr
  have hsum := RowGraph.dist_add (g := (Sh.rightE e).2) (h := (Sh.rightE (e + 1)).1) (h' := x)
    hr.symm hxr.symm
  refine ⟨by rw [hxr, (Sh.rightE_spec (e + 1)).1]; unfold mid; push_cast; ring, ?_⟩
  omega

 
lemma mem_piece_top {x : Rg.X} (hx : x ∈ Sh.piece (Sh.h + 2)) : Rg.row x = Sh.r₁ + Sh.h + 1 := by
  unfold piece at hx
  rw [if_neg (by omega), if_pos rfl] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.leftE_spec _).2.1]; push_cast; ring

lemma mem_piece_bot {x : Rg.X} (hx : x ∈ Sh.piece (2 * Sh.h + 5)) : Rg.row x = Sh.r₁ - 2 := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.rightE_spec 0).1]; simp

 
lemma mem_ringL_mid {x : Rg.X} (hx : x ∈ Sh.ringL) {e : ℕ} (he : e ≤ Sh.h + 1)
    (hr : Rg.row x = Sh.mid e) :
    0 ≤ Rg.dist x (Sh.leftE e).2 ∨ 0 ≤ Rg.dist (Sh.rightE e).2 x := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · obtain ⟨hr', hd⟩ := Sh.mem_piece_left h1 hxk
    have : k = e := by unfold mid at hr hr'; omega
    subst this; exact Or.inl hd
  · by_cases h2 : k = Sh.h + 2
    · subst h2
      have := Sh.mem_piece_top hxk
      unfold mid at hr; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · obtain ⟨hr', hd⟩ := Sh.mem_piece_right (by omega) h3 hxk
        have : 2 * Sh.h + 4 - k = e := by unfold mid at hr hr'; omega
        rw [this] at hd; exact Or.inr hd
      · have : k = 2 * Sh.h + 5 := by omega
        subst this
        have := Sh.mem_piece_bot hxk
        unfold mid at hr; omega

 
lemma mem_ringL_row {x : Rg.X} (hx : x ∈ Sh.ringL) :
    Sh.r₁ - 2 ≤ Rg.row x ∧ Rg.row x ≤ Sh.r₁ + Sh.h + 1 := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · have := (Sh.mem_piece_left h1 hxk).1; unfold mid at this; omega
  · by_cases h2 : k = Sh.h + 2
    · subst h2; have := Sh.mem_piece_top hxk; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · have := (Sh.mem_piece_right (by omega) h3 hxk).1; unfold mid at this; omega
      · have : k = 2 * Sh.h + 5 := by omega
        subst this; have := Sh.mem_piece_bot hxk; omega

 

 
lemma mem_R {u : Rg.X} (hu : u ∈ Sh.R) : ∃ e, e ≤ Sh.h + 1 ∧ Rg.row u = Sh.mid e ∧
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧ 0 ≤ Rg.dist u (Sh.refR (Sh.mid e)) := by
  have hh := Sh.hh
  rcases (Sh.hR u).1 hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨0, by omega, by rw [Sh.heb]; unfold mid; simp, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
  · refine ⟨Sh.h + 1, le_refl _, by rw [Sh.het]; unfold mid; push_cast; ring, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = Rg.row u - Sh.r₁ + 1 := ⟨(Rg.row u - Sh.r₁ + 1).toNat,
      Int.toNat_of_nonneg (by omega)⟩
    have hm : Sh.mid e = Rg.row u := by unfold mid; omega
    refine ⟨e, by omega, hm.symm, ?_, ?_⟩
    · unfold refL; rw [hm, if_pos ⟨h1, h2⟩]; exact h3
    · unfold refR; rw [hm, if_pos ⟨h1, h2⟩]; exact h4

lemma ringL_disj_R {x : Rg.X} (hx : x ∈ Sh.ringL) (hR : x ∈ Sh.R) : False := by
  obtain ⟨e, he, hr, h1, h2⟩ := Sh.mem_R hR
  have hrL := Sh.mid_row_refL e
  have hrR := Sh.row_refR (Sh.mid e)
  rcases Sh.mem_ringL_mid hx he hr with hd | hd
  · 
    have hHi := Sh.hi_lt e
    have hrHi : Rg.row (Sh.leftE e).2 = Sh.mid e := (Sh.leftE_spec e).2.1
    have := RowGraph.dist_add (g := x) (h := (Sh.leftE e).2) (h' := Sh.refL (Sh.mid e))
      (hr.trans hrHi.symm) (hrHi.trans hrL.symm)
    have := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := x) (hrL.trans hr.symm)
    omega
  · have hHi := Sh.refR_lt e
    have hrHi : Rg.row (Sh.rightE e).2 = Sh.mid e := (Sh.rightE_spec e).2.1
    have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2) (h' := x)
      (hrR.trans hrHi.symm) (hrHi.trans hr.symm)
    have := RowGraph.dist_antisymm (g := x) (h := Sh.refR (Sh.mid e)) (hr.trans hrR.symm)
    omega

end Shape

end GNW.Five
end Source_TorusFiveDiscShape

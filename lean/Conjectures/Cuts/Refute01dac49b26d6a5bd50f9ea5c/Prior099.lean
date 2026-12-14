import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior004
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior006
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior097
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior098

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter Arith

def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)

def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False

end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.Probe.Local
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Function

def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y

namespace Board

section
variable (B : Board)

abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)

def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end

namespace Packet

variable {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)

def tooth (σ : Γ) (x : B.M) (r : ZMod q) : B.I none → ZMod q :=
  r • P.d σ x + r ^ 2 • P.b σ x

def foam (σ : Γ) (i : B.Island) (t : B.M → ZMod q) : B.I i → ZMod q :=
  Option.rec (motive := fun j => B.I j → ZMod q)
    (∑ x, P.tooth σ x (t x)) (fun _ => 0) i

def tests (σ : Γ) (k : B.Slot) (z : B.Tag q) (i : B.Island) :
    B.I i → ZMod q :=
  B.push i k z.1 + P.foam σ i z.2

def fRows : Submodule (ZMod q) (B.W → ZMod q) :=
  Submodule.pi {w | w ∉ P.F} (fun _ => ⊥)

def imageF (k : B.Slot) := P.fRows.map (B.pL q k none)

theorem inF {k} {r : B.I none → ZMod q} (h : B.InF P.F k r) : r ∈ P.imageF k :=
  h

def lin : (B.M → ZMod q) →ₗ[ZMod q] (B.I none → ZMod q) where
  toFun t := ∑ x, t x • P.d 1 x
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]

theorem foam_mod (k) (t : B.M → ZMod q) :
    P.foam 1 none t - P.lin t ∈ P.imageF k := by
  change (∑ x, (t x • P.d 1 x + _)) - ∑ x, t x • P.d 1 x ∈ _
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (P.inF (P.absorbed_A k x))

theorem tests_shiftable (k : B.Slot) : Shiftable (P.tests 1 k) := by
  intro y
  obtain ⟨w, hw⟩ := P.surj_B k (fun i => y (some i))
  let r := y none - B.pL q k none w
  obtain ⟨t, ht⟩ := P.fill_A k r
  have ht' : r - P.lin t ∈ P.imageF k := P.inF ht
  have corr (s) : r + P.foam 1 none s - P.foam 1 none (s+t) ∈ P.imageF k := by
    convert (P.imageF k).sub_mem ((P.imageF k).add_mem ht' (P.foam_mod k s))
      (P.foam_mod k (s+t)) using 1
    rw [map_add]
    abel
  choose v hv hc using corr
  refine ⟨{
    toFun z := (z.1 + (w + v z.2), z.2+t)
    invFun z := (z.1 - (w + v (z.2-t)), z.2-t)
    left_inv _ := by simp
    right_inv _ := by simp
  }, ?_⟩
  rintro ⟨a,s⟩
  funext i
  change B.pL q k i (a + (w + v s)) + P.foam 1 i (s+t) =
    B.pL q k i a + P.foam 1 i s + y i
  rw [map_add, map_add]
  cases i with
  | none =>
    rw [hc]
    unfold r
    abel
  | some i =>
    have hc₁ : B.pL q k (some i) w = _ := hw i
    have hc₂ : B.pL q k (some i) (v s) = 0 := P.zero_B k _ (hv s) i
    rw [hc₁, hc₂]
    simp only [foam, add_zero]

section linear
open Submodule
open Module (finrank)

variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]

theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)

theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from ite_eq_right e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩

omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2

end linear

theorem rank_fRows [Fact q.Prime] : Module.finrank (ZMod q) P.fRows = P.F.card := by
  let e : P.fRows ≃ₗ[ZMod q] (P.F → ZMod q) := {
    toFun v x := v.1 x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := ⟨fun w => if h : w ∈ P.F then a ⟨w,h⟩ else 0, by
      intro w hw
      exact dite_eq_right hw⟩
    left_inv v := by
      ext w
      by_cases h : w ∈ P.F
      · exact dite_eq_left h
      · exact (dite_eq_right h).trans (Eq.symm (v.2 w h))
    right_inv a := funext fun w => dite_eq_left w.2
  }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

abbrev Rack (q n : ℕ) := Fin n → ZMod q

open Module (finrank) in
theorem grow_F [Fact q.Prime] {e f : ℕ} (hq : B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) :
    ∃ (R : Submodule (ZMod q) (B.W → ZMod q))
      (l : (R × Rack q e × Rack q f) ≃ₗ[ZMod q] (B.W → ZMod q)),
      (∀ k y, ∃ a b, B.pL q k none (l (0,a,b)) = y) ∧
      (∀ v, v ∈ P.fRows ↔ ∃ b, l (0,0,b) = v) := by
  have hq' : Nat.card B.Slot < Nat.card (ZMod q) := by rwa [Nat.card_fin, Nat.card_zmod]
  have hf' := P.rank_fRows.trans hf
  have hV' : finrank (ZMod q) P.fRows + e ≤ finrank (ZMod q) (B.W → ZMod q) := by
    rwa [hf', Module.finrank_pi, ← Nat.card_eq_fintype_card]
  have hA k : finrank (ZMod q) (B.I none → ZMod q) ≤
      finrank (ZMod q) (P.imageF k) + e := by
    have h : P.imageF k ⊔ P.lin.range = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := P.fill_A k y
      exact Submodule.mem_sup.mpr
        ⟨y - P.lin t, P.inF ht, P.lin t, ⟨_,rfl⟩, sub_add_cancel ..⟩
    have hsum := (P.imageF k).finrank_sup_add_finrank_inf_eq P.lin.range
    rw [h, finrank_top] at hsum
    have hle := P.lin.finrank_range_le
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, he] at hle
    omega
  obtain ⟨D,hD,hd,hg⟩ := grow (fun k => B.pL q k none) P.surj_A hq' P.fRows e hV' hA
  obtain ⟨R,l,hl,hl'⟩ := splitFlag _ _ hD e f hf' hd
  refine ⟨R,l,fun k y => ?_,hl'⟩
  have : y ∈ D.map (B.pL q k none) := by rw [hg]; exact trivial
  obtain ⟨v,hv,rfl⟩ := this
  obtain ⟨a,b,rfl⟩ := hl v hv
  exact ⟨a,b,rfl⟩

open scoped Classical in
def win (σ : Γ) (x : B.M) : ℝ := if P.Good σ x then 1 else 0

structure SplitBit (σ : Γ) (x : B.M) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  dec : C → D → ZMod q
  surj (y) : ∃ c d, dec c d = y
  diff (c d d' k) :
    P.tooth σ x (dec c d) - P.tooth σ x (dec c d') ∈ P.imageF k
  cost : logCard C + logCard D ≤ logCard (ZMod q) + 2 / q
  hidden : logCard D = P.win σ x * Real.log 2

local instance {σ : Γ} {x : B.M} (a : P.SplitBit σ x) : Fintype a.C := a.finC
local instance {σ : Γ} {x : B.M} (a : P.SplitBit σ x) : Nonempty a.C := a.neC
local instance {σ : Γ} {x : B.M} (a : P.SplitBit σ x) : Fintype a.D := a.finD
local instance {σ : Γ} {x : B.M} (a : P.SplitBit σ x) : Nonempty a.D := a.neD

theorem tooth_transfer (σ : Γ) (x : B.M) (a r r' : ZMod q) (k : B.Slot)
    (ha : B.InF P.F k (P.d σ x + a • P.b σ x)) (hr : r = r' ∨ r+r' = a) :
    P.tooth σ x r - P.tooth σ x r' ∈ P.imageF k := by
  rcases hr with rfl | rfl
  · rw [sub_self]; exact Submodule.zero_mem _
  convert (P.imageF k).smul_mem (r - r') (P.inF ha) using 1
  rw [tooth, tooth, smul_add, smul_smul, mul_comm (r-r'), ← sq_sub_sq,
    sub_smul, sub_smul]
  abel

def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val

theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩

theorem branch_cost [NeZero q] :
    logCard (Fin (q/2+1)) + logCard Bool ≤ logCard (ZMod q) + 2 / q := by
  rw [← logCard_prod, logCard_zmod, logCard_eq_log_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ Real.log (q+2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (q/2+1)*2 ≤ q+2 by omega)
    _ ≤ _ := by
      rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hq.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self hq.ne', add_sub_cancel_left]

theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl

theorem splitBit [Fact q.Prime] (hq : 2 < q) (σ : Γ) (x : B.M) :
    Nonempty (P.SplitBit σ x) := by
  by_cases h : P.Good σ x
  · obtain ⟨a, ha⟩ := id h
    have : NeZero (2 : ZMod q) := ⟨by
      have := ZMod.val_natCast_of_lt hq
      rw [Nat.cast_ofNat] at this
      intro e
      simp [e] at this⟩
    exact ⟨{
      C := Fin (q/2+1)
      D := Bool
      dec := branch (a/2)
      surj := branch_surj _
      diff c d d' k := P.tooth_transfer _ _ a _ _ k (ha k) (by
        exact (branch_flip (a/2) c d d').imp_right fun ht => ht.trans (add_halves a))
      cost := branch_cost
      hidden := by rw [win, ite_eq_left h, logCard_eq_log_fintype_card]; simp
    }⟩
  · exact ⟨{
      C := ZMod q
      D := Unit
      dec c _ := c
      surj y := ⟨y, (), rfl⟩
      diff _ _ _ _ := by rw [sub_self]; exact Submodule.zero_mem _
      cost := by rw [logCard_unit]; gcongr; positivity
      hidden := by rw [win, ite_eq_right h, zero_mul, logCard_unit]
    }⟩

structure Codec (e f : ℕ) (σ : Γ) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  c : B.Tag q → C
  d : B.Tag q → D
  E : B.Tag q → Rack q e
  F : B.Tag q → Rack q f
  μ : B.Slot → C → Rack q e
  ν : B.Slot → C → D → Rack q f
  inj {z z'} : c z = c z' → d z = d z' → E z = E z' → F z = F z' → z = z'
  front (k z z') :
    E z + μ k (c z) = E z' + μ k (c z') →
    F z + ν k (c z) (d z) = F z' + ν k (c z') (d z') →
    P.tests σ k z none = P.tests σ k z' none
  back (i k z z') :
    c z = c z' → E z = E z' →
    P.tests σ k z (some i) = P.tests σ k z' (some i)
  cost :
    logCard C + logCard D + logCard (Rack q e) + logCard (Rack q f) ≤
      logCard (B.Tag q) + Nat.card B.M * (2 / q)
  hidden : logCard D = (∑ x, P.win σ x) * Real.log 2

instance {e f : ℕ} {σ : Γ} (a : P.Codec e f σ) : Fintype a.C := a.finC
instance {e f : ℕ} {σ : Γ} (a : P.Codec e f σ) : Nonempty a.C := a.neC
instance {e f : ℕ} {σ : Γ} (a : P.Codec e f σ) : Fintype a.D := a.finD
instance {e f : ℕ} {σ : Γ} (a : P.Codec e f σ) : Nonempty a.D := a.neD

theorem codec [Fact q.Prime] {e f : ℕ} (hq : max 2 B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) (σ : Γ) :
    Nonempty (P.Codec e f σ) := by
  classical
  obtain ⟨R,l,hD,hF⟩ := P.grow_F (max_lt_iff.mp hq).2 he hf hV
  let L x := Classical.choice (P.splitBit (max_lt_iff.mp hq).1 σ x)
  let C' := (x : B.M) → (L x).C
  let C := R × C'
  let D := (x : B.M) → (L x).D

  choose code bit section_eq using fun x => (L x).surj
  let c (z : B.Tag q) : C := ((l.symm z.1).1, fun x => code x (z.2 x))
  let d (z : B.Tag q) : D := fun x => bit x (z.2 x)
  let E (z : B.Tag q) := (l.symm z.1).2.1
  let F (z : B.Tag q) := (l.symm z.1).2.2
  let dec (s : C) (t : D) := fun x => (L x).dec (s.2 x) (t x)
  have tag₁ z : l ((c z).1, E z, F z) = z.1 := l.apply_symm_apply _
  have tag₂ z : dec (c z) (d z) = z.2 := funext fun x => section_eq x _

  let base : D := Classical.ofNonempty
  have mask k (s : C) : ∃ a, ∀ t, ∃ b,
      B.pL q k none (l (-s.1,a,b)) = P.foam σ none (dec s t) := by
    obtain ⟨a,b₀,h₀⟩ := hD k (P.foam σ none (dec s base)
      - B.pL q k none (l (-s.1,0,0)))
    refine ⟨a, fun t => ?_⟩
    have hi : P.foam σ none (dec s t) - P.foam σ none (dec s base) ∈ P.imageF k := by
      simp only [foam, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => (L x).diff _ _ _ k
    obtain ⟨v,hv,h₁⟩ := hi
    obtain ⟨b₁,rfl⟩ := (hF v).mp hv
    refine ⟨b₀ + b₁, ?_⟩
    have ht : (-s.1,a,b₀+b₁) = (-s.1,0,0) + (0,a,b₀) + (0,0,b₁) := by simp
    rw [ht, map_add, map_add, map_add, map_add, h₀, h₁]
    abel
  choose μ hμ using mask
  choose ν hν using hμ
  have front k z : P.tests σ k z none =
      B.pL q k none (l (0,E z + μ k (c z), F z + ν k (c z) (d z))) := by
    change B.pL q k none z.1 + P.foam σ none z.2 = _
    rw [← tag₁ z, ← tag₂ z, ← hν, ← map_add, ← map_add]
    simp

  refine ⟨{
    C := C
    D := D
    c := c
    d := d
    E := E
    F := F
    μ := μ
    ν := ν
    inj := by
      intro z z' hc hd hE hF'
      apply Prod.ext
      · rw [← tag₁ z, hc, hE, hF', tag₁]
      · rw [← tag₂ z, hc, hd, tag₂]
    front := fun k z z' ha hb => by rw [front, front, ha, hb]
    back := fun i k z z' hc hE => by
      have hf' : z.1 - z'.1 ∈ P.fRows := by
        rw [← tag₁ z, ← tag₁ z', hc, hE, ← map_sub, hF]
        exact ⟨F z - F z', by simp⟩
      have h : B.pL q k (some i) (z.1 - z'.1) = 0 := P.zero_B k _ hf' i
      change B.pL q k (some i) z.1 + 0 = B.pL q k (some i) z'.1 + 0
      rw [map_sub, sub_eq_zero] at h
      rw [h]
    cost := ?_
    hidden := by
      rw [logCard_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (L x).hidden
  }⟩
  have u : logCard C' + logCard D ≤ logCard (B.M → ZMod q) + Nat.card B.M * (2 / q) := by
    rw [logCard_pi, logCard_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x _ => (L x).cost).trans ?_
    simp [logCard_fun, Nat.card_eq_fintype_card]
  rw [logCard_prod, logCard_prod, ← logCard_congr l.toEquiv, logCard_prod, logCard_prod]
  linarith only [u]

end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)

lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl

lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)

@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]

lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)

lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]

lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c

lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]

lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_monomial, hne, hz]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]

def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp

lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (ite_eq_right h)⟩

variable {out inp f}

lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)

lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))

lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)

lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]

lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm

lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl

lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i

lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec, add_assoc]

lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]

@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]

lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]

lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]

@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff]

@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]

lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff, coeff_X, coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]

lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp

lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p

end affine

lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))

lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m

lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)

lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl

@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]

lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]

lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]

lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]

lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp

lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n

lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]

lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h

lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

variable {d} [Finite τ]

lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm

lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]

end affMat

section Weight

lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h

variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)

lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

variable [Preorder W] [IsOrderedAddMonoid W]

lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h

lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h

lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h

end Weight

end OAI.NumberTheory.Transcendence.PolyAction

namespace OAI.NumberTheory.Transcendence.AGL

open Matrix PolyAction

variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)

def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }

lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl

lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)

lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ

lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x

open MvPolynomial (aeval X)

variable (ι) in

def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))

lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp

lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)

variable (ι) in

def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))

lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp

lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)

end OAI.NumberTheory.Transcendence.AGL
end
end
end

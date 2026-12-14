import Conjectures.Goldbach.Ogp14SixEnergy.Part5Image
import Conjectures.Goldbach.Ogp14SixEnergy.Part6Different

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields

def Covered (S : Space) : Prop :=
  ∃ a b : S.X, ∀ x : S.X, ∃ σ : GQ, S.ρ σ x = a ∨ S.ρ σ x = b

namespace Kummer
variable {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)

lemma row_constant (hi : NoLine L) {f : Cov l.val} {a : Fin 6 → ZMod l.val}
    (ha : ∀ σ, Pure L σ → f.val (row L a σ) = 0)
    {σ τ : GQ} (h : ∀ x, L.g σ x = L.g τ x) :
    row L a σ = row L a τ := by
  let U : Submodule (ZMod l.val) (V l.val) :=
    ⨅ γ : GQ, LinearMap.ker
      ((f.val.toZModLinearMap l.val).comp (linearPart L γ).toLinearMap)
  have mem (x : V l.val) : x ∈ U ↔ ∀ γ, f.val (L.g γ x) = 0 :=
    Submodule.mem_iInf _
  have hu : U = ⊥ := by
    apply (hi U (fun δ x hx => (mem _).mpr (fun γ => by
      rw [← L.lin]; exact (mem _).mp hx _))).resolve_right
    intro ht
    apply f.property
    apply AddMonoidHom.ext
    intro x
    have hz := (mem x).mp (by rw [ht]; exact Submodule.mem_top) 1
    rwa [one_linear] at hz
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := ZMod l.val), ← hu, mem]
  intro γ
  have hp := same_linear L (σ := γ * σ) (τ := γ * τ)
    (fun x => by rw [L.lin,L.lin,h])
  have he : row L a (γ * σ * (γ * τ)⁻¹) = row L a (γ * σ) - row L a (γ * τ) := by
    simp only [row,same_offset L hp,smul_sub,Finset.sum_sub_distrib]
  have hv := ha _ hp
  rw [he,row_mul,row_mul,add_sub_add_left_eq_sub,← map_sub] at hv
  exact hv

lemma coboundary_irred (hl : 2 < l.val) (ho : NoLine L)
    {z : GQ} (hz : ∀ x, L.g z x = -x)
    {f : Cov l.val} {a : Fin 6 → ZMod l.val}
    (ha : ∀ σ, Pure L σ → f.val (row L a σ) = 0) :
    ∃ t : V l.val, ∀ σ, row L a σ = L.g σ t - t := by
  let t := (2 : ZMod l.val)⁻¹ • (-row L a z)
  have ht : t + t = -row L a z := by
    rw [← two_smul (ZMod l.val)]
    exact smul_inv_smul₀ (two_ne hl) _
  refine ⟨t,fun σ => ?_⟩
  have e := row_constant L ho ha (σ := σ * z) (τ := z * σ)
    (fun x => by rw [L.lin,L.lin,hz,hz,map_neg])
  rw [row_mul,row_mul,hz,← neg_eq_iff_eq_neg.mpr ht,map_neg,map_add] at e
  apply smul_right_injective (V l.val) (two_ne hl)
  dsimp only
  rw [two_smul,two_smul]
  calc
    _ = (row L a σ + -(L.g σ t + L.g σ t)) + (L.g σ t + L.g σ t) + row L a σ := by abel
    _ = _ := by rw [e]; abel

variable {W : WeierstrassCurve ℤ} {A : Fin 6 → (Curve W).Point}
lemma projection_irred (d : Division A l) (hl : 2 < l.val)
    (hs : ∀ (T : (Curve W).Point) (a : Fin 6 → ℕ), (∀ i, a i < l.val) →
      l.val • T = ∑ i, a i • A i → a = 0)
    (ho : NoLine d.toLayer) (hz : ∃ z, ∀ x, d.g z x = -x) (f : Cov l.val) : projected d.toLayer f = ⊤ := by
  by_contra hp
  obtain ⟨a,ha,hrow⟩ := separating_row d.toLayer f hp
  obtain ⟨z,hz⟩ := hz
  obtain ⟨t,ht⟩ := coboundary_irred d.toLayer hl ho hz (a := a) (f := f) hrow
  obtain ⟨T,hT⟩ := rational_division d a ht
  have he := hs T (fun i => (a i).val) (fun _ => ZMod.val_lt _) hT
  exact ha (funext fun i => (ZMod.val_eq_zero _).mp (congrFun he i))

lemma move_mark (hp : ∀ f, projected L f = ⊤) (x y : Mark 6 l.val)
    (σ : GQ) (hσ : ∀ u, y.1.val (L.g σ u) = x.1.val u) :
    ∃ τ : GQ, (lineTerm L).space.ρ τ x = y := by
  let w := turn (datum L σ) x
  have hw : w.1 = y.1 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro u
    change x.1.val ((L.g σ).symm u) = y.1.val u
    rw [← hσ,AddEquiv.apply_symm_apply]
  have hb : y.2 - w.2 ∈ projected L y.1 := by rw [hp]; exact Submodule.mem_top
  obtain ⟨τ,hτ,he⟩ := hb
  refine ⟨τ * σ, ?_⟩
  change turn (datum L (τ * σ)) x = y
  rw [datum_mul,turn_mul]
  change turn (L.g τ,L.v τ) w = y
  have e : L.g τ = AddEquiv.refl _ := AddEquiv.ext hτ
  rw [e]
  refine Prod.ext hw (funext fun i => ?_)
  change w.2 i + w.1.val (L.v τ i) = y.2 i
  rw [hw,he,Pi.sub_apply,add_sub_cancel]

lemma cover_of_dual (hp : ∀ f, projected L f = ⊤)
    (h : ∃ f k : Cov l.val, ∀ z : Cov l.val, ∃ σ : GQ,
      (∀ x, f.val (L.g σ x) = z.val x) ∨ (∀ x, k.val (L.g σ x) = z.val x)) :
    Covered (lineTerm L).space := by
  obtain ⟨f,k,h⟩ := h
  refine ⟨(f,0),(k,0),fun x => ?_⟩
  change Mark 6 l.val at x
  obtain ⟨σ,hσ|hσ⟩ := h x.1
  · obtain ⟨τ,hτ⟩ := move_mark L hp x (f,0) σ hσ
    exact ⟨τ,Or.inl hτ⟩
  · obtain ⟨τ,hτ⟩ := move_mark L hp x (k,0) σ hσ
    exact ⟨τ,Or.inr hτ⟩

end Kummer

-- Adapt the orbit decomposition of Ogp14Artin.Part9Fields, retaining its
-- cardinality so the total pole contribution costs at most twice the single one.
open Artin.OrbitProof in
theorem two_fields (S : Space) (hc : Covered S) :
    ∃ o : OrbitFields S, o.n ≤ 2 := by
  let : MulAction GQ S.X := MulAction.compHom S.X S.ρ
  let I := MulAction.orbitRel.Quotient GQ S.X
  let := Fintype.ofFinite I
  let x : I → S.X := Quotient.out
  let e := (Fintype.equivFin I).symm
  let d : S.X ≃ Σ i : I, points S (x i) := MulAction.selfEquivSigmaOrbits GQ S.X
  choose K hN hK using fun i : I =>
    exists_GK_eq ((stab S (x i)).comap S.ρ) (S.lc (stab S (x i)))
  have hd (i : I) : deg (nf (K i)) = S.orbitSize (x i) := by
    change (Module.finrank ℚ (K i) : ℝ) = _
    rw [← index_GK, hK]
    exact congrArg (Nat.cast : ℕ → ℝ)
      (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer GQ (x i)).symm)
  have hi : Fintype.card I ≤ 2 := by
    obtain ⟨a,b,h⟩ := hc
    let q : S.X → I := Quotient.mk (MulAction.orbitRel GQ S.X)
    have hsub : (Finset.univ : Finset I) ⊆ {q a,q b} := by
      intro i _
      obtain ⟨σ,hσ⟩ := h (x i)
      have he : q (S.ρ σ (x i)) = i :=
        (Quotient.sound (show MulAction.orbitRel GQ S.X (S.ρ σ (x i)) (x i)
          from ⟨σ,rfl⟩)).trans (Quotient.out_eq i)
      rw [← he,Finset.mem_insert,Finset.mem_singleton]
      exact hσ.imp (congrArg q) (congrArg q)
    rw [← Finset.card_univ]
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_insert_le (q a) {q b})
  refine ⟨⟨Fintype.card I, fun j => K (e j), ?_, ?_, ?_, ?_⟩, hi⟩
  · intro j
    rw [hK]
    exact contains S _
  · rw [Equiv.sum_comp e (fun i => deg (nf (K i))), Space.size, Nat.card_congr d,
      Nat.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hd i
  · exact fun j => ⟨x (e j), hd _⟩
  · intro p hp
    rw [Equiv.sum_comp e (fun i => ones (nf (K i)) p.val)]
    refine (count_split (fun i => points S (x i)) d (fun _ => rfl)
      (fun y => S.ρ (Prime.PIT.Cyclic.F p) y = y)).trans ?_
    exact Finset.sum_congr rfl fun i _ => fixed_card S _ _ (hK i) p hp

end SixFields

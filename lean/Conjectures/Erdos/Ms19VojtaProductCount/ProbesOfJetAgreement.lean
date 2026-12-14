import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Erdos.Ms19VojtaProductCount.JetAgreement
import Conjectures.Erdos.Ms19VojtaProductCount.CertifiedProbes
import Conjectures.Erdos.Ms19VojtaProductCount.ProbeCongruences
import Conjectures.Erdos.Ms19VojtaProductCount.ProbeBounds
import Conjectures.Erdos.Ms19VojtaProductCount.ProbeDimensions
import Conjectures.Erdos.Ms19VojtaProductCount.FullProbeCertificate

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Column Restrictions

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

theorem cert_columns {σ I Alt Row Col Col' R K : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Col']
    [Semiring R] [Field K] {p s : ℕ} [Fact p.Prime]
    (reduce : R →+* K)
    {z : I → σ → OAI.NumberTheory.ABC.Witt.W p s K} {first : Alt} {target : I} {degree radius : ℝ}
    {S : I → Alt → Matrix Row Col R} {S' : I → Alt → Matrix Row Col' R}
    (j : Col' → Col) (hj : Function.Injective j)
    (ht : ∀ a, S' target a = (S target a).submatrix id j)
    (hm : ∀ i ≠ target, ∃ m : Matrix Col Col' R, ∀ a, S' i a = S i a * m)
    (hc : HasCert z (fun i a ↦ (S i a).map reduce) first target degree radius) :
    HasCert z (fun i a ↦ (S' i a).map reduce) first target degree radius := by
  obtain ⟨G, deg, agree, one⟩ := hc
  refine ⟨G.submatrix j id, fun c r ↦ deg (j c) r, ?_, ?_⟩
  · intro i a c c'
    by_cases hi : i = target
    · subst i
      simp only [ht]
      exact agree target a (j c) (j c')
    obtain ⟨m, hm⟩ := hm i hi
    simp only [hm, Matrix.map_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    conv => arg 4; rw [Matrix.mul_apply]
    exact Jet.sum fun d _ ↦ (agree i a (j c) d).mul_right _
  · intro c c'
    simp only [ht]
    refine (one (j c) (j c')).trans (Jet.of_eq ?_)
    simp only [Matrix.one_apply, hj.eq_iff]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

end

-- Probes Of Jet Agreement

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter JetAgreement

private theorem gives (g : JetAgreement) [DecidableEq g.σ] (v : g.Labels) :
    v.inputs.GivesProbes := by
  obtain ⟨growth, hg⟩ := g.dimensions
  refine ⟨growth, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card g.σ), hg] with T hT ⟨hr, hc, ha⟩
  have ht : 0 < T := Fintype.card_pos.trans_le hT
  choose M tiny sim using fun i hi ↦ v.simulate T ht (i := i) hi
  let f (i) (a) : Matrix (g.Row T) (g.Col T) ℤ :=
    if h : i = v.star then (g.full T g.z₀ a).submatrix id (g.inc T)
    else g.full T (v.z i) a * M i h
  have hstar (a) : f v.star a = (g.full T g.z₀ a).submatrix id (g.inc T) := dite_eq_left rfl
  have hmix (i) (hi : i ≠ v.star) (a) :
      f i a = g.full T (v.z i) a * M i hi := dite_eq_right hi
  let d : Probes v.params T := {
    Row := g.Row T
    Col := g.Col T
    rowNe := g.row_nonempty T
    aspect := ha
    probe := f
    small := by
      simp only [show v.params.star = v.star from rfl, hstar]
      exact fun a r c ↦ g.small_target T ht a r (g.inc T c)
    tiny := by
      intro i hi a
      rw [hmix i hi]
      exact tiny i hi a
    gain := by
      simp only [show v.params.star = v.star from rfl, hstar]
      obtain ⟨e, d, ne, cost, dvd, saved⟩ := g.gain T ht
      exact ⟨e, d, ne, fun r c ↦ cost r (g.inc T c), fun r c ↦ dvd r (g.inc T c), saved⟩
    sim := by
      intro i hi r c
      simp only [show v.params.star = v.star from rfl, hstar, hmix i hi]
      exact ((sim i hi false r c).sub (sim i hi true r c)).symm.dvd
  }
  refine ⟨d, hr, hc, ?_⟩
  refine (g.full_certificate v.z v.star v.label v.at_star T hT).mono ?_
  rintro p ⟨hp, cert⟩
  refine ⟨hp, Probe.cert_columns (Int.castRingHom (ZMod p))
    (S := fun i ↦ g.full T (v.z i)) (S' := f) (target := v.star)
    (g.inc T) (g.inc_inj T) ?_ (fun i hi ↦ ⟨_, hmix i hi⟩) cert⟩
  intro a; rw [hstar, v.at_star]

theorem no_jet_agreement_of_probe_obstruction (h : ProbeObstruction) : NoJetAgreement := by
  classical
  intro g
  obtain ⟨v⟩ := g.labels
  exact h _ _ (gives g v)

end OAI.NumberTheory.EffectiveVojta.Obstruction

end

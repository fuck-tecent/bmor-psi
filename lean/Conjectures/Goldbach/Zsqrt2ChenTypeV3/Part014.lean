import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014D
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part013

section
namespace RootTwoDot.HinzConductorCases
open HinzFiniteConductor HinzVaughan HinzDivisorMoment HinzTypeIIBlock GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical

variable {R : Type*} [CommRing R]
theorem agrees_units {q d : Ideal R} (h : q≤d) {χ : MulChar (R ⧸ q) ℂ}
    {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ) (u : (R ⧸ q)ˣ) :
    ψ ((ur h u : (R ⧸ d)ˣ):R ⧸ d)=χ (u:R ⧸ q) :=
  congrArg (fun c : (R ⧸ q)ˣ →* ℂˣ=>(c u:ℂ)) hc

theorem descendant_unique {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ ψ' : MulChar (R ⧸ d) ℂ}
    (ha : Induces h χ ψ) (hb : Induces h χ ψ') : ψ=ψ' := by
  ext u
  obtain ⟨v,rfl⟩ := ur_surj h u
  exact (agrees_units h ha v).trans (agrees_units h hb v).symm

theorem induces_principal_iff {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ) :
    χ=1 ↔ ψ=1 := by
  constructor
  · rintro rfl; ext u
    obtain ⟨v,rfl⟩ := ur_surj h u
    exact (agrees_units h hc v).trans ((MulChar.one_apply_coe _).trans (MulChar.one_apply_coe _).symm)
  · rintro rfl; ext u
    exact (agrees_units h hc u).symm.trans ((MulChar.one_apply_coe _).trans (MulChar.one_apply_coe _).symm)




theorem primitive_principal_iff_top {d : Ideal R} {ψ : MulChar (R ⧸ d) ℂ}
    (hp : GoldenGauss.PrimitiveOnCongruenceKernels ψ) : ψ=1 ↔ d=⊤ := by
  constructor
  · rintro rfl
    by_contra hd
    let : Nontrivial (R ⧸ d) := Ideal.Quotient.nontrivial_iff.mpr hd
    obtain ⟨u,_,hu⟩ := hp ⊤ top_ne_bot
    exact hu (MulChar.one_apply_coe _)
  · rintro rfl; ext u
    have he : u=(1:(R ⧸ (⊤:Ideal R))ˣ) := Subsingleton.elim _ _
    rw [he]
    simp
theorem trivial_modulus_primitive (ψ : MulChar (R ⧸ (⊤:Ideal R)) ℂ) :
    GoldenGauss.PrimitiveOnCongruenceKernels ψ := by
  intro I hI
  exact (hI (Subsingleton.elim _ _)).elim



theorem golden_conductor {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (q : GI) (hq : q≠0) (χ : MulChar (GMod q) ℂ) :
    ∃ (d : Ideal GI) (hd : prin q≤d) (ψ : MulChar (GI ⧸ d) ℂ),
       d≠⊥ ∧ d∣prin q ∧ Induces hd χ ψ ∧ GoldenGauss.PrimitiveOnCongruenceKernels ψ ∧
       (χ=1 ↔ d=⊤) ∧
       let c:=rep htr hnm hr d
       prin c=d ∧ c∣q ∧ 0<σ r c ∧ 0<σ s c ∧
       σ r c ≤ Real.sqrt 6 * Real.sqrt (normI d) ∧ σ s c ≤ Real.sqrt 6 * Real.sqrt (normI d) := by
  let : Fintype (GI ⧸ prin q) := GoldenModulus.fintypeGMod hq
  obtain ⟨d,hd,ψ,hc,hp⟩ := exists_primitive_inducing (prin q) χ
  have hd0 : d≠⊥ := by rintro rfl; exact prin_ne hq (le_bot_iff.mp hd)
  have h := rep_spec htr hnm hr hd0
  have hmem : q∈d := (Ideal.span_singleton_le_iff_mem _).mp hd
  have hmem' : q∈prin (rep htr hnm hr d) := h.1.symm ▸ hmem
  exact ⟨d,hd,ψ,hd0,Ideal.dvd_iff_le.mpr hd,hc,hp,
    (induces_principal_iff hd hc).trans (primitive_principal_iff_top hp),h.1,
    Ideal.mem_span_singleton.mp hmem',h.2⟩
end RootTwoDot.HinzConductorCases

end

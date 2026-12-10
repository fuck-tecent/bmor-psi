import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Projection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Main
/- Apply the concentrated shifted inversion at each of the three shifts. -/
namespace ConcAnchorBudget
open Finset MeasureTheory ConcAnchorShift DeletedPrimeProjection
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped Classical
noncomputable section
def line (η y : ℝ) : ℂ := ((1/2+η:ℝ):ℂ)+(y:ℂ)*Complex.I
def pairs (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) : ℂ :=
  ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1:ZMod q)*(deriv χ.LFunction (s+(α:ℂ))/χ.LFunction (s+(α:ℂ)))*
      (deriv (star χ).LFunction (t+(β:ℂ))/(star χ).LFunction (t+(β:ℂ)))
def common (N : ℕ) (η : ℝ) (p : ℝ × ℝ) :=
  (N:ℂ)^(line η p.1+line η p.2)*Wfn (line η p.1) (line η p.2)
def term (N q : ℕ) [NeZero q] (η α β : ℝ) (p : ℝ × ℝ) :=
  common N η p * pairs q α β (line η p.1) (line η p.2)
def coeff (N q : ℕ) (α β : ℝ) (p : ℕ × ℕ) :=
  (shiftWeight N p α β:ℂ)*K q p.1 p.2
def mass (N : ℕ) (α β : ℝ) :=
  ∑' p : ℕ × ℕ, (shiftWeight N p α β:ℂ)*proj N p.1 p.2
def piSq : ℂ := (((2*Real.pi)^2:ℝ):ℂ)

lemma per (hg : GRH) {N q : ℕ} [NeZero q] (hN : 2≤N) (hq : 3≤q)
    {η : ℝ} (he : 0<η) (he' : η≤1/16) {α β : ℝ} (ha : 0≤α) (ha' : α≤5/2)
    (hb : 0≤β) (hb' : β≤5/2) :
    Integrable (term N q η α β) ∧ Summable (coeff N q α β) ∧
      (∫ p, term N q η α β p)/piSq = ∑' p, coeff N q α β p := by
  have h := ConcAnchorShift.main_proof hg N q hN hq η he he' α β ha ha' hb hb'
  have hcoeff : coeff N q α β = (fun p : ℕ × ℕ => (shiftWeight N p α β:ℂ)*
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1:ZMod q)*χ (p.1:ZMod q)*(star χ) (p.2:ZMod q)) := by
    funext p
    simp only [coeff,K,dite_eq_right (NeZero.ne q)]
  rw [hcoeff]
  exact h

def comb (N q : ℕ) [NeZero q] (η : ℝ) (p : ℝ × ℝ) :=
  let α := 5/2-η
  let s := line η p.1
  let t := line η p.2
  common N η p * (pairs q α 0 s t+pairs q 0 α s t-pairs q α α s t)
def combined (N : ℕ) (η : ℝ) : ℂ :=
  ∑ q ∈ big N, if hq : q=0 then 0 else ∫ p, @comb N q ⟨hq⟩ η p

theorem invert (hg : GRH) {N : ℕ} (hN : 2≤N) {η : ℝ} (he : 0<η) (he' : η≤1/16) :
    combined N η / piSq = mass N (5/2-η) 0 + mass N 0 (5/2-η) - mass N (5/2-η) (5/2-η) := by
  let α := 5/2-η
  have ha : 0≤α := by dsimp only [α]; linarith
  have ha' : α≤5/2 := by dsimp only [α]; linarith
  have hq3 {q : ℕ} (hq : q∈big N) : 3≤q := by have hh := (mem_filter.mp hq).2; omega
  have hp {q : ℕ} [NeZero q] (hq : q∈big N) :
      (∫ p, comb N q η p)/piSq =
        (∑' p,coeff N q α 0 p)+(∑' p,coeff N q 0 α p)-(∑' p,coeff N q α α p) := by
    have h1 := per hg hN (hq3 hq) he he' ha ha' (le_refl 0) (by norm_num)
    have h2 := per hg hN (hq3 hq) he he' (le_refl 0) (by norm_num) ha ha'
    have h3 := per hg hN (hq3 hq) he he' ha ha' ha ha'
    have eqf : comb N q η = fun p => term N q η α 0 p + term N q η 0 α p - term N q η α α p := by
      funext p
      dsimp only [term,comb,α]
      ring
    have hadd : Integrable (fun p => term N q η α 0 p + term N q η 0 α p) := h1.1.add h2.1
    rw [eqf]
    change (∫ p, (term N q η α 0 p + term N q η 0 α p) - term N q η α α p)/piSq = _
    rw [integral_sub hadd h3.1,integral_add h1.1 h2.1,sub_div,add_div,
      h1.2.2,h2.2.2,h3.2.2]
  have summed (u v : ℝ) (hu : 0≤u) (hu' : u≤5/2) (hv : 0≤v) (hv' : v≤5/2) :
      (∑ q ∈ big N, ∑' p,coeff N q u v p) = mass N u v := by
    have hs (q : ℕ) (hq : q∈big N) : Summable (coeff N q u v) := by
      letI : NeZero q := ⟨by have := hq3 hq; omega⟩
      exact (per hg hN (hq3 hq) he he' hu hu' hv hv').2.1
    rw [← Summable.tsum_finsetSum hs]
    unfold mass
    congr 1
    funext p
    simp only [coeff,proj,Finset.mul_sum]
  unfold combined
  rw [Finset.sum_div]
  calc
    _ = ∑ q ∈ big N, ((∑' p,coeff N q α 0 p)+(∑' p,coeff N q 0 α p)-(∑' p,coeff N q α α p)) := by
      apply sum_congr rfl
      intro q hq
      have hn : q≠0 := by have := hq3 hq; omega
      letI : NeZero q := ⟨hn⟩
      rw [dite_eq_right hn]
      exact hp hq
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,summed α 0 ha ha' le_rfl (by norm_num),
      summed 0 α le_rfl (by norm_num) ha ha',summed α α ha ha' ha ha']
end
end ConcAnchorBudget

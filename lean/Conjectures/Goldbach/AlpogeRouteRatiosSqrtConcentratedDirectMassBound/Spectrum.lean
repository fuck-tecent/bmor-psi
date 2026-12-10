import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDirectMassBound.Arithmetic
/- Adapts the divisor summation and coefficient exchange of
   SqrtDirectActualSpectrumMassBound/Spectrum.lean, merged proof 3220fdcb. -/
namespace ConcDirectMass
open Complex ArithmeticFunction MeasureTheory Finset
open DirectActualMass (GRH line pairs piSq piSq_pos amp c diag excess diag_sum one_c two_c)
open scoped Classical
noncomputable section
def Inv : Prop := (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => (((x^64)*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let weight := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        (w (((p.1 : ℝ)+(p.2 : ℝ))/N)).re *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*(deriv χ.LFunction s/χ.LFunction s)*
          (deriv (star χ).LFunction t/(star χ).LFunction t)
    let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*χ (p.1 : ZMod q)*(star χ) (p.2 : ZMod q)
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q s t
      let g := fun p : ℕ × ℕ => (weight N p : ℂ)*coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p)/((2*Real.pi)^2 : ℝ) = ∑' p : ℕ × ℕ, g p)
def kernel (s t : ℂ) := Gamma (s+1/2)*Gamma (t+1/2)/Gamma (s+t+1) *
  mellin (fun x => (sel x:ℂ)) (s+t+1)
def integrand (N q : ℕ) [NeZero q] (η : ℝ) (p : ℝ×ℝ) := (N:ℂ)^(line η p.1+line η p.2)*
  kernel (line η p.1) (line η p.2)*pairs q (line η p.1) (line η p.2)
def actual (N : ℕ) (η : ℝ) (q : ℕ) : ℂ := if h : q=0 then 0 else ∫ p, @integrand N q ⟨h⟩ η p
def value (N q : ℕ) : ℝ := (∑' p, coeff N q p).re
def big (N : ℕ) := N.divisors.filter (fun q => 3≤q)

set_option maxRecDepth 6000 in
lemma inversion (inv : Inv) (hg : GRH) {N q : ℕ} [NeZero q] (hN : 2≤N) (hq : 3≤q)
    {η : ℝ} (he : 0<η) (he' : η≤1/16) :
    Summable (coeff N q) ∧ actual N η q / (piSq:ℂ) = ∑' p, coeff N q p := by
  have h := inv hg N q hN hq η he he'
  have e : coeff N q = fun p : ℕ×ℕ =>
      ((Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*sel (((p.1:ℝ)+p.2)/N)*vonMangoldt p.1*vonMangoldt p.2:ℝ):ℂ)*
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1:ZMod q)*χ (p.1:ZMod q)*(star χ) (p.2:ZMod q) := by
    funext p
    simp only [coeff,wt,c,amp,DeletedPrimeProjection.K,dite_eq_right (NeZero.ne q)]
    congr 2
    ring
  rw [e,actual,dite_eq_right (NeZero.ne q)]
  exact h.2

lemma actual_re (inv : Inv) (hg : GRH) {N q : ℕ} (hN : 2≤N) (hq : 3≤q)
    {η : ℝ} (he : 0<η) (he' : η≤1/16) : (actual N η q).re = value N q * piSq := by
  letI : NeZero q := ⟨by omega⟩
  have hr := congrArg Complex.re ((div_eq_iff (by exact_mod_cast piSq_pos.ne' : (piSq:ℂ)≠0)).mp
    (inversion inv hg hN hq he he').2)
  simpa only [value,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hr

lemma val_one (N : ℕ) : value N 1 = ∑' p, wt N p := by
  simp only [value,coeff,one_c,mul_one,← Complex.ofReal_tsum,Complex.ofReal_re]
lemma val_two (N : ℕ) : value N 2 = 0 := by simp [value,coeff,two_c]

lemma split_values {N : ℕ} (hN : 0<N) :
    (∑ q ∈ big N, value N q)+(∑' p, wt N p) = ∑ q ∈ N.divisors, value N q := by
  have hone : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hN.ne'⟩
  rw [← val_one N, ← Finset.sum_ite_eq' N.divisors 1 (value N) |>.trans (if_pos hone)]
  simp only [big,Finset.sum_filter,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hq0 := Nat.pos_of_mem_divisors hq
  by_cases hb : 3≤q
  · have hn : q≠1 := by omega
    simp [hb,hn,Ne.symm hn]
  have hd : q=1 ∨ q=2 := by omega
  rcases hd with rfl|rfl <;> norm_num [val_two]

lemma total_le (inv : Inv) (hg : GRH) {N : ℕ} (hN : 2≤N) (hs : Summable (wt N)) (hx : Summable (excess N)) :
    (∑ q ∈ N.divisors,value N q) ≤ (N.totient:ℝ)*((∑' p,diag N p)+(∑' p,excess N p)) := by
  have hq (q : ℕ) (hq : q∈N.divisors) : Summable (coeff N q) := by
    have hq0 := Nat.pos_of_mem_divisors hq
    by_cases h1 : q=1
    · subst q
      change Summable (fun p => (wt N p:ℂ)*c 1 p)
      simpa only [one_c,mul_one] using Complex.summable_ofReal.mpr hs
    by_cases h2 : q=2
    · subst q
      change Summable (fun p => (wt N p:ℂ)*c 2 p)
      simp [two_c]
    letI : NeZero q := ⟨hq0.ne'⟩
    exact (inversion inv hg hN (by omega : 3≤q) (by norm_num : (0:ℝ)<1/32) (by norm_num)).1
  have hsum := summable_sum hq
  have hdiag := (diag_sum N).1
  calc
    _ = (∑' p, ∑ q ∈ N.divisors, coeff N q p).re := by
      rw [Summable.tsum_finsetSum hq,Complex.re_sum]; rfl
    _ = ∑' p, (∑ q ∈ N.divisors, coeff N q p).re := Complex.re_tsum hsum
    _ ≤ ∑' p, (N.totient:ℝ)*(diag N p+excess N p) :=
      Summable.tsum_le_tsum (upper_point (by omega)) (Complex.hasSum_re hsum.hasSum).summable ((hdiag.add hx).mul_left _)
    _ = _ := by rw [tsum_mul_left,hdiag.tsum_add hx]

end
end ConcDirectMass

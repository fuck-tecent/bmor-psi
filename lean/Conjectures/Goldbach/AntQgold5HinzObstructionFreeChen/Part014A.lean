import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part006
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part000
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part001
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part005
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013

section
namespace GoldbachDot.HinzTypeIICoefficient
open HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenTypeI IncidenceAlgebra
open scoped Classical BigOperators

noncomputable def betaCoeff (U : ℝ) (i : Ideal GI) : ℝ :=
  (∑ d∈divs i,if normI d ≤ U then muI d else 0) - if i=1 then 1 else 0

theorem left_divisor_sum (t : GI) [NeZero t] {a b : DivWindow t} (hab : a≤b)
    (F : Ideal GI → ℝ) :
    (∑ k∈Finset.Icc a b,F (quotI a.1 k.1)) = ∑ d∈divs (quotI a.1 b.1), F d := by
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI a.1 k.1
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1=b.1*D := quotI_spec hab
  have hD : D≠0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hDiv : ∀ k∈Finset.Icc a b, f k∣D := by
    intro k hk
    obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
    have hef := quotI_spec (show a.1≤k.1 from hak)
    have hek := quotI_spec (show k.1≤b.1 from hkb)
    exact ⟨quotI k.1 b.1,mul_left_cancel₀ hb (calc
      b.1*D = a.1 := hd.symm
      _ = k.1*f k := hef
      _ = (b.1*quotI k.1 b.1)*f k := congrArg (· * f k) hek
      _ = b.1*(f k*quotI k.1 b.1) := by ring)⟩
  have hfin : (Finset.Icc a b).image f = divs D := by
    ext d
    rw [Finset.mem_image,mem_divs hD]
    constructor
    · rintro ⟨k,hk,rfl⟩; exact hDiv k hk
    · rintro ⟨e,he⟩
      have hadd : a.1=(b.1*e)*d := by rw [hd,he]; ring
      have hak : a.1≤b.1*e := Ideal.dvd_iff_le.mp ⟨d,hadd⟩
      have hkb : b.1*e≤b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*e,hak a.2⟩
      refine ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ (window_ne_zero t k) ((quotI_spec hak).symm.trans hadd)
  have hinj : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    have hk' : a.1=k.1*f k := quotI_spec (Finset.mem_Icc.mp hk).1
    have hl' : a.1=l.1*f l := quotI_spec (Finset.mem_Icc.mp hl).1
    have hf : f k ≠ 0 := by intro e; exact ha (by rw [hk',e,mul_zero])
    apply Subtype.ext
    apply mul_right_cancel₀ hf
    exact hk'.symm.trans (hkl ▸ hl')
  change _ = ∑ d∈divs D,F d
  rw [←hfin,Finset.sum_image hinj]

 

theorem actual_beta (t : GI) [NeZero t] (U : ℝ) {a b : DivWindow t} (hab : a≤b) :
    (low (windowNorm t) U (mu ℝ) * zeta ℝ - 1 : IA (DivWindow t)) a b =
      betaCoeff U (quotI a.1 b.1) := by
  have hb := window_ne_zero t b
  have hd := quotI_spec (show a.1≤b.1 from hab)
  have heq : quotI a.1 b.1=1 ↔ a=b := by
    constructor
    · intro h; apply Subtype.ext; simpa only [h,mul_one] using hd
    · rintro rfl; exact mul_left_cancel₀ hb (by rw [←hd,mul_one])
  rw [IncidenceAlgebra.sub_apply,IncidenceAlgebra.mul_apply,betaCoeff,
    IncidenceAlgebra.one_apply]
  simp only [heq]
  rw [←left_divisor_sum t hab (fun d=>if normI d≤U then muI d else 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
  have hN : normI a.1 = normI k.1 * normI (quotI a.1 k.1) := by
    calc
      _ = normI (k.1*quotI a.1 k.1) := congrArg normI (quotI_spec hak)
      _ = _ := normI_mul _ _
  have hpos : 0<normI k.1 := windowNorm_pos t k
  have hiff : windowNorm t a ≤ U*windowNorm t k ↔ normI (quotI a.1 k.1)≤U := by
    dsimp [windowNorm]; rw [hN,mul_comm U,mul_le_mul_iff_right₀ hpos]
  simp only [low,IncidenceAlgebra.coe_mk,hiff,incidence_mu_eq_scalar,scalarKernel,
    ite_eq_left hak,IncidenceAlgebra.zeta_of_le hkb,mul_one]

theorem beta_abs_le {i : Ideal GI} {U : ℝ} (hU : 1≤U) :
    |betaCoeff U i| ≤ ((divs i).card:ℝ) := by
  have hunit : normI (1:Ideal GI)=1 := by simp [normI,←Ideal.absNorm_eq_natCard]
  by_cases hi : i=1
  · subst i
    have hd : divs (1:Ideal GI)={1} := by
      ext d
      rw [mem_divs (by exact one_ne_zero),Finset.mem_singleton]
      exact ⟨fun hd=>associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hd) |> associated_iff_eq.mp,
        fun h=>h ▸ dvd_rfl⟩
    rw [betaCoeff,hd,Finset.sum_singleton,hunit,ite_eq_left hU]
    have hm : muI (1:Ideal GI)=1 := by
      simp only [muI,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.nodup_zero,ite_true,Multiset.card_zero,pow_zero]
    rw [hm]; simp
  · rw [betaCoeff,ite_eq_right hi,sub_zero]
    calc
      _ ≤ ∑ d∈divs i, |if normI d≤U then muI d else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d∈divs i,(1:ℝ) := Finset.sum_le_sum (by
        intro d _; split_ifs <;> simp [abs_muI_le])
      _ = _ := by simp

theorem beta_energy {r s W H U : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (hU : 1≤U) (S : Finset GI)
    (hS : ∀ z∈S, z≠0 ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤σ s z ∧ σ s z≤H) :
    (∑ z∈S,|betaCoeff U (prin z)|^2) ≤
      2*(W*H)*(8*(3+1/Real.log 2)*(1+Real.log (W*H)))^3 := by
  exact (Finset.sum_le_sum fun z _=>pow_le_pow_left₀ (abs_nonneg _) (beta_abs_le (i:=prin z) hU) 2).trans
    (tau2_element_box htr hnm hr1 hW hH hX S hS)
end GoldbachDot.HinzTypeIICoefficient

end


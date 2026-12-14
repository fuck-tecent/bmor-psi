import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.EndpointMass
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.MinorDefs
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.BadW
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset
noncomputable section

/-- Identical analytic height in both definitions; the mark caps do not change the sets. -/
lemma concrete_marks (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (hH : 1 ≤ H)
    (hcap : ∀ i : Fin k, Real.exp (2*lam ((i : ℕ)+1)) ≤ H)
    (hcop : ∀ i : Fin k, ∀ p : ℕ, p.Prime → Real.exp (lam ((i : ℕ)+1)) < p → ¬ p ∣ H) :
    ∀ i : Fin k, KcThm26.markSet H k lam i = KcShiftTII.markSet (H : ℝ) N k lam i := by
  intro i
  have hBd : H ≤ ⌊5*(H:ℝ)⌋₊+N.natAbs := by
    have hb : H ≤ ⌊5*(H:ℝ)⌋₊ := Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) H])
    omega
  ext p
  simp only [KcThm26.markSet,KcShiftTII.markSet,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hp1,hpH⟩,hpr,_,hlo,hhi⟩
    exact ⟨⟨hp1,hpH.trans hBd⟩,hpr,hlo,hhi⟩
  · rintro ⟨⟨hp1,_⟩,hpr,hlo,hhi⟩
    have hpH : p ≤ H := by exact_mod_cast hhi.trans (hcap i)
    exact ⟨⟨hp1,hpH⟩,hpr,hcop i p hpr hlo,hlo,hhi⟩

variable (P : PrmW)

def SameMarks : Prop :=
  ∀ i : Fin P.k, P_i P i = KcShiftTII.markSet (P.H : ℝ) P.N P.k P.lam i

lemma marks_fun (h : SameMarks P) : P_i P = KcShiftTII.markSet (P.H : ℝ) P.N P.k P.lam := funext h

lemma population_eq (h : SameMarks P) : A_Y P = KcShiftTII.AY (P.H : ℝ) P.N P.k P.lam P.Y := by
  simp only [A_Y,KcThm26.AY,KcShiftTII.AY]
  apply filter_congr
  intro a _
  unfold KcThm26.InA KcShiftTII.InA
  change (_ ∧ _ ∧ ∀ i : Fin P.k, ((a.primeFactors.filter (fun e => e ∈ P_i P i)).card = 1)) ↔ _
  simp only [marks_fun P h]

lemma mass_eq (h : SameMarks P) : Vp P = KcShiftTII.Vmass (P.H : ℝ) P.N P.k P.lam := by
  unfold Vp KcThm26.Vmass KcShiftTII.Vmass
  apply prod_congr rfl
  intro i _
  exact congrArg (fun S : Finset ℕ => ∑ p ∈ S,(1:ℝ)/p) (h i)

lemma prodcard_iff (h : SameMarks P) (m c : ℕ) :
    isProdCard P m c ↔ KcShiftTII.isProdCard (P.H : ℝ) P.N P.k P.lam m c := by
  unfold isProdCard KcShiftTII.isProdCard
  simp only [marks_fun P h]

lemma prodon_iff (h : SameMarks P) (I : Finset (Fin P.k)) (n : ℕ) :
    isProdOn P I n ↔ KcShiftTII.isProdOn (P.H : ℝ) P.N P.k P.lam I n := by
  unfold isProdOn KcShiftTII.isProdOn
  simp only [marks_fun P h]

lemma analytic_cap (hH : 1 ≤ P.H) : P.H ≤ ⌊5*(P.H : ℝ)⌋₊+P.N.natAbs := by
  have hm : (P.H : ℝ) ≤ 5*(P.H : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) P.H]
  have hb : P.H ≤ ⌊5*(P.H : ℝ)⌋₊ := Nat.le_floor hm
  omega

lemma prodwindow_eq (h : SameMarks P) (hH : 1 ≤ P.H)
    (hprod : ∀ I : Finset (Fin P.k), ∀ n : ℕ, isProdOn P I n → n ≤ P.H)
    (I : Finset (Fin P.k)) :
    (Icc 1 P.H).filter (isProdOn P I) =
    (Icc 1 (⌊5*(P.H : ℝ)⌋₊+P.N.natAbs)).filter (KcShiftTII.isProdOn (P.H : ℝ) P.N P.k P.lam I) := by
  ext n
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hn1,hnH⟩,hn⟩
    exact ⟨⟨hn1,hnH.trans (analytic_cap P hH)⟩,(prodon_iff P h I n).mp hn⟩
  · rintro ⟨⟨hn1,_⟩,hn⟩
    have hp := (prodon_iff P h I n).mpr hn
    exact ⟨⟨hn1,hprod I n hp⟩,hp⟩

lemma J_eq : JJ P = KcShiftTII.Jpar (P.H : ℝ) P.ι := rfl
lemma R_eq : RR P = KcShiftTII.Rpar (P.H : ℝ) P.ϱ := rfl
lemma kappa_eq (h : SameMarks P) :
    κ_J P = KcShiftTII.kappaJ (P.H : ℝ) P.N P.k P.lam (KcShiftTII.Jpar (P.H : ℝ) P.ι) := by
  unfold κ_J KcShiftTII.kappaJ
  rw [mass_eq P h,J_eq]

lemma state_eq (h : SameMarks P) (g : ℕ) :
    S_fiber P g = KcShiftTII.stateSet (P.H : ℝ) P.N P.k P.lam (KcShiftTII.Jpar (P.H : ℝ) P.ι) P.D P.Y P.M P.N₀ g := by
  unfold S_fiber KcShiftTII.stateSet
  have hbox : B_D P = KcShiftTII.boxD P.D P.Y P.M P.N₀ := rfl
  rw [hbox]
  ext u
  simp only [mem_biUnion,mem_filter,mem_image,prodcard_iff P h,J_eq]
  exact Iff.rfl

lemma hmin_eq (t : ℤ) (a b : ℕ) :
    H_min P t a b = KcShiftTII.Hmin (P.H : ℝ) P.N P.ψ P.A₀ P.Y t a b := rfl

lemma KT_eq (h : SameMarks P) (u v : (ℕ × ℕ) × ℕ) :
    K_Tw P u v = KcShift95.Reduction.KTw (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀
      (KcSec10.W.cellTW P.U P.T) (KcShiftTII.Jpar (P.H : ℝ) P.ι) P.D P.Y u v := by
  simp only [K_Tw,KcShift95.Reduction.KTw,population_eq P h,mass_eq P h,J_eq,hmin_eq]
  split_ifs <;> ring

lemma KT0_eq (h : SameMarks P) (u v : (ℕ × ℕ) × ℕ) :
    K_T0 P u v = KcShiftTII.KT (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀ (fun _ => 1)
      (KcShiftTII.Jpar (P.H : ℝ) P.ι) P.D P.Y u v := by
  simp only [K_T0,KcShiftTII.KT,population_eq P h,mass_eq P h,J_eq,hmin_eq,star_one,mul_one]

lemma fD_pair_eq (h : SameMarks P) (ζ : ℝ) (a b c d : ℕ) (α β : ℕ → ℂ) :
    (let f := KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β
     ∑ g ∈ range P.N.natAbs, (κ_J P : ℂ) *
       ∑ u ∈ S_fiber P g, ∑ v ∈ S_fiber P g, star (f u) * K_Tw P u v * f v) =
    KcShift95.Reduction.pairTDw (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι (KcSec10.W.cellTW P.U P.T)
      P.M P.N₀ a b c d P.Y α β P.D := by
  simp only [KcShift95.Reduction.pairTDw,kappa_eq P h,state_eq P h,KT_eq P h]

end
end KcShift95.Transfer

import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26CommonChart
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Stalk

open CategoryTheory AlgebraicGeometry GoldbachNode ParshinSmoothStalk ParshinNodeThickness

namespace ParshinThickness

abbrev CrossingAgreement (A : Type) [CommRing A] : Prop :=
  ∀ (b c : A) {W : Scheme.{0}} (v : W ⟶ Spec (.of (NodeRing b)))
    (s : W ⟶ Spec (.of (NodeRing c))) [Etale v] [Etale s] (w : W),
    v ≫ nodeBase b = s ≫ nodeBase c →
    (crossing b).map (globalToStalk v w) = (crossing c).map (globalToStalk s w)

theorem unique_exponent_of_crossing_agreement {A : Type} [CommRing A] [IsDedekindDomain A]
    (agree : CrossingAgreement A) {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} {y : X} {m n : ℕ}
    (hm : Thick f (f y).asIdeal y m) (hn : Thick f (f y).asIdeal y n) : m = n := by
  obtain ⟨π,hπ,hπ₂,hb⟩ := hm
  obtain ⟨τ,hτ,hτ₂,hc⟩ := hn
  let b := π ^ m
  let c := τ ^ n
  let P := (f y).asIdeal
  have : P.IsPrime := (f y).isPrime
  have hp : P ≠ ⊥ := by
    intro hp
    have hz := Ideal.mem_bot.mp (hp ▸ hπ : π ∈ (⊥ : Ideal A))
    exact hπ₂ (hz ▸ Ideal.zero_mem _)
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hp
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp _
  obtain ⟨W,v,s,w,ev,es,comm,point,cv,cs⟩ := common_node_neighbourhood hb hc
  let B := v ≫ nodeBase b
  let g := globalToStalk B w
  have g1 (a : A) : g a = globalToStalk v w (scalar b a) := by
    exact DFunLike.congr_fun (comp_specMap v (scalar b) w) a
  have g2 (a : A) : g a = globalToStalk s w (scalar c a) := by
    change globalToStalk (v ≫ nodeBase b) w a = _
    rw [comm]
    exact DFunLike.congr_fun (comp_specMap s (scalar c) w) a
  have inv (a : P.primeCompl) : IsUnit (g a.val) := by
    by_contra hu
    have h := (mem_maximalIdeal_iff B w a).mp (by simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hu)
    rw [show B w = f y from point] at h
    exact a.property h
  let φ : Localization.AtPrime P →+* W.presheaf.stalk w := IsLocalization.lift inv
  have hφ (a : A) : φ (algebraMap A _ a) = g a := IsLocalization.lift_eq inv a
  have eq1 : P = (v w).asIdeal.comap (scalar b) := congrArg PrimeSpectrum.asIdeal point.symm
  have bs : (s ≫ nodeBase c) w = f y :=
    ((congrArg (fun j : W ⟶ Spec (.of A) => j w) comm).symm).trans point
  have eq2 : P = (s w).asIdeal.comap (scalar c) := congrArg PrimeSpectrum.asIdeal bs.symm
  have e1 := parameter_ideal_on_etale_chart b v w cv P eq1 φ (fun a => (hφ a).trans (g1 a))
  have e2 := parameter_ideal_on_etale_chart c s w cs P eq2 φ (fun a => (hφ a).trans (g2 a))
  rw [agree b c v s w comm] at e1
  apply thickness_eq_of_equal_parameters (uniformizer_at_prime P hπ hπ₂) (uniformizer_at_prime P hτ hτ₂)
  simpa only [b,c,map_pow] using e1.symm.trans e2

end ParshinThickness

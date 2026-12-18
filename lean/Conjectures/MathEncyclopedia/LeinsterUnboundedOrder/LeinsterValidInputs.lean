import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorInput
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCoordinateIndices

namespace SelectionLeinster

open LeinsterSelector

noncomputable def boolFieldEquiv : Bool ≃ ZMod 2 := Equiv.ofBijective (fun x => if x then 1 else 0) (by
  constructor
  · intro x y h
    cases x <;> cases y <;> first | rfl | exact False.elim (by simpa using h)
  · intro x
    fin_cases x
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩)

abbrev ValidInputParameters (k b I T : ℕ) :=
  Σ η : Fin 2, Σ j : Fin (k*b+1), Σ i : Fin (I+1), Σ t : Fin T,
    (Fin k → Bool) × (Fin (t:ℕ) → ZMod 2)

noncomputable instance validInputParametersFintype (k b I T : ℕ) :
    Fintype (ValidInputParameters k b I T) := by
  letI : Fintype (Σ t : Fin T, (Fin k → Bool) × (Fin (t:ℕ) → ZMod 2)) := inferInstance
  letI : Fintype (Σ i : Fin (I+1), Σ t : Fin T, (Fin k → Bool) × (Fin (t:ℕ) → ZMod 2)) := inferInstance
  letI : Fintype (Σ j : Fin (k*b+1), Σ i : Fin (I+1), Σ t : Fin T,
    (Fin k → Bool) × (Fin (t:ℕ) → ZMod 2)) := inferInstance
  unfold ValidInputParameters
  infer_instance

noncomputable def encodedValidInput {k b I T U : ℕ} (hb : 0<b)
    (x : ValidInputParameters k b I T) : Input k b I T U :=
  let cut := (cutDigitEquiv k b hb).symm x.2.1
  let ζ := (tailZeroEquiv (Nat.le_of_lt x.2.2.2.1.isLt)).symm x.2.2.2.2.2
  mkInput ((ZMod.finEquiv 2) x.1) (fun a => boolFieldEquiv (x.2.2.2.2.1 a))
    (basis cut.1.1) (basis cut.1.2) (basis x.2.2.1) (basis x.2.2.2.1) ζ.1 (fun _ => 0)

theorem encodedValidInput_valid {k b I T U : ℕ} (hb : 0<b)
    (x : ValidInputParameters k b I T) : Valid (encodedValidInput (U := U) hb x) := by
  let cut := (cutDigitEquiv k b hb).symm x.2.1
  let ζ := (tailZeroEquiv (Nat.le_of_lt x.2.2.2.1.isLt)).symm x.2.2.2.2.2
  refine ⟨cut.1.1,cut.1.2,x.2.2.1,x.2.2.2.1,rfl,rfl,rfl,rfl,cut.2,?_,?_⟩
  · intro s hs
    exact ζ.2 s hs
  · intro u
    rfl

lemma basis_injective {n : ℕ} : Function.Injective (@basis n) := by
  classical
  intro a b h
  by_contra hn
  have hh := congrFun h a
  simp [basis,Pi.single_apply,hn,Ne.symm hn] at hh

noncomputable def validInputEquiv {k b I T U : ℕ} (hb : 0<b) :
    ValidInputParameters k b I T ≃ {z : Input k b I T U // Valid z} :=
  Equiv.ofBijective (fun x => ⟨encodedValidInput hb x,encodedValidInput_valid hb x⟩) (by
    constructor
    · intro x y h
      have hz := congrArg Subtype.val h
      rcases x with ⟨η,j,i,t,bits,ζ⟩
      rcases y with ⟨η',j',i',t',bits',ζ'⟩
      have heη : η=η' := (ZMod.finEquiv 2).injective (congrArg gamma hz)
      subst η'
      have hep := basis_injective (congrArg LeinsterSelector.p hz)
      have heq := basis_injective (congrArg LeinsterSelector.q hz)
      have hecut : (cutDigitEquiv k b hb).symm j=(cutDigitEquiv k b hb).symm j' := by
        apply Subtype.ext
        exact Prod.ext hep heq
      have hej := (cutDigitEquiv k b hb).symm.injective hecut
      subst j'
      have hei : i=i' := basis_injective (congrArg LeinsterSelector.v hz)
      subst i'
      have het : t=t' := basis_injective (congrArg LeinsterSelector.w hz)
      subst t'
      have heBits : bits=bits' := by
        funext a
        exact boolFieldEquiv.injective (congrFun (congrArg lam hz) a)
      subst bits'
      have heζ : ζ=ζ' := by
        apply (tailZeroEquiv (Nat.le_of_lt t.isLt)).symm.injective
        apply Subtype.ext
        exact congrArg zeta hz
      subst ζ'
      rfl
    · intro z
      obtain ⟨a,d,i,t,hp,hq,hv,hw,hcut,hζ,hu⟩ := z.2
      let cut : CutDigits k b := ⟨(a,d),hcut⟩
      let ζ : SelectionLeinster.TailZero T (t:ℕ) := ⟨zeta z.1,hζ⟩
      refine ⟨⟨(ZMod.finEquiv 2).symm (gamma z.1),(cutDigitEquiv k b hb) cut,i,t,
        (fun a => boolFieldEquiv.symm (lam z.1 a)),tailZeroEquiv (Nat.le_of_lt t.isLt) ζ⟩,?_⟩
      apply Subtype.ext
      change encodedValidInput hb _=z.1
      unfold encodedValidInput
      simp only [Equiv.symm_apply_apply,RingEquiv.apply_symm_apply,Equiv.apply_symm_apply]
      have hlu : (fun _ : Fin U => (0:ZMod 2))=unused z.1 := by funext u; exact (hu u).symm
      dsimp only [cut,ζ]
      change mkInput (gamma z.1) (lam z.1) (basis a) (basis d) (basis i) (basis t)
        (zeta z.1) (fun _ => 0)=z.1
      rw [hlu,← hp,← hq,← hv,← hw]
      exact mkInput_projections z.1)

end SelectionLeinster

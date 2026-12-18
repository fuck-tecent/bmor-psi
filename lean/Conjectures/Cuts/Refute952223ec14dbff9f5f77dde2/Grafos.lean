import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Negativo
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Grafos.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Formulación con dos grafos simples complementarios

Se escriben por separado las dos obstrucciones: orden heredado completo
para el rojo y cardinal 3 para el azul. Es la negación de la condición
OrdinalCardinalRamsey de Formal Conjectures en un universo arbitrario.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w

variable {α γ : O.{w}}

private def rango (x : α.ToType) : O := (Ordinal.ToType.mk.symm x).val

private theorem rango_menor (x : α.ToType) : rango x < α :=
  (Ordinal.ToType.mk.symm x).property

private theorem rango_estricto {x y : α.ToType} (h : x<y) : rango x < rango y :=
  (Ordinal.ToType.mk.symm.lt_iff_lt).mpr h

theorem de_cardinal (h : γ.card ≤ ℵ₀) : Numerable γ := by
  classical
  have t : #γ.ToType ≤ #(ULift.{w} ℕ) := by simpa using h
  obtain ⟨u⟩ := t
  let e : γ.ToType ↪ ℕ := u.trans Equiv.ulift.toEmbedding
  let aux := fun n => if g : ∃ x, e x=n then rango g.choose else 0
  refine ⟨aux,?_⟩
  intro i hi
  let x : γ.ToType := Ordinal.ToType.mk ⟨i,hi⟩
  refine ⟨e x,?_⟩
  unfold aux
  split
  · next g =>
    have e1 : g.choose=x := e.injective g.choose_spec
    rw [e1]
    simp [x,rango]
  · next a => exact (a ⟨x,rfl⟩).elim

private theorem copia_roja {U : Set α.ToType} (h : typeLT U = α) :
    Copia (· < ·) (rango '' U) α := by
  classical
  let q := fun i (hi : i < α) => enum (α:=U) (· < ·) ⟨i,by change i < typeLT U; rwa [h]⟩
  let v := fun i => if hi : i < α then rango (q i hi).val else 0
  have eq (i : O) (hi : i<α) : v i = rango (q i hi).val := by
    dsimp [v]
    split
    · rfl
    · contradiction
  refine ⟨v,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact ⟨_,(q i hi).property,rfl⟩
  intro i j hij hj
  rw [eq i (hij.trans hj),eq j hj]
  apply rango_estricto
  change q i (hij.trans hj) < q j hj
  exact Ordinal.enum_lt_enum.mpr hij

private def pintar (C : O → O → Prop) (α : O) : SimpleGraph α.ToType where
  Adj x y := (rango x < rango y ∧ C (rango x) (rango y)) ∨
    (rango y < rango x ∧ C (rango y) (rango x))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun l => lt_irrefl _ l.1) (fun l => lt_irrefl _ l.1)⟩

private theorem no_tres {C : O → O → Prop} {x y z : α.ToType}
    (f : ∀ i j k, i < j → j < k → k < α → C i j → C i k → C j k → False)
    (xy : (pintar C α).Adj x y) (xz : (pintar C α).Adj x z)
    (yz : (pintar C α).Adj y z) : False := by
  rcases xy with ⟨a,A⟩ | ⟨a,A⟩ <;> rcases xz with ⟨b,B⟩ | ⟨b,B⟩ <;>
    rcases yz with ⟨c,D⟩ | ⟨c,D⟩
  · exact f _ _ _ a c (rango_menor z) A B D
  · exact f _ _ _ b c (rango_menor y) B A D
  · exact lt_asymm b (a.trans c)
  · exact f _ _ _ b a (rango_menor y) B D A
  · exact f _ _ _ a b (rango_menor z) A D B
  · exact lt_asymm a (b.trans c)
  · exact f _ _ _ c b (rango_menor x) D A B
  · exact f _ _ _ c a (rango_menor x) D B A

def GrafosNegativos (α : O) : Prop :=
  ∃ rojo azul : SimpleGraph α.ToType, IsCompl rojo azul ∧
    (∀ S : Set α.ToType, rojo.IsClique S → typeLT S ≠ α) ∧
    (∀ T : Set α.ToType, azul.IsClique T → #T ≠ 3)

theorem Falla.grafos (h : Falla α) : GrafosNegativos α := by
  obtain ⟨C,no,hay⟩ := h
  let G := pintar C α
  refine ⟨Gᶜ,G,isCompl_compl.symm,?_,?_⟩
  · intro S clique orden
    have sub : rango '' S ⊆ Iio α := by
      rintro _ ⟨x,_,rfl⟩
      exact rango_menor x
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lt,e⟩ := hay _ sub (copia_roja orden)
    have ne : i≠j := by rintro rfl; exact lt_irrefl _ lt
    exact ((SimpleGraph.compl_adj G i j).mp (clique hi hj ne)).2 (Or.inl ⟨lt,e⟩)
  intro T clique card
  have eq : #(ULift.{w} (Fin 3)) = #T := by simp [card]
  obtain ⟨z⟩ := Cardinal.eq.mp eq
  let e : Fin 3 ≃ T := Equiv.ulift.symm.trans z
  have junto (i j : Fin 3) (ne : i≠j) : G.Adj (e i).val (e j).val :=
    clique (e i).property (e j).property (fun a => ne (e.injective (Subtype.ext a)))
  exact no_tres no (junto 0 1 (by decide)) (junto 0 2 (by decide)) (junto 1 2 (by decide))



theorem Falla.negacion (h : Falla α) :
    ¬ (∀ R B : SimpleGraph α.ToType, IsCompl R B →
      (∃ A : Set α.ToType, R.IsClique A ∧ typeLT A = α) ∨
      (∃ A : Set α.ToType, B.IsClique A ∧ #A = 3)) := by
  obtain ⟨R,B,c,r,b⟩ := h.grafos
  intro afirmacion
  rcases afirmacion R B c with ⟨A,f,s⟩|⟨A,f,s⟩
  · exact r A f s
  · exact b A f s


end Particion592.Rangos

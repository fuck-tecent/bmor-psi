import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Cofinales

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Umbral.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Una copia completa conserva una copia completa al exigir que el
primer entero supere un umbral dado. -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

variable {f : Descenso.{w}} {d : O.{w}} {S : Set Palabra}

theorem puntos_altos (hd : 0 < d) (n : ℕ) (i : S ⊆ cod f d)
    (a : Alta lexN (ω^d) S) : ∃ x ∈ S, n < cabecera x := by
  by_contra! u
  obtain ⟨m,_,q⟩ := a.pocos_colores cabecera (n+1)
    (fun x hx => Nat.lt_succ_of_le (u x hx))
  exact fibra_pequena f hd m (q.subir (fun _ hx => ⟨i hx.1,hx.2⟩))

def altos (S : Set Palabra) (n : ℕ) := {x | x ∈ S ∧ n < cabecera x}

theorem Completa.recortar (c : Completa f d S) (hd : 0<d) (n : ℕ) :
    Completa f d (altos S n) := by
  obtain ⟨inc,g,mem,orden⟩ := c
  let A := g '' Iio (H d)
  have sub : A ⊆ S := by
    rintro _ ⟨i,hi,rfl⟩
    exact mem i hi
  have copia : Copia lexN A (H d) := ⟨g,fun i hi => ⟨i,hi,rfl⟩,orden⟩
  obtain ⟨_,⟨i,hi,rfl⟩,gt⟩ := puntos_altos hd n (sub.trans inc) copia.alta
  change i < H d at hi
  have le (t : O.{w}) (ht : t < H d) : i+t < H d :=
    isPrincipal_add_omega0_opow _ hi ht
  refine ⟨(fun _ h => inc h.1),fun t => g (i+t),?_,?_⟩
  · intro t ht
    have u := mem _ (le t ht)
    refine ⟨u,?_⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with he|hp
    · simpa [← he] using gt
    · exact gt.trans_le (por_cabecera (inc (mem _ hi)) (inc u)
        (orden i _ (lt_add_of_pos_right _ hp) (le _ ht)))
  · intro s t hst ht
    exact orden _ _ ((add_lt_add_iff_left i).mpr hst) (le t ht)

end Particion592.Rangos

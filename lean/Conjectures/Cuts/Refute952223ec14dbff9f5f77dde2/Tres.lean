import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Sistemas

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Tres.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Tres sistemas de elecciones en las copias de tipo completo

Los tres teoremas se aplican al orden lexicográfico de los códigos, no a
un grafo concreto. Sus conclusiones dan los recursos de las tres
extracciones antes de seleccionar las hojas y alternar las dos palabras.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

variable {f : Descenso.{w}} {ξ η ζ θ d a b : O.{w}} {S : Set Palabra}

theorem limite_suma (h : Limite d) (θ : O.{w}) : Limite (θ+d) := by
  have hd : 0 < d := lt_of_le_of_ne zero_le h.1.symm
  have l : θ < θ+d := lt_add_of_pos_right θ hd
  refine ⟨(lt_of_le_of_lt zero_le l).ne',?_⟩
  rintro ⟨x,r⟩
  have hx : θ ≤ x := by
    rw [r,← Order.succ_eq_add_one] at l
    exact Order.le_of_lt_succ l
  apply h.2
  refine ⟨x-θ,add_left_cancel (a:=θ) ?_⟩
  rw [← add_assoc,Ordinal.add_sub_cancel_of_le hx,r]

/-- Una función de descenso en todos los ordinales positivos. -/
structure Saltos where
  baja : O.{w} → ℕ → O.{w}
  menor : ∀ d, 0 < d → ∀ n, baja d n < d

private theorem diferencia_pos (e : a < b) : 0 < b-a := by
  apply (add_lt_add_iff_left a).mp
  rw [add_zero,Ordinal.add_sub_cancel_of_le e.le]
  exact e

def Saltos.enBandas (f : Saltos.{w}) (a b : O.{w}) : Descenso.{w} where
  paso d m := if b < d then b+f.baja (d-b) m
    else if a < d then a+f.baja (d-a) m else f.baja d m
  menor d hd m := by
    have g : ∀ u : O.{w}, u < d → u + f.baja (d-u) m < d := by
      intro u e
      have l := (add_lt_add_iff_left u).mpr (f.menor _ (diferencia_pos e) m)
      rwa [Ordinal.add_sub_cancel_of_le e.le] at l
    split
    · exact g _ ‹_›
    split
    · exact g _ ‹_›
    · exact f.menor d (lt_of_le_of_ne zero_le hd.1.symm) m

theorem Saltos.respeta_mediana (f : Saltos.{w}) (a b : O.{w}) :
    Respeta (f.enBandas a (a+b)) a b := by
  intro d hd hl
  have pos : 0 < d := lt_of_le_of_ne zero_le hl.1.symm
  refine ⟨limite_suma hl _,fun m => ⟨f.baja d m,f.menor d pos m,?_⟩⟩
  have le : a+d ≤ a+b := add_le_add_right hd _
  have lt : a < a+d := lt_add_of_pos_right a pos
  simp [Saltos.enBandas,not_lt_of_ge le,lt]

theorem Saltos.respeta_ultima (f : Saltos.{w}) (a b c : O.{w}) :
    Respeta (f.enBandas a (a+b)) (a+b) c := by
  intro d _ hl
  have pos : 0 < d := lt_of_le_of_ne zero_le hl.1.symm
  refine ⟨limite_suma hl _,fun m => ⟨f.baja d m,f.menor d pos m,?_⟩⟩
  have lt : a+b < a+b+d := lt_add_of_pos_right (a+b) pos
  simp [Saltos.enBandas,lt]

structure TresBandas (f : Descenso.{w}) (ξ η ζ : O.{w}) : Prop where
  primera : η ≤ ξ
  segunda : ζ ≤ η
  medio : Respeta f (ω^ξ) (ω^η)
  final : Respeta f (ω^ξ+ω^η) (ω^ζ)

theorem Saltos.tres (g : Saltos.{w}) (p : η ≤ ξ) (q : ζ ≤ η) :
    TresBandas (g.enBandas (ω^ξ) (ω^ξ+ω^η)) ξ η ζ :=
  ⟨p,q,g.respeta_mediana _ _,g.respeta_ultima _ _ _⟩

def Exponente (ξ η ζ : O.{w}) := ω^ξ + ω^η + ω^ζ

def Primero (f : Descenso.{w}) (ξ η ζ : O.{w}) :=
  Reunir f (ω^ξ+ω^η) (Reunir f (ω^ξ)
      (Arboles f 0 (fun _ => Cortes 1) 4 (ω^ξ)) (ω^η) 3) (ω^ζ) 2

def Segundo (f : Descenso.{w}) (ξ η ζ : O.{w}) :=
  Reunir f (ω^ξ+ω^η) (Arboles f (ω^ξ)
    (fun d => Reunir f (ω^ξ) (Cortes 3) d 1) 3 (ω^η)) (ω^ζ) 3

def Tercero (f : Descenso.{w}) (ξ η ζ : O.{w}) :=
  Arboles f (ω^ξ+ω^η)
    (fun d => Reunir f (ω^ξ+ω^η)
      (Reunir f (ω^ξ) (Cortes 16) (ω^η) 16) d 1) 5 (ω^ζ)

def Completa (f : Descenso.{w}) (d : O.{w}) (S : Set Palabra) :=
  S ⊆ cod f d ∧ Copia lexN S (ω^(ω^d))

private theorem ancho1 (p : η ≤ ξ) : ∀ b < ω^ξ, b+ω^η ≤ ω^ξ := by
  intro b hb
  have q := intervalo (θ:=0) (by simpa using hb : b < 0+ω^ξ)
    ((opow_le_opow_iff_right one_lt_omega0).mpr p)
  simpa using q

private theorem ancho2 (q : ζ ≤ η) (ξ : O.{w}) :
    ∀ b < ω^ξ + ω^η, b+ω^ζ ≤ ω^ξ + ω^η := by
  intro b hb
  exact intervalo hb ((opow_le_opow_iff_right one_lt_omega0).mpr q)

private theorem pos2 (ξ η : O.{w}) : 0 < ω^ξ + ω^η := add_pos_of_right (opow_pos _ omega0_pos) _

theorem primer_sistema (e : TresBandas f ξ η ζ) (h : 0<ξ) (hn : ξ < ω^ξ)
    (c : Completa f (Exponente ξ η ζ) S) : Primero f ξ η ζ S := by
  have u := sistema_inicial f h hn 4
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho1 e.primera) u 2
  have w := reunir_en_banda e.final (pos2 ξ η) (opow_pos _ omega0_pos)
    (ancho2 e.segunda ξ) v 1
  exact w.realiza c.1 c.2

theorem segundo_sistema (e : TresBandas f ξ η ζ) (h : 0<η) (hn : η < ω^η)
    (c : Completa f (Exponente ξ η ζ) S) : Segundo f ξ η ζ S := by
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<3) (bosque_codigos f (ω^ξ))
  have v := sistema_superior e.medio (opow_pos _ omega0_pos) h hn (ancho1 e.primera) u 3
  have w := reunir_en_banda e.final (pos2 ξ η) (opow_pos _ omega0_pos)
    (ancho2 e.segunda ξ) v 2
  exact w.realiza c.1 c.2

theorem tercer_sistema (e : TresBandas f ξ η ζ) (h : 0<ζ) (hn : ζ < ω^ζ)
    (c : Completa f (Exponente ξ η ζ) S) : Tercero f ξ η ζ S := by
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<16) (bosque_codigos f (ω^ξ))
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho1 e.primera) u 15
  have w := sistema_superior e.final (pos2 ξ η) h hn (ancho2 e.segunda ξ) v 5
  exact w.realiza c.1 c.2

end Particion592.Rangos

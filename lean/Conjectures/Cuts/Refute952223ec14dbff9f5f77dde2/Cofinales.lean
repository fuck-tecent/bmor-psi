import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Copias

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Cofinales.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Elección simultánea de los descensos en las tres bandas

La condición de numerabilidad se da explícitamente mediante una
enumeración que contiene todos los ordinales menores que γ.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

def Numerable (γ : O.{w}) := ∃ e : ℕ → O.{w}, ∀ i < γ, ∃ n, e n = i

private def maximo (e : ℕ → O.{w}) (d : O.{w}) : ℕ → O.{w}
  | 0 => 0
  | n+1 => if e n < d then max (maximo e d n) (e n) else maximo e d n

variable {d γ a b ξ η ζ : O.{w}}

private theorem maximo_menor (e : ℕ → O.{w}) (hd : 0 < d) (n : ℕ) : maximo e d n < d := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [maximo]
    split
    · exact max_lt ih ‹_›
    · exact ih

private theorem maximo_mono (e : ℕ → O.{w}) (d : O.{w}) : Monotone (maximo e d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [maximo]
  split
  · exact le_max_left _ _
  · exact le_rfl

private def saltos (e : ℕ → O.{w}) : Saltos.{w} := ⟨maximo e,fun _ h => maximo_menor e h⟩

def Abundante (f : Saltos.{w}) (γ : O.{w}) : Prop :=
  ∀ d ≤ γ, Limite d → ∀ i < d, ∀ n : ℕ, ∃ m > n, i < f.baja d m

theorem saltos_suficientes (num : Numerable γ) : ∃ g : Saltos.{w}, Abundante g γ := by
  obtain ⟨e,he⟩ := num
  refine ⟨saltos e,?_⟩
  intro d hd lim i hi n
  have a : i+1 < d := by
    have le : i+1 ≤ d := by rw [← Order.succ_eq_add_one];exact Order.succ_le_of_lt hi
    exact lt_of_le_of_ne le (fun eq => lim.2 ⟨i,eq.symm⟩)
  obtain ⟨k,hk⟩ := he _ (a.trans_le hd)
  have b : e k ≤ maximo e d (k+1) := by
    rw [maximo]
    split
    · exact le_max_right _ _
    · rw [hk] at *
      contradiction
  refine ⟨k+n+1,by omega,?_⟩
  have t := (maximo_mono e d) (show k+1 ≤ k+n+1 by omega)
  change i < maximo e d (k+n+1)
  apply lt_of_lt_of_le _ (b.trans t)
  rw [hk]
  exact lt_add_of_pos_right _ zero_lt_one

private theorem limite_restar (ha : a < d) (hd : Limite d) : Limite (d-a) := by
  have h := Ordinal.add_sub_cancel_of_le ha.le
  constructor
  · intro eq
    rw [eq,add_zero] at h
    exact ha.ne h
  rintro ⟨b,hb⟩
  apply hd.2
  exact ⟨a+b,by rw [add_assoc,← hb,h]⟩

theorem cofinal_desde {g : Saltos.{w}} (h : Abundante g γ)
    (ha : a < d) (hd : Limite d) (le : d ≤ γ) (i : O.{w}) (hi : i < d) (n : ℕ) :
    ∃ m > n, i < a + g.baja (d-a) m := by
  have e := Ordinal.add_sub_cancel_of_le ha.le
  have t : d-a ≤ γ := (le_add_self.trans e.le).trans le
  have b : i-a < d-a := by
    apply (add_lt_add_iff_left a).mp
    rw [e]
    rcases le_total i a with z|z
    · simpa [Ordinal.sub_eq_zero_iff_le.mpr z] using ha
    · rwa [Ordinal.add_sub_cancel_of_le z]
  obtain ⟨m,hm,q⟩ := h _ t (limite_restar ha hd) _ b n
  refine ⟨m,hm,?_⟩
  have x := (add_lt_add_iff_left a).mpr q
  rcases le_total i a with z|z
  · exact lt_of_le_of_lt (z.trans le_self_add) x
  · rwa [Ordinal.add_sub_cancel_of_le z] at x

theorem cofinal_en_bandas {g : Saltos.{w}} (h : Abundante g γ) (a b : O.{w}) :
    Cofinal (g.enBandas a b) γ := by
  intro d le hd i hi n
  by_cases l : b < d
  · obtain ⟨m,hm,t⟩ := cofinal_desde h l hd le i hi n
    exact ⟨m,hm,by simpa [Saltos.enBandas,l] using t⟩
  by_cases e : a < d
  · obtain ⟨m,hm,t⟩ := cofinal_desde h e hd le i hi n
    exact ⟨m,hm,by simpa [Saltos.enBandas,e,l] using t⟩
  obtain ⟨m,hm,t⟩ := h _ le hd i hi n
  exact ⟨m,hm,by simpa [Saltos.enBandas,l,e] using t⟩

theorem representacion (num : Numerable (Exponente ξ η ζ)) (x : η ≤ ξ) (y : ζ ≤ η) :
    ∃ f : Descenso.{w}, TresBandas f ξ η ζ ∧ Cofinal f (Exponente ξ η ζ) ∧
      ∀ n, Copia lexN (Fisicos f (Exponente ξ η ζ) n) (H (Exponente ξ η ζ)) := by
  obtain ⟨g,hg⟩ := saltos_suficientes num
  have u := cofinal_en_bandas hg (ω^ξ) (ω^ξ+ω^η)
  exact ⟨_,g.tres x y,u,copia_fisica u le_rfl⟩

end Particion592.Rangos

import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Codigos

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Sistemas.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Construcción recursiva de los sistemas de grupos en los códigos.
Las elecciones de un factor y de la fibra correspondiente se combinan
con Grupos.anexar. Este archivo instancia el esquema de las cotas. -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

abbrev Prueba := Set Palabra → Prop

variable {f : Descenso.{w}} {θ κ d ξ : O.{w}} {K L : ℕ} {P : Prueba}

def Respeta (f : Descenso.{w}) (θ κ : O.{w}) : Prop :=
  ∀ d ≤ κ, Limite d → Limite (θ+d) ∧
    ∀ m, ∃ i < d, f.paso (θ+d) m = θ+i

theorem desde_cero (f : Descenso.{w}) (κ : O.{w}) : Respeta f 0 κ := by
  intro d _ h
  simp only [zero_add]
  exact ⟨h,fun m => ⟨_,f.menor d h m,rfl⟩⟩

def Expandir (f : Descenso.{w}) (θ d : O.{w}) (g : ∀ i : O.{w}, i < d → ℕ → Prueba)
    (k : ℕ) (S : Set Palabra) : Prop :=
  (∃ i, ∃ h : i < d, d=i+1 ∧ ∃ m,
    Grupos (g i h) k (hijos f (θ+i) '' Fibra cabecera S m)) ∨
  (Limite d ∧ ∃ i, ∃ h : i < d, ∃ m, f.paso (θ+d) m = θ+i ∧
    g i h k (List.tail '' Fibra cabecera S m))

theorem no_expandir (f : Descenso.{w}) (θ : O.{w})
    (g : ∀ i : O.{w}, i < 0 → ℕ → Prueba) (k : ℕ) (S : Set Palabra) :
    ¬ Expandir f θ 0 g k S := by
  rintro (⟨i,h,_⟩|⟨h,_⟩)
  · exact not_lt_zero h
  · exact h.1 rfl

theorem generar (ajuste : Respeta f θ κ) (p : O.{w} → ℕ → Prueba)
    (vacio : ∀ d, ∀ x, p d 0 {x})
    (regla : ∀ d ≤ κ, ∀ k, L ≤ k → k ≤ K → ∀ S ⊆ cod f (θ+d),
      Expandir f θ d (fun i _ => p i) (k+1) S → p d (k+1) S) :
    Esquema lexN (fun d => cod f (θ+d)) cabecera p κ K L where
  asim := lex_asim
  orden _ _ _ g _ h := por_cabecera g h
  libre d _ x := vacio d x
  sucesor i h k l u S inc falla m := by
    have mem : ∀ x ∈ Fibra cabecera S m, x ∈ cod f (θ+i+1) := by
      intro x hx
      rw [add_assoc]
      exact inc hx.1
    refine ⟨hijos f (θ+i),?_,?_,?_⟩
    · exact fun x hx y hy => hijos_crecen (mem x hx) (mem y hy) (hx.2.trans hy.2.symm)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨(hijos_cantidad (mem x hx)).trans hx.2,(hijos_spec (mem x hx)).2⟩
    · intro g
      exact falla (regla _ h _ l u S inc (.inl ⟨i,lt_add_of_pos_right _ zero_lt_one,rfl,m,g⟩))
  limite d h lim k l u S inc falla m := by
    obtain ⟨eslim,ley⟩ := ajuste d h lim
    obtain ⟨i,hi,eq⟩ := ley m
    refine ⟨i,hi,List.tail,?_,?_,?_⟩
    · exact fun x hx y hy => cola_crece (inc hx.1) (inc hy.1) (hx.2.trans hy.2.symm)
    · rintro _ ⟨x,hx,rfl⟩
      have e := en_limite eslim (inc hx.1)
      rw [hx.2,eq] at e
      exact e
    · intro g
      exact falla (regla _ h _ l u S inc (.inr ⟨lim,i,hi,m,eq,g⟩))

/-- En d=0 solo cabe un grupo. Al subir se admiten grupos en la misma
rama o en ramas distintas, repartidos en orden. -/
def Reunir (f : Descenso.{w}) (θ : O.{w}) (P : Prueba) (d : O.{w}) (n : ℕ) (S : Set Palabra) : Prop :=
  if n=0 then S.Nonempty else
    (d=0 ∧ n=1 ∧ P S) ∨ Expandir f θ d (fun i _ => Reunir f θ P i) n S
termination_by d

theorem esquema_reunir (ajuste : Respeta f θ κ) (P : Prueba) (K : ℕ) :
    Esquema lexN (fun d => cod f (θ+d)) cabecera (Reunir f θ P) κ K := by
  refine generar ajuste _ ?_ ?_
  · intro d x
    rw [Reunir]
    simp only [↓reduceIte]
    exact ⟨x,rfl⟩
  intro d _ k _ _ S _ paso
  rw [Reunir]
  split
  · omega
  · exact .inr paso

theorem inicio_reunir (h : Perdida lexN θ (cod f θ) P) :
    Perdida lexN θ (cod f (θ+0)) (Reunir f θ P 0 1) := by
  obtain ⟨R,z,lt,hip⟩ := h
  rw [add_zero]
  refine ⟨R,z,lt,?_⟩
  intro S inc mal
  apply hip _ inc
  intro p
  apply mal
  rw [Reunir]
  split
  · omega
  · exact .inl ⟨rfl,rfl,p⟩

theorem reunir_en_banda (ajuste : Respeta f θ κ) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (inicio : Perdida lexN θ (cod f θ) P) (n : ℕ) :
    Perdida lexN (θ+κ) (cod f (θ+κ)) (Reunir f θ P κ (n+1)) := by
  have base : Tope lexN θ (cod f (θ+0)) := by simpa using tope_codigos f θ
  exact transferencia (esquema_reunir ajuste P n) hθ hk ancho base
    (inicio_reunir inicio) le_rfl

def dos_grados (debil fuerte : Prueba) : ℕ → Prueba
  | 0 => fun T => T.Nonempty
  | 1 => debil
  | 2 => fuerte
  | _ => fun _ => False

/-- Dos grupos débiles en hijos diferentes o uno fuerte en un hijo. -/
def Reforzar (f : Descenso.{w}) (θ : O.{w}) (p : O.{w} → Prueba) (d : O.{w}) (S : Set Palabra) : Prop :=
  Expandir f θ d (fun i _ => dos_grados (p i) (Reforzar f θ p i)) 2 S
termination_by d

def Arboles (f : Descenso.{w}) (θ : O.{w}) (p : O.{w} → Prueba) : ℕ → O.{w} → Prueba
  | 0 => p
  | n+1 => Reforzar f θ (Arboles f θ p n)

private theorem paleta (p : O.{w} → Prueba) (j : ℕ) (d : O.{w}) :
    niveles (Arboles f θ p) j d =
    dos_grados (Arboles f θ p j d) (Reforzar f θ (Arboles f θ p j) d) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp only [niveles,dos_grados,Arboles]
  | _+3 => rfl

theorem esquema_arboles (ajuste : Respeta f θ κ) (p : O.{w} → Prueba) (n : ℕ) :
    Esquema lexN (fun d => cod f (θ+d)) cabecera (niveles (Arboles f θ p) n) κ 1 1 := by
  refine generar ajuste _ ?_ ?_
  · intro d x
    exact ⟨x,rfl⟩
  intro d _ k lo hi S _ h
  have eq : k=1 := by omega
  subst k
  simp only [paleta,dos_grados] at h ⊢
  rw [Reforzar]
  exact h

/-- Bifurcaciones en el sumando inicial, con una elección en cada punta. -/
theorem sistema_inicial (f : Descenso.{w}) (pos : 0<ξ) (np : ξ < ω^ξ) (n : ℕ) :
    Perdida lexN (ω^ξ) (cod f (ω^ξ)) (Arboles f 0 (fun _ => Cortes 1) n (ω^ξ)) := by
  have inicio : ∀ d ≤ ω^ξ, ∀ T ⊆ cod f (0+d),
      ¬ Cortes 1 T → Tope lexN (0:O.{w}) T := by
    intro d _ T inc falta alto
    rw [zero_add] at inc
    apply falta
    apply hay_cortes (bosque_codigos f d) inc
    exact alto.bajar (by simp)
  have base : Tope lexN (0:O.{w}) (cod f (0+0)) := by simpa using tope_codigos f 0
  have e := bifurcaciones (Arboles f 0 fun _ => Cortes 1)
    (esquema_arboles (desde_cero f (ω^ξ)) _) pos np base inicio n
  simpa only [zero_add] using e

/-- Al comenzar con un requisito dentro del bloque de base, se pueden
exigir n bifurcaciones por encima de esa base. -/
theorem sistema_superior (ajuste : Respeta f θ (ω^ξ)) (hθ : 0 < θ)
    (pos : 0<ξ) (np : ξ < ω^ξ) (ancho : ∀ b, b < θ → b + ω^ξ ≤ θ)
    (inicio : Perdida lexN θ (cod f θ) P) (n : ℕ) :
    Perdida lexN (θ+ω^ξ) (cod f (θ+ω^ξ))
      (Arboles f θ (fun d => Reunir f θ P d 1) n (ω^ξ)) := by
  have base : Tope lexN θ (cod f (θ+0)) := by simpa using tope_codigos f θ
  refine bifurcaciones _ (esquema_arboles ajuste _) pos np base ?_ n
  exact fun _ hd _ inc mal => un_grupo (esquema_reunir ajuste P 0) hθ
    (opow_pos _ omega0_pos) ancho base (inicio_reunir inicio) hd inc mal

end Particion592.Rangos

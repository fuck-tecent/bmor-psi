import Mathlib
import Conjectures.FiveFlow.BlockedPassage

private theorem FFDir.deficit : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    (∀ d f a w, Double d f a → Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w → 2 ≤ (Zeros (Lift d f a w)).card)) := by
  classical
  intro V E _ _ _ _ t h K ZI Cut Path Rim Wall Double Flip Lift Zeros d f a w double path
  obtain ⟨S,T,_,first,second,dis⟩ := double
  obtain ⟨i,hi,_,zi⟩ := Conjectures.FiveFlow.BlockedPassage V E t h d f a S w first path
  obtain ⟨j,hj,_,zj⟩ := Conjectures.FiveFlow.BlockedPassage V E t h d f a T w second path
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp dis hi (e.symm ▸ hj)
  exact Finset.one_lt_card.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,zi⟩,
      j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,zj⟩,ne⟩

theorem Conjectures.FiveFlow.DeepDirectionDeficit : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Layers : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → Double d f a
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    (Layers → ∀ d u e f, Cycle d u → Private e f → u e ≠ 0 → ∀ a : K, a ≠ 0 → 2 ≤ (Zeros (Line f u a)).card)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Cut Long Circ Private Rim Wall Double Zeros Layers Cycle
    Line layers d u e f cycle priv nz a ha
  have long : e ∈ Long t h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => nz ((cycle.2.1 e).2 eq)⟩
  have sign : u e = 1 ∨ u e = -1 := by
    have le := abs_le.mp (cycle.2.1 e).1
    omega
  let w := fun j => u e * u j - if j = e then 1 else 0
  let b := a * (u e : K)
  have nb : b ≠ 0 := by
    rcases sign with p|p <;> simp [b,p,ha]
  have val (j) : w j = 0 ∨ (w j = 1 ∧ j ≠ e) ∨ (w j = -1 ∧ j ≠ e) := by
    by_cases same : j = e
    · subst j
      rcases sign with p|p <;> simp [w,p]
    have small := abs_le.mp (cycle.2.1 j).1
    rcases sign with p|p <;> simp [w,p,same] <;> omega
  have bal (x) : ZI t h w x = (if h e = x then 1 else 0) - (if t e = x then 1 else 0) := by
    have step (j) : ((if t j = x then w j else 0) - (if h j = x then w j else 0)) =
        u e * ((if t j = x then u j else 0) - (if h j = x then u j else 0)) +
        if j = e then ((if h e = x then 1 else 0) - (if t e = x then 1 else 0)) else 0 := by
      by_cases eq : j = e
      · subst j
        simp only [w,ite_true]
        split_ifs <;> ring
      · simp only [w,ite_eq_right eq,sub_zero,add_zero,mul_sub,mul_ite,mul_zero]
    dsimp only [ZI]
    simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    have c := cycle.2.2 x
    dsimp only [ZI] at c
    rw [c,mul_zero,zero_add]
  have eq : Line f u a = fun j => f j + b * ((w j : K) + if j=e then 1 else 0) := by
    funext j
    dsimp only [Line,b,w]
    rcases sign with p|p <;> simp [p,Int.cast_ite]
  rw [eq]
  exact FFDir.deficit V E t h e f b w (layers e long f priv b nb) ⟨val,bal⟩

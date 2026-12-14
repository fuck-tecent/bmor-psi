import Mathlib
import Conjectures.FiveFlow.LineCollisionMass
import Conjectures.FiveFlow.TransferDirection
import Conjectures.FiveFlow.ReachableWall
import Conjectures.FiveFlow.BlockedPassage

private theorem FFMove.blockade : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Bad : (E → K) → (E → ℤ) → Finset K := fun f u => Finset.univ.filter (fun a => (Zeros (Line f u a)).Nonempty)
    let Rich : (E → K) → (E → ℤ) → Prop := fun f u => ∀ a, (Zeros (Line f u a)).card ≠ 1
    let BaseLine : E → (E → ℤ) → (E → K) → Prop := fun d u f => Circ t h f ∧ f d = 0 ∧ ∀ e, u e = 0 → f e ≠ 0
    (Stuck → ∀ d u f, Cycle d u → BaseLine d u f → (Bad f u).card < 5 → Rich f u)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Long Circ Arc Reach Private Safe Free Zeros Stuck Cycle
    Line Bad Rich BaseLine stuck d u f cycle base few s only
  let g := Line f u s
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp only
  have iz (j) : g j = 0 ↔ j = e := by
    have hh := Finset.ext_iff.mp he j
    simpa only [Zeros,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using hh
  have nz : u e ≠ 0 := by
    intro h0
    exact base.2.2 e h0 (by simpa [g,Line,h0] using (iz e).mpr rfl)
  have priv : Private e g := by
    refine ⟨?_,iz⟩
    intro x
    have cast : BI t h (fun j => (u j : K)) x = 0 := by
      have heq := congrArg (fun n : ℤ => (n : K)) (cycle.2.2 x)
      simpa only [BI,ZI,Int.cast_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero] using heq
    have add : BI t h g x = BI t h f x + s * BI t h (fun j => (u j : K)) x := by
      dsimp only [BI,g,Line]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [add,cast,base.1 x,mul_zero,add_zero]
  obtain ⟨q,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Bad f u).card < (Finset.univ : Finset K).card by
      rw [Finset.card_univ]
      change _ < Fintype.card (ZMod 5)
      rwa [ZMod.card])
  have full (i) : Line f u q i ≠ 0 := fun hz =>
    good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩⟩)
  let a := q-s
  have ha : a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro same
    subst q
    exact full e ((iz e).mpr rfl)
  have update : Line f u q = Line g u a := by
    funext i
    dsimp only [Line,g,a]
    ring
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
  have eq : Line g u a = fun j => g j + b * ((w j : K) + if j=e then 1 else 0) := by
    funext j
    dsimp only [Line,b,w]
    rcases sign with p|p <;> simp [p,Int.cast_ite]
  have wall := Conjectures.FiveFlow.ReachableWall V E t h e g b (stuck e long g priv b nb)
  obtain ⟨j,_,_,hz⟩ := Conjectures.FiveFlow.BlockedPassage V E t h e g b _ w wall ⟨val,bal⟩
  apply full j
  rw [update,eq]
  exact hz

theorem Conjectures.FiveFlow.MobileLineCriterion : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    let Tangent : Prop := ∃ d b, d ≠ b ∧ t d ≠ h d ∧ t b ≠ h b ∧ ∃ f g, Private d f ∧ Private b g ∧ ChargeTransfer d b f g
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Motion : E → (E → ℤ) → Prop := fun d u => Cycle d u ∧ ∃ b, b ≠ d ∧ ∃ f a, Private d f ∧ a ≠ 0 ∧ Private b (Line f u a)
    let Rich : (E → K) → (E → ℤ) → Prop := fun f u => ∀ a, (Zeros (Line f u a)).card ≠ 1
    let BaseLine : E → (E → ℤ) → (E → K) → Prop := fun d u f => Circ t h f ∧ f d = 0 ∧ ∀ e, u e = 0 → f e ≠ 0
    let Width : (E → ℤ) → ℕ := fun u => (Finset.univ.filter (fun e => u e ≠ 0)).card
    let ExcessLine : (E → K) → (E → ℤ) → ℕ := fun f u => ∑ a : K, ((Zeros (Line f u a)).card - 1)
    let SparseLine : Prop := ∃ d u f, Motion d u ∧ BaseLine d u f ∧ Rich f u ∧ Width u < ExcessLine f u + 5
    (Stuck → Tangent → (Full t h ↔ SparseLine))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Long Circ Full Arc Reach Path Private Safe Free Flip Lift Zeros
    Stuck ChargeTransfer Tangent Cycle Line Motion Rich BaseLine Width ExcessLine SparseLine
    stuck tangent
  let Bad := fun (g : E → K) (w : E → ℤ) =>
    Finset.univ.filter (fun a => (Zeros (Line g w a)).Nonempty)
  have size : (Finset.univ : Finset K).card = 5 := by
    rw [Finset.card_univ]
    exact ZMod.card 5
  have linear (g : E → K) (w : E → ℤ) (s : K) (p : E)
      (circ : Circ t h g) (cycle : Cycle p w) : Circ t h (Line g w s) := by
    intro x
    have cast : BI t h (fun j => (w j : K)) x = 0 := by
      have heq := congrArg (fun n : ℤ => (n : K)) (cycle.2.2 x)
      simpa only [BI,ZI,Int.cast_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero] using heq
    have add : BI t h (Line g w s) x = BI t h g x + s * BI t h (fun j => (w j : K)) x := by
      dsimp only [BI,Line]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [add,cast,circ x,mul_zero,add_zero]
  constructor
  · rintro ⟨f,circ,full⟩
    obtain ⟨d,u,m⟩ := Conjectures.FiveFlow.TransferDirection V E t h tangent
    let g := Line f u (-f d)
    have base : BaseLine d u g := by
      refine ⟨linear _ _ _ d circ m.1,?_,?_⟩
      · simp [g,Line,m.1.1]
      · intro e hz
        simpa [g,Line,hz] using full e
    have missing : f d ∉ Bad g u := by
      intro hm
      obtain ⟨e,he⟩ := (Finset.mem_filter.mp hm).2
      have zero : Line g u (f d) e = 0 := (Finset.mem_filter.mp he).2
      apply full e
      rw [← zero]
      dsimp only [Line,g]
      ring
    have few : (Bad g u).card < 5 := by
      rw [← size]
      exact Finset.card_lt_card ⟨Finset.subset_univ _,fun sub => missing (sub (Finset.mem_univ _))⟩
    have rich := FFMove.blockade V E t h stuck d u g m.1 base few
    refine ⟨d,u,g,m,base,rich,?_⟩
    have mass : Width u = ExcessLine g u + (Bad g u).card :=
      (Conjectures.FiveFlow.LineCollisionMass V E t h d u g m.1 base).1
    omega
  · rintro ⟨d,u,f,m,base,_,lt⟩
    have mass : Width u = ExcessLine f u + (Bad f u).card :=
      (Conjectures.FiveFlow.LineCollisionMass V E t h d u f m.1 base).1
    obtain ⟨s,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Bad f u).card < (Finset.univ : Finset K).card by omega)
    refine ⟨_,linear f u s d base.1 m.1,?_⟩
    intro i hz
    exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩⟩)

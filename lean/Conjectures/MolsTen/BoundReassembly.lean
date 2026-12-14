import Mathlib
import Conjectures.MolsTen.ResolutionToMate

theorem Conjectures.MolsTen.BoundReassembly : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  exact (∀ F E s, Four F → Cover F E → Normal F s → 1 ≤ s → s < 10 → Clean F s → Tight F E s → ∃ P, Five P ∧ Maximal P s)) := by
  classical
  dsimp only
  intro F E s hf he hn hs hs' clean tight
  obtain ⟨P,hP,hF,hE⟩ := Conjectures.MolsTen.ResolutionToMate F E hf he
  have old (i : Fin 4) : P i.castSucc = F i := congrFun hF i
  let c : Fin 3 ↪ Fin 5 := ⟨fun i => i.castSucc.castSucc,
    (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)⟩
  refine ⟨P,hP,hs,hs',⟨c,_,hn.2.2.1,fun i => ?_⟩,?_⟩
  · change (Finset.image (P i.castSucc.castSucc) _).card = s
    rw [old]
    exact hn.2.2.2 i
  rintro e U t _ ht ⟨hu,himg⟩
  by_contra! hst
  by_cases hh : ∃ i, e i = Fin.last 4
  · obtain ⟨i,hi⟩ := hh
    have others : ∀ a : Fin 3, ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ j ≠ k := by decide
    obtain ⟨j,k,hji,hki,hjk⟩ := others i
    let u := (e j).castPred (by rw [← hi]; exact e.injective.ne hji)
    let v := (e k).castPred (by rw [← hi]; exact e.injective.ne hki)
    have uj : u.castSucc = e j := Fin.castSucc_castPred _ _
    have vk : v.castSucc = e k := Fin.castSucc_castPred _ _
    have uv : u ≠ v := fun h => hjk (e.injective (uj.symm.trans
      ((congrArg Fin.castSucc h).trans vk)))
    apply tight u v uv U t hst ht hu
      (by rw [← old, uj, himg]) (by rw [← old, vk, himg])
    let fib := fun a => Finset.univ.filter (fun x => P 4 x = a)
    have inj : Function.Injective fib := by
      intro a b h
      obtain ⟨x,hx⟩ := (hP 4 0 (by decide)).2 (a,0)
      have ha := (Prod.mk.inj hx).1
      have hxb : x ∈ fib b := h ▸ (show x ∈ fib a from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      exact ha.symm.trans (Finset.mem_filter.mp hxb).2
    have hits : E.filter (fun T => ¬ Disjoint T U) = (U.image (P 4)).image fib := by
      change Finset.univ.image fib = E at hE
      ext T
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hT,htU⟩
        rw [← hE] at hT
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x,hx,hxU⟩ := Finset.not_disjoint_iff.mp htU
        exact ⟨a,Finset.mem_image.mpr ⟨x,hxU,(Finset.mem_filter.mp hx).2⟩,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        rw [← hE]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.not_disjoint_iff.mpr
          ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hx⟩⟩
    rw [hits,Finset.card_image_of_injective _ inj]
    exact (show (U.image (P (Fin.last 4))).card = t by rw [← hi,himg])
  · push Not at hh
    let f := fun i => (e i).castPred (hh i)
    have key (i) : (f i).castSucc = e i := Fin.castSucc_castPred _ _
    have inj : Function.Injective f := by
      intro i j h
      apply e.injective
      rw [← key i, ← key j,h]
    apply clean ⟨f,inj⟩ U t hst ht hu
    intro i
    change (U.image (F (f i))).card = t
    rw [← old,key,himg]

import Conjectures.Goldbach.Anon13Eventual.ApQDefs

namespace AP.Q

open Primrec

theorem pr_pureP {α : Type} [Primcodable α] : Primrec (@pureP α) :=
  list_cons.comp (pair (const ([] : Clause)) Primrec.id) (const [])

theorem pr_bindP {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {p : γ → Path α} {f : γ → α → Path β} (hp : Primrec p) (hf : Primrec₂ f) :
    Primrec (fun x => bindP (p x) (f x)) := by
  unfold bindP
  refine list_flatMap hp (Primrec₂.mk ?_)
  refine list_map (hf.comp fst (snd.comp snd)) (Primrec₂.mk ?_)
  exact pair (list_append.comp (fst.comp (snd.comp fst)) (fst.comp snd)) (snd.comp snd)

private theorem pr_readBranch (z : ℤ) : Primrec (fun p : MP => ([(p,z)],z)) :=
  pair (list_cons.comp (pair Primrec.id (const z)) (const [])) (const z)

theorem pr_readP : Primrec readP :=
  list_cons.comp (pr_readBranch 0)
    (list_cons.comp (pr_readBranch 1) (list_cons.comp (pr_readBranch (-1)) (const [])))

theorem exact_pureP {α : Type} (e : Env) (a : α) : Exact e (pureP a) a := by
  intro b
  simp [Out, pureP, Holds]

theorem exact_readP (e : Env) (p : MP) : Exact e (readP p) (sg (ev e p)) := by
  intro b
  simp only [Out, readP, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    or_and_right, exists_or]
  simp only [and_assoc, exists_eq_left, Holds, List.forall_mem_singleton]
  unfold sg
  split_ifs <;> simp

private theorem holds_append (e : Env) (c d : Clause) :
    Holds e (c ++ d) ↔ Holds e c ∧ Holds e d := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

theorem out_bindP {α β : Type} (e : Env) (p : Path α) (f : α → Path β) (b : β) :
    Out e (bindP p f) b ↔ ∃ a, Out e p a ∧ Out e (f a) b := by
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨⟨c, a⟩, hc, h⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨d, b'⟩, hd, h'⟩ := List.mem_map.mp h
    change (c ++ d, b') = (s, b) at h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    obtain ⟨hec, hed⟩ := (holds_append e c d).mp he
    exact ⟨a, ⟨c, hc, hec⟩, d, hd, hed⟩
  · rintro ⟨a, ⟨c, hc, hec⟩, d, hd, hed⟩
    refine ⟨c ++ d, ?_, (holds_append e c d).mpr ⟨hec, hed⟩⟩
    exact List.mem_flatMap.mpr ⟨(c, a), hc, List.mem_map.mpr ⟨(d, b), hd, rfl⟩⟩

theorem Exact.bind {α β : Type} {e : Env} {p : Path α} {a : α} {f : α → Path β} {b : β}
    (hp : Exact e p a) (hf : Exact e (f a) b) : Exact e (bindP p f) b := by
  intro y
  rw [out_bindP]
  unfold Exact at hp hf
  simp only [hp, exists_eq_left, hf]

end AP.Q

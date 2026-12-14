import Conjectures.Goldbach.Anon13Eventual.ApQEOneDefs
import Conjectures.Goldbach.Anon13Eventual.ApUP
import Conjectures.Goldbach.Anon13Eventual.ApSample
import Conjectures.Goldbach.Anon13Eventual.ApRootTest

/-! Correctness of a single existential elimination.
Zero specializations must be omitted from the sample polynomial, but their
sign conditions are still checked at every sample. -/
namespace AP.Q
open Primrec Polynomial

namespace QEOne

private theorem pr_atEnd (b : Bool) : Primrec (atEnd b) := by
  have hs : Primrec (fun v : (UP × ℤ) × Path Bool =>
      bindP (infP v.1.1 b) fun s => if s = v.1.2 then v.2 else []) := by
    refine pr_bindP (pr_infP.comp (fst.comp fst) (const b)) (Primrec₂.mk ?_)
    exact Primrec.ite (Primrec.eq.comp snd (snd.comp (fst.comp fst))) (snd.comp fst) (const [])
  exact list_foldr Primrec.id (const (pureP true)) (hs.comp₂ .right)

private theorem pr_attach : Primrec₂ attach := by
  refine Primrec₂.mk ?_
  unfold attach
  refine pr_bindP (pr_leadP.comp fst) (Primrec₂.mk ?_)
  refine pr_bindP (snd.comp fst) (Primrec₂.mk ?_)
  exact pr_pureP.comp (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (const 0))
    snd (pr_umul.comp (fst.comp (fst.comp fst)) snd))

private theorem pr_productP : Primrec productP :=
  list_foldr (h := fun (_ : Tests) (v : (UP × ℤ) × Path UP) => attach v.1.1 v.2)
    Primrec.id (const (pureP oneU))
    (Primrec₂.mk (pr_attach.comp (fst.comp (fst.comp snd)) (snd.comp snd)))

private theorem pr_accepting : Primrec accepting := by
  unfold accepting
  refine list_flatMap Primrec.id (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true))
    (list_cons.comp (fst.comp snd) (const [])) (const [])

private theorem sat_accepting (e : Env) (ps : Path Bool) :
    Sat e (accepting ps) ↔ Out e ps true := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨⟨d,s⟩,hd,hs⟩ := List.mem_flatMap.mp hc
    cases s with
    | false => simp at hs
    | true =>
      simp at hs
      exact ⟨c,hs.symm ▸ hd,he⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨(c,true),hc,by simp⟩,he⟩

private theorem out_append (e : Env) (p q : Path Bool) :
    Out e (p ++ q) true ↔ Out e p true ∨ Out e q true := by
  simp only [Out, List.mem_append, or_and_right, exists_or]

private theorem bind_out {α β : Type} {e : Env} {p : Path α} {a : α}
    (hp : Exact e p a) (f : α → Path β) (b : β) :
    Out e (bindP p f) b ↔ Out e (f a) b := by
  rw [out_bindP]
  unfold Exact at hp
  simp only [hp, exists_eq_left]

private theorem out_atEnd (e : Env) (b : Bool) (ts : Tests) :
    Out e (atEnd b ts) true ↔ ∀ t ∈ ts, infSign (uv e t.1) b = t.2 := by
  induction ts with
  | nil => simp [atEnd,Out,pureP,Holds]
  | cons t ts ih =>
    change Out e (bindP (infP t.1 b) (fun s => if s = t.2 then atEnd b ts else [])) true ↔ _
    rw [bind_out (exact_infP e t.1 b), List.forall_mem_cons]
    split
    · rename_i hs
      simp only [hs,true_and,ih]
    · rename_i hs
      simp [hs,Out]

private theorem product_spec (e : Env) (ts : Tests) :
    ∃ p, Exact e (productP ts) p ∧ uv e p ≠ 0 ∧
      ∀ t ∈ ts, uv e t.1 ≠ 0 → uv e t.1 ∣ uv e p := by
  induction ts with
  | nil => exact ⟨oneU, exact_pureP e _, by rw [uv_one]; exact one_ne_zero, by simp⟩
  | cons t ts ih =>
    obtain ⟨p,hp,hp0,hcov⟩ := ih
    have he : Exact e (productP (t::ts)) (if uv e t.1 = 0 then p else umul t.1 p) := by
      change Exact e (attach t.1 (productP ts)) _
      unfold attach
      refine (exact_leadP e _).bind (hp.bind ?_)
      simp only [sg_eq_zero, leadingCoeff_eq_zero]
      exact exact_pureP e _
    refine ⟨_,he,?_⟩
    rw [List.forall_mem_cons]
    by_cases h : uv e t.1 = 0
    · rw [ite_eq_left h]
      exact ⟨hp0, fun hn => (hn h).elim, hcov⟩
    · rw [ite_eq_right h, uv_umul]
      exact ⟨mul_ne_zero h hp0, fun _ => dvd_mul_right _ _,
        fun u hu hn => dvd_mul_of_dvd_right (hcov u hu hn) _⟩

end QEOne

open QEOne

theorem pr_qeOne : Primrec qeOne := by
  have h : Primrec finiteP := by
    unfold finiteP
    refine pr_bindP pr_productP (Primrec₂.mk ?_)
    exact pr_witnessP.comp (pr_umul.comp snd (pr_uder.comp snd)) fst
  exact pr_accepting.comp (list_append.comp
    (list_append.comp (pr_atEnd false) (pr_atEnd true)) h)

theorem sat_qeOne (e : Env) (ts : Tests) : Sat e (qeOne ts) ↔ ∃ x, Fits e ts x := by
  obtain ⟨p,hp,hp0,hcov⟩ := product_spec e ts
  rw [qeOne, sat_accepting, out_append, out_append, out_atEnd, out_atEnd,
    finiteP, bind_out hp, out_witnessP, uv_umul, uv_uder, samples e ts _ hp0 hcov, Bool.exists_bool]

end AP.Q

import Conjectures.Goldbach.Ogp13DominantGlobal.DgFind
import Conjectures.Goldbach.Ogp13DominantGlobal.DgExists

namespace DG
open OG AP.Q

theorem select_cert {H : ℕ × List ℤ → ℕ} (hc : Computable H) :
    ∃ f : Input × ℕ → Cert, Computable f ∧ ∀ x j, Active x j →
      Ready x j (f (x,j)) (H ((f (x,j)).1,(f (x,j)).2.1)) := by
  let get := fun n : ℕ => (Encodable.decode (α := Cert) n).getD (0,[],0)
  have hg : Computable get :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const (0,[],0))).to_comp
  let check := fun (x : Input × ℕ) (n : ℕ) =>
    accept x (get n,H ((get n).1,(get n).2.1))
  have ht (x : Input × ℕ) : ∃ n, check x n = true := by
    have hex : ∃ p : Cert, Active x.1 x.2 → Ready x.1 x.2 p (H (p.1,p.2.1)) := by
      by_cases h : Active x.1 x.2
      · obtain ⟨hp,hd,hk,hj,hq⟩ := h
        obtain ⟨p,hp⟩ := enrich H x.1 x.2 hp hd hk hj hq
        exact ⟨p,fun _ => hp⟩
      · exact ⟨(0,[],0),fun ha => (h ha).elim⟩
    obtain ⟨p,hp⟩ := hex
    refine ⟨Encodable.encode p, ?_⟩
    unfold check
    have hgp : get (Encodable.encode p) = p := by unfold get; rw [Encodable.encodek]; rfl
    rw [hgp]
    exact (accept_iff _ _ _ _).mpr hp
  have hfn : Computable (fun z : (Input × ℕ) × ℕ => check z.1 z.2) := by
    have h := hg.comp (Computable.snd (α := Input × ℕ))
    exact pr_accept.to_comp.comp Computable.fst
      (h.pair (hc.comp ((Computable.fst.comp h).pair (Computable.fst.comp (Computable.snd.comp h)))))
  have hp : ComputablePred (fun z : (Input × ℕ) × ℕ => check z.1 z.2 = true) :=
    ⟨inferInstance, by simpa using hfn⟩
  have hf := Computable.find (P := fun x n => check x n = true) hp ht
  refine ⟨_, hg.comp hf, fun x j => ?_⟩
  exact (accept_iff _ _ _ _).mp (Nat.find_spec (ht (x,j)))

end DG

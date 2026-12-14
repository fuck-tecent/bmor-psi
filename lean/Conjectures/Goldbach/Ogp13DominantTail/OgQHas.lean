import Conjectures.Goldbach.Ogp13DominantTail.OgCongr
import Conjectures.Goldbach.Ogp13DominantTail.OgQDefs
import Conjectures.Goldbach.Anon13Eventual.ApElim
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Ogp13DominantTail.OgQPre
import Conjectures.Goldbach.Ogp13DominantTail.OgQGate

namespace OG.Q
open AP.Q

theorem sat_matchC (e : Env) (mode K M : ℕ) :
    Sat e (matchC mode (K,M)) ↔ Match mode M K (readSeq e) := by
  by_cases h : mode = 2
  · simp only [matchC, Match, ite_eq_left h, sat_anyN]
    exact exists_congr fun r => and_congr_right (sat_chooseC e mode K M r)
  · simp only [matchC, Match, ite_eq_right h, sat_allN]
    exact forall_congr' fun r => forall_congr' (sat_chooseC e mode K M r)

/-- Realize a parameter and a finite segment of the sequence in adjacent variable blocks. -/
private theorem realize (e : Env) (k : ℕ) (α : ℝ) (u : ℕ → ℂ) :
    ∃ (X : Fin 1 → ℂ) (V : Fin k → ℂ),
      let e' := setV (setV e 0 1 X) 1 k V
      (readAt e' 0).re = α ∧ ∀ n < k, readSeq e' n = u n := by
  let X : Fin 1 → ℂ := fun _ => α
  let V : Fin k → ℂ := fun i => u i.val
  refine ⟨X, V, ?_, ?_⟩
  · rw [readAt_before _ 1 k V 0 (by decide)]
    exact congrArg Complex.re (congrFun (readV_setV e 0 1 X) 0)
  · intro n hn
    exact congrFun (readV_setV _ 1 k V) ⟨n, hn⟩

theorem sat_hasC (e : Env) (mode M : ℕ) (x : Input) :
    Sat e (hasC mode (x,M)) ↔ Has mode M x := by
  rcases x with ⟨P,l,r,d,c,v⟩
  simp only [hasC, Has, sat_someV, sat_andC, sat_preC, sat_matchC]
  constructor
  · rintro ⟨X,V,hpre,hmat⟩
    exact ⟨_, _, hpre, hmat⟩
  · rintro ⟨α,u,hpre,hmat⟩
    obtain ⟨X,V,hα,hu⟩ := realize e (cap (width P c)) α u
    refine ⟨X, V, ?_, (match_congr hu).mpr hmat⟩
    rw [hα]
    exact (pre_congr hu).mpr hpre

end OG.Q

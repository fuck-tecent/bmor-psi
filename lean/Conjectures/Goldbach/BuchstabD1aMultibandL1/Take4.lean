import Conjectures.Goldbach.BuchstabD1aMultibandL1.Connect4
namespace ChenMass.Pack.Hybrid
open WangS1.Split
set_option maxHeartbeats 3000000 in
theorem take4 {α : Type*} {v : α → ℝ} {xs : List α} {m H ν z δ : ℝ}
    (hz : Zone m H) (hm : m ≤ 0.3328) (hl : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hc : z ≤ 9/100) (hd : m+δ+1/100000 ≤ H)
    (p : Profile z δ v xs) (hi : 3 < xs.length)
    (hy : 0.499835+(1.248617-2*H) < m + acc v xs 3 + 5/2*term v xs 3) :
    Good v (xs.take 4) m H ν := by
  let f (k : ℕ) := if h : k < xs.length then xs[k] else xs[3]
  have he (k : ℕ) (hk : k < xs.length) : v (f k) = term v xs k := by
    simp [f,hk,term]
  have ht : xs.take 4 = [0,1,2,3].map f := by
    rw [List.take_succ_eq_append_getElem (by omega : 3 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 2 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 1 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 0 < xs.length)]
    simp [f,show 0 < xs.length by omega,show 1 < xs.length by omega,show 2 < xs.length by omega,show 3 < xs.length by omega]
  rw [ht]
  apply connect4 v f m H ν (scaled hz) (by linarith only [hm]) (by linarith only [hl]) (by linarith only [hu])
  all_goals simp only [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega)]
  · linarith only [p.cap 0,hc]
  · exact p.mono (by decide : 0 ≤ 1)
  · exact p.mono (by decide : 1 ≤ 2)
  · exact p.mono (by decide : 2 ≤ 3)
  · exact p.pos 3
  · have hs := p.square 3
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]
  · simp only [acc_succ,acc_zero] at hy
    linarith only [hy]
  · have hs := p.cube 0 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]
  · have hs := p.cube 2 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]

end ChenMass.Pack.Hybrid

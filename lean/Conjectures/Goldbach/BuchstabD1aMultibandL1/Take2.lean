import Conjectures.Goldbach.BuchstabD1aMultibandL1.Connect2
namespace ChenMass.Pack.Hybrid
open WangS1.Split
set_option maxHeartbeats 3000000 in
theorem take2 {α : Type*} {v : α → ℝ} {xs : List α} {m H ν z δ : ℝ}
    (hz : Zone m H) (hm : m ≤ 0.3328) (hl : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hc : z ≤ 9/100) (hd : m+δ+1/100000 ≤ H)
    (p : Profile z δ v xs) (hi : 1 < xs.length)
    (hy : 0.499835+(1.248617-2*H) < m + acc v xs 1 + 5/2*term v xs 1) :
    Good v (xs.take 2) m H ν := by
  let f (k : ℕ) := if h : k < xs.length then xs[k] else xs[1]
  have he (k : ℕ) (hk : k < xs.length) : v (f k) = term v xs k := by
    simp [f,hk,term]
  have ht : xs.take 2 = [0,1].map f := by
    rw [List.take_succ_eq_append_getElem (by omega : 1 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 0 < xs.length)]
    simp [f,show 0 < xs.length by omega,show 1 < xs.length by omega]
  rw [ht]
  apply connect2 v f m H ν (scaled hz) (by linarith only [hm]) (by linarith only [hl]) (by linarith only [hu])
  all_goals simp only [he 0 (by omega),he 1 (by omega)]
  · linarith only [p.cap 0,hc]
  · exact p.mono (by decide : 0 ≤ 1)
  · exact p.pos 1
  · have hs := p.square 1
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]
  · simp only [acc_succ,acc_zero] at hy
    linarith only [hy]
  · have hs := p.cube 0 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]

end ChenMass.Pack.Hybrid

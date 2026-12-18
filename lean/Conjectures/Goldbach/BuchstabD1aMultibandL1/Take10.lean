import Conjectures.Goldbach.BuchstabD1aMultibandL1.Connect10
namespace ChenMass.Pack.Hybrid
open WangS1.Split
set_option maxHeartbeats 3000000 in
theorem take10 {α : Type*} {v : α → ℝ} {xs : List α} {m H ν z δ : ℝ}
    (hz : Zone m H) (hm : m ≤ 0.3328) (hl : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hc : z ≤ 9/100) (hd : m+δ+1/100000 ≤ H)
    (p : Profile z δ v xs) (hi : 9 < xs.length)
    (hy : 0.499835+(1.248617-2*H) < m + acc v xs 9 + 5/2*term v xs 9) :
    Good v (xs.take 10) m H ν := by
  let f (k : ℕ) := if h : k < xs.length then xs[k] else xs[9]
  have he (k : ℕ) (hk : k < xs.length) : v (f k) = term v xs k := by
    simp [f,hk,term]
  have ht : xs.take 10 = [0,1,2,3,4,5,6,7,8,9].map f := by
    rw [List.take_succ_eq_append_getElem (by omega : 9 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 8 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 7 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 6 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 5 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 4 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 3 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 2 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 1 < xs.length),
      List.take_succ_eq_append_getElem (by omega : 0 < xs.length)]
    simp [f,show 0 < xs.length by omega,show 1 < xs.length by omega,show 2 < xs.length by omega,show 3 < xs.length by omega,show 4 < xs.length by omega,show 5 < xs.length by omega,show 6 < xs.length by omega,show 7 < xs.length by omega,show 8 < xs.length by omega,show 9 < xs.length by omega]
  rw [ht]
  apply connect10 v f m H ν (scaled hz) (by linarith only [hm]) (by linarith only [hl]) (by linarith only [hu])
  all_goals simp only [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega),he 5 (by omega),he 6 (by omega),he 7 (by omega),he 8 (by omega),he 9 (by omega)]
  · linarith only [p.cap 0,hc]
  · exact p.mono (by decide : 0 ≤ 1)
  · exact p.mono (by decide : 1 ≤ 2)
  · exact p.mono (by decide : 2 ≤ 3)
  · exact p.mono (by decide : 3 ≤ 4)
  · exact p.mono (by decide : 4 ≤ 5)
  · exact p.mono (by decide : 5 ≤ 6)
  · exact p.mono (by decide : 6 ≤ 7)
  · exact p.mono (by decide : 7 ≤ 8)
  · exact p.mono (by decide : 8 ≤ 9)
  · exact p.pos 9
  · have hs := p.square 9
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
  · have hs := p.cube 4 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]
  · have hs := p.cube 6 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]
  · have hs := p.cube 8 (by decide)
    simp only [acc_succ,acc_zero] at hs
    linarith only [hs,hd]

end ChenMass.Pack.Hybrid

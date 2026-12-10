import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGenuineGram

namespace LiouvilleUnconditional

theorem all_gram (K : Type) [Field K] [Fintype K] [CharP K 2]
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → Polynomial K) (hi : Function.Injective h) :
    LiouvilleFinalInputs.GramBounds h hL :=
  LiouvilleGenuineGram.gram_bounds h hi hL

end LiouvilleUnconditional

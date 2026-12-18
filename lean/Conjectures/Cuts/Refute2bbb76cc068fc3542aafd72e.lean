import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.Bridge
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.RankTwo

theorem Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e : ¬ (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K],
    let I := Fin 2
    let F := FreeAlgebra K (I ⊕ I)
    let X := fun i : I => (FreeAlgebra.ι K (Sum.inl i) : F)
    let Y := fun i : I => (FreeAlgebra.ι K (Sum.inr i) : F)
    let W := RingQuot (fun u v : F => ∃ i j : I, (u = X i * X j ∧ v = X j * X i) ∨ (u = Y i * Y j ∧ v = Y j * Y i) ∨ (u = X i * Y j ∧ v = if i = j then Y j * X i + 1 else Y j * X i))
    ∀ f : W →ₐ[K] W, Function.Bijective f) :=
  DixmierTaskBridge.contradict_board RankTwo.rankTwoCounterexample

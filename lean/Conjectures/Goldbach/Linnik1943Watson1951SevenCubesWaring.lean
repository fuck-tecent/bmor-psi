import Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring.CubeIdentity
import Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring.Parameters

theorem Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring : (letI := Classical.propDecidable;
    ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N →
        ∃ x : Fin 7 → ℕ, Finset.sum Finset.univ (fun i : Fin 7 => (x i) ^ 3) = N) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp SevenCubesWaring.eventually_parameters
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨p, u, v, w, t, hp, hu, hv, hw, ht, hodd, hlower, hdvd, hupper1, hupper2, hupper3⟩ :=
    hN0 N hN
  exact SevenCubesWaring.seven_cubes_of_parameters hp hu hv hw ht hodd hlower hdvd
    hupper1 hupper2 hupper3

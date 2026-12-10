import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
open Finset ArithmeticFunction DeletedPrimeProjection
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveParityMoebiusProjector : (by
  classical
  exact
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let parityKernel := fun (q : ℕ) [NeZero q] (n m : ℕ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q)*χ (n : ZMod q)*star (χ (m : ZMod q))
    let divisorTerm := fun (d s : ℕ) =>
      if d ∣ s then (d.totient : ℂ) else 0
    ∀ (q : ℕ) [NeZero q], ∀ n m : ℕ,
      parityKernel q n m =
        if q.Coprime (n*m) then
          ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q/d) : ℂ)*divisorTerm d (n+m)
        else 0) := by
  classical
  intro prim kernel term q _ n m
  have hk : kernel q n m = K q n m := by
    simp only [kernel,prim,K,dite_eq_right (NeZero.ne q),MulChar.star_apply]
  rw [hk]
  by_cases hc : q.Coprime (n*m)
  · rw [if_pos hc]
    let s : Set ℕ := {d | d ∣ q}
    let g := fun d => term d (n+m)
    have hm := (sum_eq_iff_sum_mul_moebius_eq_on (f:=fun d => K d n m) (g:=g) s
      (fun _ _ h hd => h.trans hd)).mp
    have hh : ∀ d > 0, d∈s → (∑ e ∈ d.divisors, K e n m)=g d := by
      intro d hd hq
      letI : NeZero d := ⟨hd.ne'⟩
      exact clean n m (hc.symm.coprime_dvd_right hq)
    have eqn := hm hh q (NeZero.pos q) (dvd_refl q)
    rw [←eqn,Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a:ℂ)*g b)]
  · rw [if_neg hc]
    simp only [K,dite_eq_right (NeZero.ne q)]
    apply sum_eq_zero
    intro χ _
    have h : ¬(n*m).Coprime q := fun hh => hc hh.symm
    rw [Nat.coprime_mul_iff_left,not_and_or] at h
    rcases h with hn|hm
    · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (n : ZMod q)),mul_zero,zero_mul]
    · rw [MulChar.map_nonunit (star χ) (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (m : ZMod q)),mul_zero]

import Mathlib

private theorem betweenSquares {a k : ℕ} (h₁ : a^2 < k) (h₂ : k < (a+1)^2) :
    ¬ IsSquare k := by
  rintro ⟨s, rfl⟩
  by_cases hs : s ≤ a
  · nlinarith [Nat.mul_self_le_mul_self hs]
  · have h := Nat.mul_self_le_mul_self (show a+1 ≤ s by omega)
    nlinarith

private theorem oneNonsquare (n : ℕ) (hn : 0 < n) : ¬ IsSquare (n^2+1) := by
  apply betweenSquares (a := n) <;> nlinarith

-- In a dyadic window the product lies strictly between consecutive squares.
private theorem pairOrdered (a b : ℕ) (h : a < b) (h' : b ≤ 2*a) :
    ¬ IsSquare ((a^2+1)*(b^2+1)) := by
  apply betweenSquares (a := a*b+1)
  · nlinarith [Nat.mul_self_le_mul_self (show a+1 ≤ b by omega),
      Nat.mul_le_mul_left (b-a) (show 1 ≤ b-a by omega),
      Nat.sub_add_cancel (show a ≤ b by omega)]
  · nlinarith [Nat.mul_le_mul_left b h', Nat.mul_le_mul_left a (show a ≤ b by omega)]

private theorem pairNonsquare {X a b : ℕ} (ha : a ∈ Finset.Ioc X (2*X))
    (hb : b ∈ Finset.Ioc X (2*X)) (hne : a ≠ b) :
    ¬ IsSquare ((a^2+1)*(b^2+1)) := by
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Ioc.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_Ioc.mp hb
  rcases lt_or_gt_of_ne hne with h|h
  · exact pairOrdered a b h (by omega)
  · rw [mul_comm]
    exact pairOrdered b a h (by omega)

private theorem noIso {n m d e u v : ℕ} (hn : 0 < n) (hu : n^2+1=d*u^2)
    (hv : m^2+1=e*v^2) (hpair : ¬ IsSquare ((n^2+1)*(m^2+1))) :
    ¬ Nonempty (QuadraticAlgebra ℚ (d:ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (e:ℚ) 0) := by
  rintro ⟨f⟩
  let w : QuadraticAlgebra ℚ (d:ℚ) 0 := QuadraticAlgebra.omega
  let z := f w
  have hw : w*w = algebraMap ℚ _ (d:ℚ) := by
    simp [w, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hz : z*z = algebraMap ℚ _ (d:ℚ) := by
    change f w * f w = _
    rw [← map_mul, hw, f.commutes]
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re] at hr
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im, zero_mul, add_zero] at hi
  have h0 : z.re * z.im = 0 := by linarith [mul_comm z.im z.re]
  have hu' : (n:ℚ)^2+1=(d:ℚ)*(u:ℚ)^2 := by exact_mod_cast hu
  have hv' : (m:ℚ)^2+1=(e:ℚ)*(v:ℚ)^2 := by exact_mod_cast hv
  rcases mul_eq_zero.mp h0 with h|h
  · rw [h] at hr
    have hh : IsSquare (((n^2+1)*(m^2+1):ℕ):ℚ) := by
      refine ⟨(e:ℚ)*z.im*u*v, ?_⟩
      push_cast
      rw [hu', hv', ← hr]
      ring
    exact hpair (Rat.isSquare_natCast_iff.mp hh)
  · rw [h] at hr
    have hh : IsSquare ((n^2+1:ℕ):ℚ) := by
      refine ⟨z.re*u, ?_⟩
      push_cast
      rw [hu', ← hr]
      ring
    exact oneNonsquare n hn (Rat.isSquare_natCast_iff.mp hh)

theorem Conjectures.QuadraticPrimes.PellFieldsDistinctInEachBlock : (by
  classical
  exact
    ∀ X : ℕ, 0 < X →
      let I := Finset.Ioc X (2*X)
      ∃ d : ℕ → ℕ,
        (∀ n ∈ I, 1 < d n ∧ Squarefree (d n) ∧ ∃ u : ℕ, n^2+1 = d n*u^2) ∧
        (∀ n ∈ I, ∀ m ∈ I, n ≠ m →
          ¬ Nonempty (QuadraticAlgebra ℚ (d n : ℚ) 0 ≃ₐ[ℚ]
                      QuadraticAlgebra ℚ (d m : ℚ) 0)) ∧
        (∀ M : ℕ, 0 < M →
          (∀ n ∈ I, ∀ p ∈ (d n).primeFactors, p ∣ M) →
          X ≤ 2 ^ M.primeFactors.card - 1)) := by
  classical
  intro X hX
  dsimp only
  choose u d hud hd using fun n : ℕ => exists_sq_mul_squarefree (n^2+1)
  have eqn (n : ℕ) : n^2+1 = d n * (u n)^2 := by rw [mul_comm, hud]
  have big {n : ℕ} (hn : n ∈ Finset.Ioc X (2*X)) : 1 < d n := by
    have pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    by_contra! h
    interval_cases h' : d n
    · have := eqn n
      rw [h', zero_mul] at this
      omega
    · apply oneNonsquare n pos
      refine ⟨u n, ?_⟩
      simpa [h', sq] using eqn n
  refine ⟨d, fun n hn => ⟨big hn, hd n, u n, eqn n⟩, ?_, ?_⟩
  · intro n hn m hm hne
    exact noIso (by have := (Finset.mem_Ioc.mp hn).1; omega) (eqn n) (eqn m)
      (pairNonsquare hn hm hne)
  · intro M hM cover
    have bound := Finset.card_le_card_of_injOn (s := Finset.Ioc X (2*X))
        (t := M.primeFactors.powerset.erase ∅) (fun n => (d n).primeFactors) (by
          intro n hn
          apply Finset.mem_erase.mpr
          refine ⟨fun he => ?_, Finset.mem_powerset.mpr (fun p hp =>
            Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, cover n hn p hp, by omega⟩)⟩
          have := Nat.primeFactors_eq_empty.mp he
          have := big hn
          omega) (by
          intro n hn m hm he
          by_contra ne
          have deq : d n = d m := by
            rw [← Nat.prod_primeFactors_of_squarefree (hd n),
                ← Nat.prod_primeFactors_of_squarefree (hd m)]
            exact congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he
          apply pairNonsquare hn hm ne
          refine ⟨d m * u n * u m, ?_⟩
          rw [eqn n, eqn m, deq]
          ring)
    rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset, Nat.card_Ioc] at bound
    omega



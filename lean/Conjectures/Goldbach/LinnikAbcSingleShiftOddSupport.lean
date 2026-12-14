import Mathlib

open Filter UniqueFactorizationMonoid

private theorem radical_mul_le (a b : ℕ) :
    radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos a) (Nat.radical_pos b)) radical_mul_dvd

theorem Conjectures.Goldbach.LinnikAbcSingleShiftOddSupport : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ K * (rad (x*y*(x+y)) : ℝ) ^ (1+ε)) →
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N % 4 = 2 →
      4 * (rad N : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) →
      ∀ k : ℕ, 1 ≤ k → 2^(k+2) ≤ N →
        (N : ℝ) ^ ((3/4 : ℝ)-δ) ≤ (rad (N/2 - 2^k) : ℝ)) := by
  classical
  intro rad abc δ hδ
  have he : 0 < δ/2 := by linarith
  obtain ⟨K,hK,habc⟩ := abc (δ/2) he
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,h₀⟩ := tendsto_atTop_atTop.mp lim (2*K+1)
  refine ⟨max 2 N₀,?_⟩
  intro N hN mod4 sparse k hk shift
  have N2 : 2 ≤ N := (le_max_left _ _).trans hN
  have Np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have N1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have even : 2*(N/2) = N := by omega
  have odd : ¬2 ∣ N/2 := by omega
  have two : 2^(k+2)=4*(2:ℕ)^k := by rw [pow_add]; ring
  rw [two] at shift
  let m := N/2 - 2^k
  have kp : 0<(2:ℕ)^k := by positivity
  have mpos : 0 < m := by dsimp [m]; omega
  have sum : 2^k+m=N/2 := by dsimp [m]; omega
  have cop : (2^k).Coprime m := (Nat.coprime_sub_self_right (by omega : 2^k≤N/2)).mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left k)
  have fromABC := habc (2^k) m kp mpos cop
  rw [sum] at fromABC
  have eqr (n : ℕ) : rad n = radical n := (Nat.radical_eq_prod_primeFactors).symm
  simp only [eqr] at fromABC sparse ⊢
  have rk : radical ((2:ℕ)^k)=2 := by
    simpa using radical_pow_of_prime (Nat.prime_two.prime) (show k ≠ 0 by omega)
  have halves : N/2 ∣ N := ⟨2,by omega⟩
  have rh : radical (N/2) ≤ radical N := Nat.le_of_dvd (Nat.radical_pos N)
    (radical_dvd_radical halves (by omega))
  have prod : radical (2^k*m*(N/2)) ≤ 2*radical N*radical m := calc
    _ ≤ radical (2^k*m)*radical (N/2) := radical_mul_le _ _
    _ ≤ (radical (2^k)*radical m)*radical N := Nat.mul_le_mul (radical_mul_le _ _) rh
    _ = _ := by rw [rk]; ring
  by_contra! bad
  have posR : (0:ℝ)≤radical m := Nat.cast_nonneg _
  have rr : ((radical (2^k*m*(N/2)):ℕ):ℝ) ≤ (N:ℝ)^(1-δ) := calc
    _ ≤ 2*((radical N:ℕ):ℝ)*((radical m:ℕ):ℝ) := by exact_mod_cast prod
    _ ≤ (N:ℝ)^(1/4:ℝ)*((radical m:ℕ):ℝ) := by
      apply mul_le_mul_of_nonneg_right _ posR
      linarith [Nat.cast_nonneg (α:=ℝ) (radical N)]
    _ ≤ (N:ℝ)^(1/4:ℝ)*(N:ℝ)^((3/4:ℝ)-δ) :=
      mul_le_mul_of_nonneg_left bad.le (by positivity)
    _ = _ := by rw [←Real.rpow_add Np]; congr 1; ring
  have main : ((N/2:ℕ):ℝ) ≤ K*(N:ℝ)^(1-δ/2) := calc
    _ ≤ _ := fromABC
    _ ≤ K*((N:ℝ)^(1-δ))^(1+δ/2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) rr (by linarith)) hK.le
    _ ≤ _ := by
      rw [←Real.rpow_mul Np.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le N1
        (by nlinarith [sq_nonneg δ])) hK.le
  have hn := h₀ N ((le_max_right _ _).trans hN)
  have hn' : (N:ℝ)^(δ/2) > 2*K := by linarith
  have mul : (N:ℝ)^(δ/2)*(N:ℝ)^(1-δ/2) = N := by
    rw [←Real.rpow_add Np,show δ/2+(1-δ/2)=1 by ring,Real.rpow_one]
  have gp := mul_lt_mul_of_pos_right hn' (Real.rpow_pos_of_pos Np (1-δ/2))
  rw [mul] at gp
  have hn2 : 2*((N/2:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast even
  linarith

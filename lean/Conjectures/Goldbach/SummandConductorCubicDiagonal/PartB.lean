import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartA

section BundleSourcePeriodicGram
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

private theorem finEquiv_val {q : ℕ} [NeZero q] (i : Fin q) :
    (ZMod.finEquiv q i).val = i.val := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q => rfl

/-- A complete translated period of two characters of coprime levels vanishes
as soon as the first character is nonprincipal. This includes distinct prime levels. -/
theorem complete_prime_correlation {p r : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hpr : p.Coprime r)
    (χ : DirichletCharacter ℂ p) (ψ : DirichletCharacter ℂ r) (hχ : χ ≠ 1)
    (a : ℕ) :
    (∑ i ∈ Finset.range (p*r),
      χ ((a+i : ℕ) : ZMod p) * conj (ψ ((a+i : ℕ) : ZMod r))) = 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero (p*r) := ⟨Nat.mul_ne_zero hp.ne' hr.ne'⟩
  let e := ZMod.chineseRemainder hpr
  let f : ZMod p × ZMod r → ℂ := fun z => χ z.1 * conj (ψ z.2)
  let E : Fin (p*r) ≃ ZMod p × ZMod r :=
    ((ZMod.finEquiv (p*r)).toEquiv.trans (Equiv.addLeft (a : ZMod (p*r)))).trans e.toEquiv
  have hE (i : Fin (p*r)) :
      E i = (((a+i.val : ℕ) : ZMod p), ((a+i.val : ℕ) : ZMod r)) := by
    have hi : ZMod.finEquiv (p*r) i = (i.val : ZMod (p*r)) := by
      rw [← finEquiv_val i, ZMod.natCast_zmod_val]
    change e ((a : ZMod (p*r)) + ZMod.finEquiv (p*r) i) = _
    rw [hi, ← Nat.cast_add, map_natCast]
    rfl
  calc
    _ = ∑ i : Fin (p*r), f (E i) := by
      simp_rw [hE, f]
      exact (Fin.sum_univ_eq_sum_range (n := p*r)
        (fun i : ℕ => χ ((a+i:ℕ):ZMod p) * conj (ψ ((a+i:ℕ):ZMod r)))).symm
    _ = ∑ z : ZMod p × ZMod r, f z := E.sum_comp f
    _ = (∑ z : ZMod p, χ z) * ∑ z : ZMod r, conj (ψ z) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp [f, Finset.mul_sum]
    _ = 0 := by rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]

/-- Translated ranges of bounded terms are controlled just by the remainder
after division by the length of a vanishing period. -/
theorem remainder_norm_le (f : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hzero : ∀ a : ℕ, ∑ i ∈ Finset.range q, f (a+i) = 0)
    (hb : ∀ a : ℕ, ‖f a‖ ≤ 1) (a L : ℕ) :
    ‖∑ i ∈ Finset.range L, f (a+i)‖ ≤ (q : ℝ) := by
  have hblocks : ∀ k : ℕ, ∑ i ∈ Finset.range (k*q), f (a+i) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simpa only [Nat.add_assoc] using hzero (a+k*q)
  rw [← Nat.div_add_mod' L q, Finset.sum_range_add, hblocks, zero_add]
  calc
    _ ≤ ∑ i ∈ Finset.range (L % q), ‖f (a+(L/q*q+i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (L % q), (1:ℝ) := Finset.sum_le_sum fun i _ => hb _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (Nat.mod_lt L hq).le

theorem incomplete_prime_correlation {p r : ℕ}
    (hp : Nat.Prime p) (hr : Nat.Prime r) (hpr : p ≠ r)
    (χ : DirichletCharacter ℂ p) (ψ : DirichletCharacter ℂ r) (hχ : χ ≠ 1)
    (a L : ℕ) :
    ‖∑ i ∈ Finset.range L,
      χ ((a+i : ℕ) : ZMod p) * conj (ψ ((a+i : ℕ) : ZMod r))‖ ≤ (p*r : ℕ) := by
  refine remainder_norm_le (fun n => χ (n : ZMod p) * conj (ψ (n : ZMod r)))
    (p*r) (Nat.mul_pos hp.pos hr.pos) ?_ ?_ a L
  · intro b
    exact complete_prime_correlation hp.pos hr.pos ((Nat.coprime_primes hp hr).mpr hpr) χ ψ hχ b
  · intro n
    rw [Complex.norm_mul, Complex.norm_conj]
    have hχ' : ‖χ (n : ZMod p)‖ ≤ (1:ℝ) := DirichletCharacter.norm_le_one (F:=ℂ) (n:=p) χ (n : ZMod p)
    have hψ' : ‖ψ (n : ZMod r)‖ ≤ (1:ℝ) := DirichletCharacter.norm_le_one (F:=ℂ) (n:=r) ψ (n : ZMod r)
    simpa only [one_mul] using mul_le_mul hχ' hψ' (norm_nonneg (ψ (n:ZMod r))) zero_le_one

lemma diagonal_correlation_le (f : ℕ → ℂ) (L : ℕ) (hb : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ Finset.range L, f i * conj (f i)‖ ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.range L, ‖f i * conj (f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range L, (1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (f i), hb i]
    _ = _ := by simp

end
end CubicDiagonalReduction


end BundleSourcePeriodicGram

section BundleSourceGramOperator
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

private theorem real_sum_abs {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) : ‖((∑ i ∈ S, f i : ℝ) : ℂ)‖ = ∑ i ∈ S, f i := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hf)]

/-- A finite row family having diagonal Gram bound D and off-diagonal Gram
bound B obeys a dual L² inequality with constant D + B * row-count. -/
theorem gram_dual_bound {ι κ : Type*} (S : Finset ι) (I : Finset κ)
    (f : ι → κ → ℂ) (z : ι → ℂ) (D B : ℝ) (_hD : 0 ≤ D) (hB : 0 ≤ B)
    (hd : ∀ i ∈ S, ‖∑ n ∈ I, f i n * conj (f i n)‖ ≤ D)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ I, f i n * conj (f j n)‖ ≤ B) :
    (∑ n ∈ I, ‖∑ i ∈ S, z i * f i n‖^2) ≤ (D+B*(S.card:ℝ))*∑ i ∈ S, ‖z i‖^2 := by
  classical
  let u (n : κ) := ∑ i ∈ S, z i * f i n
  let G (i j : ι) := ∑ n ∈ I, f i n * conj (f j n)
  let a (i : ι) := ‖z i‖
  have he : ((∑ n ∈ I, ‖u n‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (z i * conj (z j)) * G i j := by
    simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, u, map_sum]
    calc
      _ = ∑ n ∈ I, ∑ i ∈ S, ∑ j ∈ S,
          (z i * conj (z j)) * (f i n * conj (f j n)) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, map_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp [G, Finset.mul_sum]
  have hk (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      ‖G i j‖ ≤ B+(if i=j then D else 0) := by
    by_cases h : i=j
    · subst j
      simpa only [ite_true] using (hd i hi).trans (le_add_of_nonneg_left hB)
    · simpa only [ite_eq_right h, add_zero] using hb i hi j hj h
  have hrow (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, (a i*a j)*(B+(if i=j then D else 0))) =
      B*a i*(∑ j ∈ S, a j) + D*(a i)^2 := by
    calc
      _ = ∑ j ∈ S, (B*a i*a j + if i=j then D*(a i)^2 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i=j
        · subst j
          simp only [ite_true]
          ring
        · simp only [ite_eq_right h, add_zero]
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hi]
  have hsc : (∑ i ∈ S, a i)^2 ≤ (S.card:ℝ) * (Finset.sum S (fun i => (a i)^2)) :=
    sq_sum_le_card_mul_sum_sq
  change (∑ n ∈ I, ‖u n‖^2) ≤ _
  calc
    _ = ‖((∑ n ∈ I, ‖u n‖^2 : ℝ) : ℂ)‖ :=
      (real_sum_abs I _ (fun _ _ => sq_nonneg _)).symm
    _ = _ := congrArg norm he
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖(z i * conj (z j)) * G i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (a i*a j)*(B+(if i=j then D else 0)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      simp only [Complex.norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hk i j hi hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = B*(∑ i ∈ S, a i)^2 + D*(∑ i ∈ S, (a i)^2) := by
      calc
        _ = ∑ i ∈ S, (B*a i*(∑ j ∈ S, a j) + D*(a i)^2) :=
          Finset.sum_congr rfl hrow
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pow_two]
          ring
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hsc hB)
        (le_rfl : D*(∑ i ∈ S, (a i)^2) ≤ D*(∑ i ∈ S, (a i)^2))
      calc
        _ ≤ B*((S.card:ℝ)*(∑ i ∈ S, (a i)^2)) + D*(∑ i ∈ S, (a i)^2) := h
        _ = _ := by change _ = (D+B*(S.card:ℝ))*∑ i ∈ S, (a i)^2; ring

/-- The corresponding primal inequality, by a finite duality argument with no
assumption that the rows are distinct beyond the stated Gram bounds. -/
theorem gram_primal_bound {ι κ : Type*} (S : Finset ι) (I : Finset κ)
    (f : ι → κ → ℂ) (c : κ → ℂ) (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hd : ∀ i ∈ S, ‖∑ n ∈ I, f i n * conj (f i n)‖ ≤ D)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ I, f i n * conj (f j n)‖ ≤ B) :
    (∑ i ∈ S, ‖∑ n ∈ I, c n * f i n‖^2) ≤ (D+B*(S.card:ℝ))*∑ n ∈ I, ‖c n‖^2 := by
  let y (i : ι) := ∑ n ∈ I, c n * f i n
  let z (i : ι) := conj (y i)
  let u (n : κ) := ∑ i ∈ S, z i * f i n
  let T := ∑ i ∈ S, ‖y i‖^2
  let U := ∑ n ∈ I, ‖u n‖^2
  let V := ∑ n ∈ I, ‖c n‖^2
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (T : ℂ) = ∑ n ∈ I, c n * u n := by
    simp_rw [T, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
    calc
      _ = ∑ i ∈ S, ∑ n ∈ I, c n * (z i * f i n) := by
        apply Finset.sum_congr rfl
        intro i _
        change (∑ n ∈ I, c n * f i n) * conj (y i) = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        unfold z
        ring
      _ = _ := by rw [Finset.sum_comm]; simp [u, Finset.mul_sum]
  have ht : T ≤ ∑ n ∈ I, ‖c n‖*‖u n‖ := by
    calc
      _ = ‖(T:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
      _ ≤ _ := by rw [he]; simpa only [Complex.norm_mul] using norm_sum_le I (fun n => c n*u n)
  have ht2 : T^2 ≤ V*U := by
    calc
      _ ≤ (∑ n ∈ I, ‖c n‖*‖u n‖)^2 := pow_le_pow_left₀ hT ht _
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖c n‖) (fun n => ‖u n‖)
  have hu : U ≤ (D+B*(S.card:ℝ))*T := by
    simpa only [U,T,u,z,Complex.norm_conj] using gram_dual_bound S I f z D B hD hB hd hb
  change T ≤ (D+B*(S.card:ℝ))*V
  by_cases hz : T=0
  · rw [hz]
    positivity
  · have htpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hz)
    apply le_of_mul_le_mul_right ?_ htpos
    simpa only [pow_two, mul_left_comm V, mul_assoc] using
      ht2.trans (mul_le_mul_of_nonneg_left hu hV)

end
end CubicDiagonalReduction


end BundleSourceGramOperator

section BundleSourcePrimeFamilySieve
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

/-- Elementary one-character-per-prime sieve. The period argument gives Q²
off the diagonal, so the price is Q² times the number of available primes.
No Burgess or usual character-sieve theorem is used. -/
theorem prime_family_sieve (P : Finset ℕ) (Q a L : ℕ)
    (χ : (p : ℕ) → DirichletCharacter ℂ p) (c : ℕ → ℂ)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ P, p ≤ Q) (hn : ∀ p ∈ P, χ p ≠ 1) :
    (∑ p ∈ P, ‖∑ i ∈ Finset.range L, c i * χ p ((a+i:ℕ):ZMod p)‖^2) ≤
      ((L:ℝ)+(Q:ℝ)^2*(P.card:ℝ)) * ∑ i ∈ Finset.range L, ‖c i‖^2 := by
  refine gram_primal_bound P (Finset.range L)
    (fun p i => χ p ((a+i:ℕ):ZMod p)) c L ((Q:ℝ)^2) (by positivity) (sq_nonneg _) ?_ ?_
  · intro p _
    exact diagonal_correlation_le _ _ (fun _ => (χ p).norm_le_one _)
  · intro p hp' r hr' hpr
    apply (incomplete_prime_correlation (hp p hp') (hp r hr') hpr
      (χ p) (χ r) (hn p hp') a L).trans
    have hQ : p*r ≤ Q^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hq p hp') (hq r hr')
    exact_mod_cast hQ

/-- Direct specialization to the contest's conductor window (X,2X]. -/
theorem dyadic_prime_family_sieve (P : Finset ℕ) (X a L : ℕ)
    (χ : (p : ℕ) → DirichletCharacter ℂ p) (c : ℕ → ℂ)
    (hP : P ⊆ Finset.Ioc X (2*X)) (hp : ∀ p ∈ P, p.Prime) (hn : ∀ p ∈ P, χ p ≠ 1) :
    (∑ p ∈ P, ‖∑ i ∈ Finset.range L, c i * χ p ((a+i:ℕ):ZMod p)‖^2) ≤
      ((L:ℝ)+4*(X:ℝ)^3) * ∑ i ∈ Finset.range L, ‖c i‖^2 := by
  have hQ (p : ℕ) (hp' : p ∈ P) : p ≤ 2*X := (Finset.mem_Ioc.mp (hP hp')).2
  refine (prime_family_sieve P (2*X) a L χ c hp hQ hn).trans ?_
  have hcard : P.card ≤ X := by
    have h := Finset.card_le_card hP
    rw [Nat.card_Ioc] at h
    omega
  have hcardR : (P.card:ℝ) ≤ (X:ℝ) := by exact_mod_cast hcard
  have hl : ((L:ℝ)+((2*X:ℕ):ℝ)^2*(P.card:ℝ)) ≤ (L:ℝ)+4*(X:ℝ)^3 := by
    calc
      _ ≤ (L:ℝ)+((2*X:ℕ):ℝ)^2*(X:ℝ) := by gcongr
      _ = _ := by push_cast; ring
  exact mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Finite high-moment lift. Once the power is collected into the genuine
Dirichlet-convolution coefficients d, the L² sieve applies to d unchanged. -/
theorem power_lift_of_coefficients (P : Finset ℕ) (X a L k : ℕ)
    (χ : (p : ℕ) → DirichletCharacter ℂ p) (d : ℕ → ℂ) (F : ℕ → ℂ)
    (hP : P ⊆ Finset.Ioc X (2*X)) (hp : ∀ p ∈ P, p.Prime) (hn : ∀ p ∈ P, χ p ≠ 1)
    (hconvol : ∀ p ∈ P, F p ^ k = ∑ i ∈ Finset.range L, d i * χ p ((a+i:ℕ):ZMod p)) :
    (∑ p ∈ P, ‖F p‖^(2*k)) ≤ ((L:ℝ)+4*(X:ℝ)^3) * ∑ i ∈ Finset.range L, ‖d i‖^2 := by
  refine le_of_eq_of_le ?_ (dyadic_prime_family_sieve P X a L χ d hP hp hn)
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [← hconvol p hp', norm_pow, ← pow_mul, Nat.mul_comm]

end
end CubicDiagonalReduction


end BundleSourcePrimeFamilySieve

section BundleSourceCubicPrimeMoment
open Finset
namespace CubicPrimeMoment

noncomputable section

def natCharacter {p : ℕ} (χ : DirichletCharacter ℂ p) : ℕ →* ℂ :=
  χ.toMonoidHom.comp (Nat.castRingHom (ZMod p)).toMonoidHom

/-- Unconditional uniform power moment for arbitrary sparse support in [1,L].
All analytic factors are explicit except the standard divisor-bound constant. -/
theorem sparse_moment (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (P I : Finset ℕ) (X L k : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
      (w : ℕ → ℂ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    I ⊆ Icc 1 L →
    ∑ p ∈ P, ‖∑ n ∈ I, w n * χ p (n : ZMod p)‖^(2*k) ≤
      ((↑(L^k+1 : ℕ) : ℝ)+4*(X:ℝ)^3) *
      ((K * ((L^k : ℕ) : ℝ)^e)^k * (∑ n ∈ I, ‖w n‖^2)^k) := by
  classical
  obtain ⟨K,hK,hdiv⟩ := CubicDivisorSmall.divisor_count_le_rpow he
  refine ⟨K,hK,?_⟩
  intro P I X L k χ w hP hp hn hI
  let M := range (L^k+1)
  let C : ℝ := ((L^k+1 : ℕ) : ℝ)+4*(X:ℝ)^3
  let D : ℝ := (K * ((L^k : ℕ) : ℝ)^e)^k
  let T := Fintype.piFinset (fun _ : Fin k => I)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM (t : Fin k → ℕ) (ht : t ∈ T) : (∏ j, t j) ∈ M := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∏ _ : Fin k, L := prod_le_prod fun j _ => (mem_Icc.mp (hI (Fintype.mem_piFinset.mp ht j))).2
      _ = _ := by simp
  have hD (m : ℕ) (hm : m ∈ M) :
      (((T.filter (fun t => (∏ j, t j) = m)).card : ℕ) : ℝ) ≤ D := by
    by_cases hm0 : m = 0
    · subst m
      have hem : T.filter (fun t => (∏ j, t j) = 0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro t ht hzero
        have : 0 < ∏ j, t j := prod_pos fun j _ => (mem_Icc.mp (hI (Fintype.mem_piFinset.mp ht j))).1
        omega
      simp only [hem, card_empty, Nat.cast_zero]
      exact hd
    · have hmL : m ≤ L^k := Nat.le_of_lt_succ (mem_range.mp hm)
      calc
        _ ≤ (m.divisors.card : ℝ)^k := by exact_mod_cast CubicHighMoment.product_fiber_le I k m hm0
        _ ≤ _ := by
          apply pow_le_pow_left₀ (by positivity)
          exact (hdiv m (Nat.pos_of_ne_zero hm0)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmL) he.le) hK.le)
  have hGram (b : ℕ → ℂ) :
      ∑ p ∈ P, ‖∑ m ∈ M, b m * natCharacter (χ p) m‖^2 ≤ C * ∑ m ∈ M, ‖b m‖^2 := by
    change (∑ p ∈ P, ‖∑ m ∈ range (L^k+1), b m * χ p (m : ZMod p)‖^2) ≤ _
    simpa only [M, C, zero_add] using
      CubicDiagonalReduction.dyadic_prime_family_sieve P X 0 (L^k+1) χ b hP hp hn
  exact CubicHighMoment.power_moment P I M k w (fun p => natCharacter (χ p)) C D hC hM hD hGram

end
end CubicPrimeMoment

end BundleSourceCubicPrimeMoment

section BundleSourceDyadicMaximal
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

/-- A block is (log length, start). Shift both initial segment blocks and the test
function consistently, without a cyclic convention. -/
def blockShift (T : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun b := (b.1,T+b.2)
  inj' := by
    rintro ⟨l,a⟩ ⟨m,b⟩ h
    have hl := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp only [Prod.mk.injEq]
    constructor
    · exact hl
    · change T+a=T+b at hb
      omega

def dyadicTree : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,0)}
  | R+1 => insert (R+1,0) ((dyadicTree R) ∪ (dyadicTree R).map (blockShift (2^R)))

def blockSum {G : Type*} [AddCommMonoid G] (f : ℕ → G) (b : ℕ × ℕ) : G :=
  ∑ i ∈ Finset.range (2^b.1), f (b.2+i)

private lemma blockSum_shift {G : Type*} [AddCommMonoid G]
    (f : ℕ → G) (T : ℕ) (b : ℕ × ℕ) :
    blockSum f (blockShift T b) = blockSum (fun n => f (T+n)) b := by
  change (∑ i ∈ Finset.range (2^b.1), f (T+b.2+i)) =
    ∑ i ∈ Finset.range (2^b.1), f (T+(b.2+i))
  simp only [Nat.add_assoc]

private lemma top_mem_dyadicTree (R : ℕ) : (R,0) ∈ dyadicTree R := by
  cases R <;> simp [dyadicTree]

/-- Every initial segment in [0,2^R) is a sum of at most R+1 tree blocks.
The same selected blocks work for every summand function. -/
theorem dyadic_prefix_cover (R N : ℕ) (hN : N ≤ 2^R) :
    ∃ C : Finset (ℕ × ℕ), C ⊆ dyadicTree R ∧ C.card ≤ R+1 ∧
      ∀ f : ℕ → ℂ, (∑ i ∈ Finset.range N, f i) = ∑ b ∈ C, blockSum f b := by
  induction R generalizing N with
  | zero =>
    have h : N=0 ∨ N=1 := by simp only [pow_zero] at hN; omega
    rcases h with rfl|rfl
    · exact ⟨∅,by simp,by simp,fun _ => by simp⟩
    · exact ⟨{(0,0)},by simp [dyadicTree],by simp,fun _ => by simp [blockSum]⟩
  | succ R ih =>
    by_cases hL : N ≤ 2^R
    · obtain ⟨C,hC,hcard,hf⟩ := ih N hL
      refine ⟨C,?_ ,by omega,hf⟩
      intro b hb
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hC hb))
    · simp only [pow_succ] at hN
      have hsub : N-2^R ≤ 2^R := by omega
      obtain ⟨C,hC,hcard,hf⟩ := ih (N-2^R) hsub
      let B := C.map (blockShift (2^R))
      have hnot : (R,0) ∉ B := by
        intro hb
        obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hb
        have hs := congrArg Prod.snd hx
        change 2^R+x.2=0 at hs
        have hpos : 0 < (2:ℕ)^R := by positivity
        omega
      refine ⟨insert (R,0) B,?_,?_,?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (top_mem_dyadicTree R))
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨x,hC hx,rfl⟩))
      · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        omega
      · intro f
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp_rw [blockSum_shift]
        rw [← hf]
        simp only [blockSum, Nat.add_comm]
        have he : 2^R+(N-2^R)=N := by omega
        rw [← he, Finset.sum_range_add]
        simp [Nat.add_comm]

theorem dyadic_prefix_power (R N : ℕ) (hN : N ≤ 2^R) (k : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range N, f i‖^(k+1) ≤
      ((R:ℝ)+1)^k * ∑ b ∈ dyadicTree R, ‖blockSum f b‖^(k+1) := by
  obtain ⟨C,hC,hcard,hf⟩ := dyadic_prefix_cover R N hN
  rw [hf]
  have hcardR : (C.card:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast hcard
  calc
    _ ≤ (∑ b ∈ C, ‖blockSum f b‖)^(k+1) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (C.card:ℝ)^k * ∑ b ∈ C, ‖blockSum f b‖^(k+1) :=
      pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) k
    _ ≤ _ := by gcongr

/-- Uniform bound for *every* subinterval, using only one common dyadic
tree rather than a separate estimate for O(L²) endpoints. -/
theorem dyadic_interval_power (R l r : ℕ) (hl : l ≤ r) (hr : r ≤ 2^R)
    (k : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ Finset.Ico l r, f i‖^(k+1) ≤
      2^(k+1) * ((R:ℝ)+1)^k * ∑ b ∈ dyadicTree R, ‖blockSum f b‖^(k+1) := by
  let A i := ∑ n ∈ Finset.range i, f n
  have he : (∑ i ∈ Finset.Ico l r, f i) = A r-A l := by
    have hh : A l + (∑ i ∈ Finset.Ico l r, f i) = A r := Finset.sum_range_add_sum_Ico f hl
    rw [← hh]
    abel
  have hL := dyadic_prefix_power R l (hl.trans hr) k f
  have hR := dyadic_prefix_power R r hr k f
  rw [he]
  calc
    _ ≤ (‖A r‖+‖A l‖)^(k+1) := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ (2:ℝ)^k*(‖A r‖^(k+1)+‖A l‖^(k+1)) := by
      simpa only [Nat.add_sub_cancel] using add_pow_le (norm_nonneg (A r)) (norm_nonneg (A l)) (k+1)
    _ ≤ _ := by
      let U : ℝ := ((R:ℝ)+1)^k * ∑ b ∈ dyadicTree R, ‖blockSum f b‖^(k+1)
      calc
        _ ≤ (2:ℝ)^k*(U+U) := mul_le_mul_of_nonneg_left (add_le_add hR hL) (by positivity)
        _ = _ := by dsimp [U]; rw [pow_succ]; ring

end
end CubicDiagonalReduction


namespace CubicDiagonalReduction

noncomputable section

private lemma insert_sum_nonnegative {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x : ι) (f : ι → ℝ) (hx : 0 ≤ f x) :
    (∑ i ∈ insert x S, f i) ≤ f x + ∑ i ∈ S, f i := by
  by_cases h : x∈S
  · rw [Finset.insert_eq_of_mem h]
    exact le_add_of_nonneg_left hx
  · rw [Finset.sum_insert h]

private lemma union_sum_nonnegative {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S∪T, f i) ≤ (∑ i ∈ S,f i) + ∑ i ∈ T,f i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)

/-- The total block mass to any positive integral power is at most one
copy of the global mass per dyadic level. This is the key saving over a
union bound on all possible endpoints. -/
theorem dyadic_tree_mass (R m : ℕ) (hm : m≠0) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ b ∈ dyadicTree R, (blockSum w b)^m) ≤
      ((R:ℝ)+1)*(∑ n ∈ Finset.range (2^R), w n)^m := by
  induction R generalizing w with
  | zero => simp [dyadicTree, blockSum]
  | succ R ih =>
    let v (n : ℕ) := w (2^R+n)
    let A := ∑ n ∈ Finset.range (2^R), w n
    let B := ∑ n ∈ Finset.range (2^R), v n
    have hA : 0 ≤ A := Finset.sum_nonneg fun n _ => hw n
    have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hw (2^R+n)
    have hsplit : (∑ n ∈ Finset.range (2^(R+1)), w n) = A+B := by
      rw [show (2:ℕ)^(R+1)=2^R+2^R by rw [pow_succ]; omega, Finset.sum_range_add]
    have htop : blockSum w (R+1,0) = A+B := by
      simpa only [blockSum, Nat.zero_add] using hsplit
    rw [hsplit]
    calc
      _ ≤ (A+B)^m + ∑ b ∈ (dyadicTree R) ∪ (dyadicTree R).map (blockShift (2^R)),
          (blockSum w b)^m := by
        rw [← htop]
        exact insert_sum_nonnegative _ _ _ (pow_nonneg (Finset.sum_nonneg fun b _ => hw _) _)
      _ ≤ (A+B)^m + ((∑ b ∈ dyadicTree R, (blockSum w b)^m) +
          ∑ b ∈ (dyadicTree R).map (blockShift (2^R)), (blockSum w b)^m) := by
        refine add_le_add le_rfl (union_sum_nonnegative _ _ _ (fun b => ?_))
        exact pow_nonneg (Finset.sum_nonneg fun i _ => hw _) _
      _ ≤ (A+B)^m + (((R:ℝ)+1)*A^m + ((R:ℝ)+1)*B^m) := by
        rw [Finset.sum_map]
        simp_rw [blockSum_shift]
        exact add_le_add le_rfl (add_le_add (ih w hw) (ih v (fun n => hw (2^R+n))))
      _ ≤ (A+B)^m + ((R:ℝ)+1)*(A+B)^m := by
        rw [← mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_add_pow_le hA hB hm) (by positivity))
      _ = _ := by push_cast; ring

/-- Upgrade fixed-block moment inequalities to one bound uniform over
an interval which can be selected separately for each row. -/
theorem dyadic_interval_family {ι : Type*} (P : Finset ι) (R k m : ℕ)
    (hm : m≠0) (f : ι → ℕ → ℂ) (l r : ι → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, 0 ≤ w n)
    (hl : ∀ p ∈ P, l p ≤ r p) (hr : ∀ p ∈ P, r p ≤ 2^R)
    (hLin : ∀ b ∈ dyadicTree R,
      (∑ p ∈ P, ‖blockSum (f p) b‖^(k+1)) ≤ C * (blockSum w b)^m) :
    (∑ p ∈ P, ‖∑ n ∈ Finset.Ico (l p) (r p), f p n‖^(k+1)) ≤
      (2^(k+1) * ((R:ℝ)+1)^(k+1) * C) * (∑ n ∈ Finset.range (2^R), w n)^m := by
  let D : ℝ := 2^(k+1) * ((R:ℝ)+1)^k
  calc
    _ ≤ ∑ p ∈ P, D*(∑ b ∈ dyadicTree R, ‖blockSum (f p) b‖^(k+1)) :=
      Finset.sum_le_sum fun p hp => dyadic_interval_power R (l p) (r p) (hl p hp) (hr p hp) k (f p)
    _ = D*(∑ b ∈ dyadicTree R, ∑ p ∈ P, ‖blockSum (f p) b‖^(k+1)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ D*(∑ b ∈ dyadicTree R, C*(blockSum w b)^m) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hLin) (by dsimp [D]; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (dyadic_tree_mass R m hm w hw) (by dsimp [D]; positivity)).trans_eq ?_
      dsimp [D]
      rw [pow_succ ((R:ℝ)+1)]
      ring

end
end CubicDiagonalReduction


namespace CubicDiagonalReduction

theorem dyadic_block_in_range (R : ℕ) (b : ℕ × ℕ) (hb : b∈dyadicTree R) :
    b.2+2^b.1 ≤ 2^R := by
  induction R generalizing b with
  | zero =>
    have h : b=(0,0) := by simpa [dyadicTree] using hb
    simp [h]
  | succ R ih =>
    change b∈insert (R+1,0) ((dyadicTree R) ∪ (dyadicTree R).map (blockShift (2^R))) at hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · simp
    · rcases Finset.mem_union.mp hb with hb|hb
      · have h := ih b hb
        rw [pow_succ]
        omega
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb
        have h := ih u hu
        change 2^R+u.2+2^u.1 ≤ 2^(R+1)
        rw [pow_succ]
        omega

theorem blockSum_eq_Ico {G : Type*} [AddCommMonoid G]
    (f : ℕ → G) (b : ℕ × ℕ) :
    blockSum f b = ∑ i ∈ Finset.Ico b.2 (b.2+2^b.1), f i := by
  rw [Finset.sum_Ico_eq_sum_range, blockSum]
  simp [Nat.add_comm]

end CubicDiagonalReduction


end BundleSourceDyadicMaximal

section BundleSourceCubicMaximalMoment
open Finset CubicDiagonalReduction
namespace CubicMaximalMoment

private theorem erase_zero_sum {R : Type*} [AddCommMonoid R] (I : Finset ℕ)
    (f : ℕ → R) (hf : f 0 = 0) :
    ∑ n ∈ I.erase 0, f n = ∑ n ∈ I, f n := by
  apply sum_subset (erase_subset 0 I)
  intro n hn hnot
  have hn0 : n = 0 := by
    by_contra h
    exact hnot (mem_erase.mpr ⟨h,hn⟩)
  simpa only [hn0] using hf

/-- Maximal elementary high moment. The lower/upper endpoints may be
selected independently per prime row, so they may in particular realize the
largest absolutely valued interval sum. The coefficients are p-independent. -/
theorem maximal_prime_moment (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (P : Finset ℕ) (X R k : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
      (w : ℕ → ℂ) (l r : ℕ → ℕ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    w 0 = 0 → 0 < k → (∀ p ∈ P, l p ≤ r p) → (∀ p ∈ P, r p ≤ 2^R) →
    ∑ p ∈ P, ‖∑ n ∈ Ico (l p) (r p), w n * χ p (n : ZMod p)‖^(2*k) ≤
      (2^(2*k)*((R:ℝ)+1)^(2*k) *
      (((↑(((2^R)^k+1 : ℕ)) : ℝ)+4*(X:ℝ)^3) *
       (K * (((2^R)^k : ℕ) : ℝ)^e)^k)) *
      (∑ n ∈ range (2^R), ‖w n‖^2)^k := by
  classical
  obtain ⟨K,hK,hs⟩ := CubicPrimeMoment.sparse_moment e he
  refine ⟨K,hK,?_⟩
  intro P X R k χ w l r hP hp hn hw0 hk hl hr
  let L := 2^R
  let C : ℝ := ((↑(L^k+1 : ℕ) : ℝ)+4*(X:ℝ)^3) *
                (K * ((L^k : ℕ) : ℝ)^e)^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hidx : 2*k-1+1 = 2*k := by omega
  have hb (b : ℕ × ℕ) (hb' : b ∈ dyadicTree R) :
      (∑ p ∈ P, ‖blockSum (fun n => w n * χ p (n : ZMod p)) b‖^(2*k-1+1)) ≤
      C * (blockSum (fun n => ‖w n‖^2) b)^k := by
    rw [hidx]
    simp only [blockSum_eq_Ico]
    let I := Ico b.2 (b.2+2^b.1)
    have hI : I.erase 0 ⊆ Icc 1 L := by
      intro n hnx
      obtain ⟨hn0,hmem⟩ := mem_erase.mp hnx
      have hlt := (mem_Ico.mp hmem).2
      have hend := dyadic_block_in_range R b hb'
      exact mem_Icc.mpr ⟨by omega, le_trans (Nat.le_of_lt hlt) hend⟩
    have H := hs P (I.erase 0) X L k χ w hP hp hn hI
    have hf (p : ℕ) : ∑ n ∈ I.erase 0, w n * χ p (n : ZMod p) =
                         ∑ n ∈ I, w n * χ p (n : ZMod p) :=
      erase_zero_sum I _ (by simp [hw0])
    have hm : ∑ n ∈ I.erase 0, ‖w n‖^2 = ∑ n ∈ I, ‖w n‖^2 :=
      erase_zero_sum I _ (by simp [hw0])
    simp_rw [hf, hm] at H
    simpa only [C, I, mul_assoc] using H
  have H := dyadic_interval_family P R (2*k-1) k hk.ne'
      (fun p n => w n * χ p (n : ZMod p)) l r (fun n => ‖w n‖^2) C hC
      (fun n => sq_nonneg _) hl hr hb
  simpa only [hidx, C, L] using H

end CubicMaximalMoment

end BundleSourceCubicMaximalMoment

section BundleSourceCubicMomentBound
open Filter Finset Real
open scoped Topology
namespace CubicMomentBound

theorem dyadic_polynomial_absorb (m : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ((R:ℝ)+1)^m ≤ C * ((2:ℝ)^R)^u := by
  let b : ℝ := (2:ℝ)^u
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hu
  have hb0 := zero_lt_one.trans hb
  have hev : ∀ᶠ n : ℕ in atTop, (n:ℝ)^m / b^n < 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt m hb).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let C : ℝ := ((N:ℝ)+1)^m+b
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro R
  have heq : b^R = ((2:ℝ)^R)^u := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm u (R:ℝ),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [← heq]
  by_cases hh : N ≤ R+1
  · have h := (div_lt_iff₀ (pow_pos hb0 (R+1))).mp (hN (R+1) hh)
    have h' : ((R:ℝ)+1)^m ≤ b * b^R := by
      simpa only [Nat.cast_add, Nat.cast_one, one_mul, pow_succ, mul_comm b] using h.le
    exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; exact le_add_of_nonneg_left (by positivity)) (pow_nonneg hb0.le R))
  · have hrN : (R:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (show R+1 ≤ N+1 by omega)
    have hRC : ((R:ℝ)+1)^m ≤ C := (pow_le_pow_left₀ (by positivity) hrN m).trans
      (le_add_of_nonneg_right hb0.le)
    exact hRC.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hb.le))

/-- Absorbed, unconditional maximal prime-family moment: L=2^R, L^k≥X³.
With k, ε fixed the implied constant is independent of X, R, rows,
coefficients and every row-dependent interval. -/
theorem maximal_clean (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (X R : ℕ)
      (χ : (p : ℕ) → DirichletCharacter ℂ p) (w : ℕ → ℂ) (l r : ℕ → ℕ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    w 0 = 0 → X^3 ≤ (2^R)^k →
    (∀ p ∈ P, l p ≤ r p) → (∀ p ∈ P, r p ≤ 2^R) →
    ∑ p ∈ P, ‖∑ n ∈ Ico (l p) (r p), w n * χ p (n : ZMod p)‖^(2*k) ≤
      (C * ((2:ℝ)^R)^k * ((2:ℝ)^R)^ε) *
      (∑ n ∈ range (2^R), ‖w n‖^2)^k := by
  let e := ε / (2*(k:ℝ)^2)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K,hK,hmom⟩ := CubicMaximalMoment.maximal_prime_moment e he
  obtain ⟨C,hC,hpoly⟩ := dyadic_polynomial_absorb (2*k) (ε/2) (half_pos hε)
  refine ⟨(2:ℝ)^(2*k)*C*6*K^k,by positivity,?_⟩
  intro P X R χ w l r hP hp hn hw hX hl hr
  have H := hmom P X R k χ w l r hP hp hn hw hk hl hr
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  let L : ℝ := (2:ℝ)^R
  have hL : 0 < L := by dsimp [L]; positivity
  have hone : 1 ≤ L^k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hXR : (X:ℝ)^3 ≤ L^k := by dsimp [L]; exact_mod_cast hX
  have hsum : L^k + 1 + 4*(X:ℝ)^3 ≤ 6*L^k := by linarith
  have hprod : ((L^k)^e)^k = L^(ε/2) := by
    rw [← Real.rpow_mul_natCast (pow_nonneg hL.le k),
      ← Real.rpow_natCast_mul hL.le]
    congr 1
    dsimp [e]
    field_simp <;> ring
  have hpoly' : ((R:ℝ)+1)^(2*k) ≤ C*L^(ε/2) := hpoly R
  change 2^(2*k)*((R:ℝ)+1)^(2*k)*((L^k+1+4*(X:ℝ)^3)*(K*(L^k)^e)^k) ≤ _
  rw [mul_pow K, hprod]
  calc
    _ ≤ 2^(2*k)*(C*L^(ε/2))*((6*L^k)*(K^k*L^(ε/2))) := by gcongr
    _ = (2^(2*k)*C*6*K^k)*L^k*(L^(ε/2)*L^(ε/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hL]; dsimp [L]; ring_nf

end CubicMomentBound

end BundleSourceCubicMomentBound

section BundleSourceCubicExceptional
open Finset
namespace CubicExceptional

noncomputable def exceptional (P : Finset ℕ) (R : ℕ)
    (χ : (p : ℕ) → DirichletCharacter ℂ p) (w : ℕ → ℂ) (T : ℝ) : Finset ℕ := by
  classical
  exact P.filter fun p => ∃ l r : ℕ, l ≤ r ∧ r ≤ 2^R ∧
    T < ‖∑ n ∈ Ico l r, w n * χ p (n : ZMod p)‖

theorem exceptional_markov (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (X R : ℕ)
      (χ : (p : ℕ) → DirichletCharacter ℂ p) (w : ℕ → ℂ) (T : ℝ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    w 0 = 0 → X^3 ≤ (2^R)^k → 0 ≤ T →
    ((exceptional P R χ w T).card : ℝ) * T^(2*k) ≤
      (C * ((2:ℝ)^R)^k * ((2:ℝ)^R)^ε) *
      (∑ n ∈ range (2^R), ‖w n‖^2)^k := by
  classical
  obtain ⟨C,hC,hm⟩ := CubicMomentBound.maximal_clean k hk ε hε
  refine ⟨C,hC,?_⟩
  intro P X R χ w T hP hp hn h0 hX hT
  let B := exceptional P R χ w T
  have hBP : B ⊆ P := filter_subset _ _
  have hex (p : ℕ) : ∃ l r : ℕ, l ≤ r ∧ r ≤ 2^R ∧
    (p ∈ B → T < ‖∑ n ∈ Ico l r, w n * χ p (n : ZMod p)‖) := by
    by_cases hb : p ∈ B
    · obtain ⟨l,r,hl,hr,h⟩ := (mem_filter.mp hb).2
      exact ⟨l,r,hl,hr,fun _ => h⟩
    · exact ⟨0,0,le_rfl,Nat.zero_le _,fun h => (hb h).elim⟩
  choose l r hl hr hgood using hex
  calc
    _ = ∑ _p ∈ B, T^(2*k) := by simp [B]
    _ ≤ ∑ p ∈ B, ‖∑ n ∈ Ico (l p) (r p), w n * χ p (n : ZMod p)‖^(2*k) := by
      exact sum_le_sum fun p h => pow_le_pow_left₀ hT (hgood p h).le _
    _ ≤ _ := hm B X R χ w l r (hBP.trans hP) (fun p h => hp p (hBP h))
      (fun p h => hn p (hBP h)) h0 hX (fun p _ => hl p) (fun p _ => hr p)

/-- Numerical form used by both analytic branches: S measures actual
support size, and W bounds individual coefficient size. -/
theorem scale_exceptional (B C L S W δ E : ℝ) (k : ℕ)
    (hS : 0<S) (hδ : 0<δ)
    (h : B*(S*δ)^(2*k) ≤ (C*L^k*E)*(S*W^2)^k) :
    B ≤ C*(L/S)^k*E*(W/δ)^(2*k) := by
  apply (le_div_iff₀ (pow_pos (mul_pos hS hδ) (2*k))).2 at h
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [div_pow, div_pow]
      field_simp
      ring

end CubicExceptional

end BundleSourceCubicExceptional

section BundleSourceCubicExceptionalCount
open Finset
namespace CubicExceptional

/-- Threshold includes the coefficient scale W, which cancels from the
exceptional-set count. This is the form for both branches of Vaughan. -/
theorem exceptional_count (k : ℕ) (hk : 0<k) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X R : ℕ)
      (χ : (p : ℕ) → DirichletCharacter ℂ p) (w : ℕ → ℂ) (S W δ : ℝ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    w 0 = 0 → X^3 ≤ (2^R)^k → 0<S → 0<W → 0<δ →
    ∑ n ∈ range (2^R), ‖w n‖^2 ≤ S*W^2 →
    ((exceptional P R χ w (S*W*δ)).card : ℝ) ≤
      C * (((2:ℝ)^R)/S)^k * ((2:ℝ)^R)^ε * (δ⁻¹)^(2*k) := by
  obtain ⟨C,hC,h⟩ := exceptional_markov k hk ε hε
  refine ⟨C,hC,?_⟩
  intro P X R χ w S W δ hP hp hn hw hX hS hW hδ hmass
  have hbound := h P X R χ w (S*W*δ) hP hp hn hw hX (by positivity)
  have h' : ((exceptional P R χ w (S*W*δ)).card : ℝ) *
      (S*(W*δ))^(2*k) ≤ (C * ((2:ℝ)^R)^k * ((2:ℝ)^R)^ε)*(S*W^2)^k := by
    rw [← mul_assoc S]
    apply hbound.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass k) (by positivity)
  have h'' := scale_exceptional _ C ((2:ℝ)^R) S W (W*δ) (((2:ℝ)^R)^ε) k hS (mul_pos hW hδ) h'
  have heq : W/(W*δ) = δ⁻¹ := by field_simp
  simpa only [heq] using h''

theorem square_mass_of_support (I S : Finset ℕ) (w : ℕ → ℂ) (W : ℝ) (hW : 0≤W)
    (hout : ∀ n ∈ I, n ∉ S → w n = 0) (hb : ∀ n∈I, ‖w n‖≤W) :
    ∑ n ∈ I, ‖w n‖^2 ≤ (S.card:ℝ)*W^2 := by
  classical
  have he : ∑ n ∈ I ∩ S, ‖w n‖^2 = ∑ n∈I, ‖w n‖^2 := by
    apply sum_subset inter_subset_left
    intro n hn hnot
    have hns : n ∉ S := fun h => hnot (mem_inter.mpr ⟨hn,h⟩)
    simp [hout n hn hns]
  rw [← he]
  calc
    _ ≤ ∑ _n ∈ I ∩ S, W^2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hb n (mem_inter.mp hn).1) _
    _ = ((I∩S).card:ℝ)*W^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (inter_subset_right (s₁:=I) (s₂:=S)))) (sq_nonneg _)

theorem nearby_dyadic (L : ℕ) (hL : 0<L) :
    ∃ R : ℕ, L < 2^R ∧ 2^R ≤ 2*L := by
  refine ⟨L.log2+1,Nat.lt_log2_self,?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hL.ne')

end CubicExceptional

end BundleSourceCubicExceptionalCount

section BundleSourceCubicTypeIAggregation
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
noncomputable section

def typeICost (X p r a c : ℕ) (f : ArithmeticFunction ℝ) (isLog : Bool) : ℝ :=
  ‖∑ N ∈ Icc (2*X) (4*X),
    typeIAtom X f (typeIG isLog) N p a * star (typeIAtom X f (typeIG isLog) N r c)‖

noncomputable def typeIRep (a c r j : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ u : ℕ, u % a=j ∧ u ≡ r [MOD c] then some (Classical.choose h) else none

theorem typeIRep_some {a c r j u : ℕ} (hu : typeIRep a c r j = some u) :
    u % a=j ∧ u ≡ r [MOD c] := by
  classical
  unfold typeIRep at hu
  split_ifs at hu with h
  injection hu with hh
  exact hh ▸ Classical.choose_spec h

theorem typeIRep_none {a c r p : ℕ} (hu : typeIRep a c r (p % a) = none) :
    ¬ ∃ u : ℕ, u ≡ p [MOD a] ∧ u ≡ r [MOD c] := by
  classical
  unfold typeIRep at hu
  split_ifs at hu with h
  simpa only [Nat.ModEq] using h

/-- Rearrange the exact second moment into one fixed (r,a,c) cost at a time. -/
theorem typeI_energy_cost (X W : ℕ) (f : ArithmeticFunction ℝ) (isLog : Bool)
    (hf : ∀ a>W, f a=0) :
    cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN (f * typeIG isLog)) ≤
      ∑ r∈primeWindow X, ∑ a∈Icc 1 W, ∑ c∈Icc 1 W,
        ∑ p∈primeWindow X, typeICost X p r a c f isLog := by
  classical
  rw [typeI_energy_expand X W f _ hf]
  let P := primeWindow X
  let A := Icc 1 W
  let H := fun (pa rc : ℕ × ℕ) => ∑ N∈Icc (2*X) (4*X),
      typeIAtom X f (typeIG isLog) N pa.1 pa.2 *
        star (typeIAtom X f (typeIG isLog) N rc.1 rc.2)
  change (∑ pa∈P ×ˢ A, ∑ rc∈P ×ˢ A, H pa rc).re ≤ _
  calc
    _ ≤ ‖∑ pa∈P ×ˢ A, ∑ rc∈P ×ˢ A, H pa rc‖ := Complex.re_le_norm _
    _ ≤ ∑ pa∈P ×ˢ A, ∑ rc∈P ×ˢ A, ‖H pa rc‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun pa _ => norm_sum_le _ _)
    _ = _ := by
      rw [sum_comm]
      simp only [sum_product]
      apply sum_congr rfl
      intro r _
      change (∑ c∈A, ∑ p∈P, ∑ a∈A, ‖H (p,a) (r,c)‖) =
        ∑ a∈A, ∑ c∈A, ∑ p∈P, ‖H (p,a) (r,c)‖
      calc
        _ = ∑ c∈A, ∑ a∈A, ∑ p∈P, ‖H (p,a) (r,c)‖ := by
          apply sum_congr rfl
          intro c _
          rw [sum_comm]
        _ = _ := by rw [sum_comm]

/-- For one residue class the all-interval condition supplied by Markov
immediately gives the good row; an incompatible class has zero rows. -/
theorem typeI_fixed_cost_bound (X W a c r : ℕ) (f : ArithmeticFunction ℝ) (isLog : Bool)
    (hX : 1≤X) (hExp : Real.exp 1≤X) (hW : W≤X)
    (ha : a∈Icc 1 W) (hc : c∈Icc 1 W)
    (hr : r∈primeWindow X)
    (F M δ : ℝ) (hF : 0≤F) (hM : 0≤M) (hδ : 0≤δ)
    (hf : ∀ n∈Icc 1 W, |f n|≤F)
    (badSet : ℕ → Finset ℕ)
    (hExc : ∀ u : ℕ, ((badSet u).card : ℝ) ≤ M)
    (hGood : ∀ u p : ℕ, p∈primeWindow X → p ∉ badSet u → ∀ l t : ℕ, l≤t → t≤4*X+1 →
      ‖∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n‖ ≤ (5*(X:ℝ)/(a.lcm c : ℕ))*δ)
    (hTriv : ∀ u p : ℕ, p∈primeWindow X → ∀ l t : ℕ, t≤4*X+1 →
      ‖∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n‖ ≤ 5*(X:ℝ)/(a.lcm c : ℕ)) :
    (∑ p∈primeWindow X, typeICost X p r a c f isLog) ≤
      (2*F^2* (5*(X:ℝ)/(a.lcm c : ℕ)))*((X:ℝ)*δ+(a:ℝ)*M) := by
  classical
  let P := primeWindow X
  let S := 5*(X:ℝ)/(a.lcm c : ℕ)
  let bad := fun p : ℕ => match typeIRep a c r (p % a) with
    | none => False
    | some u => p ∈ badSet u
  have hS : 0≤S := by dsimp [S]; positivity
  have hP : (P.card:ℝ)≤X := by
    exact_mod_cast (show P.card≤X by
      have hh := card_le_card (filter_subset (fun p => p.Prime ∧ p % 3 = 1) (Ioc X (2*X)))
      change P.card ≤ (Ioc X (2*X)).card at hh
      rw [Nat.card_Ioc] at hh
      omega)
  have hrX := (mem_Ioc.mp (mem_filter.mp hr).1).2
  have ha1 := (mem_Icc.mp ha).1
  have hc1 := (mem_Icc.mp hc).1
  have H (p u : ℕ) (hp : p∈P) (hrep : typeIRep a c r (p % a) = some u)
      (B : ℝ) (hB : 0≤B)
      (hb : ∀ l t : ℕ, l≤t → t≤4*X+1 →
        ‖∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n‖≤B) :
      typeICost X p r a c f isLog ≤ 2*F^2*B := by
    have hpu : u ≡ p [MOD a] := (typeIRep_some hrep).1
    have hru := (typeIRep_some hrep).2
    have hpX := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hnorm := typeI_pair_norm_le X p r a c u f isLog hX hExp hpX hrX ha1 hc1
        ((mem_Icc.mp ha).2.trans hW) ((mem_Icc.mp hc).2.trans hW) hpu hru B hB hb
    exact hnorm.trans (by
      exact mul_le_mul_of_nonneg_right
        (show 2*|f a| * |f c| ≤ 2*F^2 by
          rw [pow_two,mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hf a ha) (hf c hc) (abs_nonneg _) hF) (by norm_num)) hB)
  apply typeI_residue_good_bad P a ha1 bad _ X M (2*F^2*S) δ (by positivity) hδ hP
  · intro j _
    cases hrep : typeIRep a c r j with
    | none =>
      have he : ((P.filter bad).filter (fun p => p % a=j)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hb := (mem_filter.mp (mem_filter.mp hp).1).2
        have hm := (mem_filter.mp hp).2
        dsimp [bad] at hb
        rw [hm,hrep] at hb
        exact hb
      simp [he,hM]
    | some u =>
      have hsub : ((P.filter bad).filter (fun p => p % a=j)) ⊆
          badSet u := by
        intro p hp
        have hb := (mem_filter.mp (mem_filter.mp hp).1).2
        have hm := (mem_filter.mp hp).2
        dsimp [bad] at hb
        rwa [hm,hrep] at hb
      have hcard : (((P.filter bad).filter (fun p => p % a=j)).card : ℝ) ≤
          ((badSet u).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      exact hcard.trans (hExc u)
  · intro p hp hb
    cases hrep : typeIRep a c r (p % a) with
    | none => exfalso; simpa [bad,hrep] using hb
    | some u => exact H p u hp hrep S hS (fun l t _ ht => hTriv u p hp l t ht)
  · intro p hp hb
    cases hrep : typeIRep a c r (p % a) with
    | none =>
      have he := typeI_pair_incompatible X p r a c f (typeIG isLog)
        (mem_Ioc.mp (mem_filter.mp hp).1).2 hrX (typeIRep_none hrep)
      unfold typeICost
      rw [he,norm_zero]
      positivity
    | some u =>
      have hn : p ∉ badSet u := by
        simpa [bad,hrep] using hb
      have H' := H p u hp hrep (S*δ) (mul_nonneg hS hδ)
        (fun l t hlt ht => hGood u p hp hn l t hlt ht)
      simpa only [mul_assoc] using H'

end
end CubicDiagonal

end BundleSourceCubicTypeIAggregation

section BundleSourceCubicProgressionBad
open Finset CubicDiagonalReduction
namespace CubicExceptional

/-- A nonexceptional prime controls every permitted interval, not merely one
preselected pair of endpoints. -/
theorem good_interval {P : Finset ℕ} {R p : ℕ}
    {χ : (p : ℕ) → DirichletCharacter ℂ p} {w : ℕ → ℂ} {T : ℝ}
    (hp : p∈P) (hg : p∉exceptional P R χ w T)
    (l r : ℕ) (hl : l≤r) (hr : r≤2^R) :
    ‖∑ n∈Ico l r, w n * χ p (n : ZMod p)‖ ≤ T := by
  classical
  by_contra! hh
  exact hg (mem_filter.mpr ⟨hp, l,r,hl,hr,hh⟩)

noncomputable def progressionRow (X d u r : ℕ) (χr : DirichletCharacter ℂ r) (n : ℕ) : ℂ :=
  if 1 ≤ n ∧ n≤4*X ∧ n≡u [MOD d] then star (χr (n : ZMod r)) else 0

/-- A genuine Type-I test with fixed r, CRT residue u, and sparse modulus d:
all but O_ε(d³ X^ε δ^{-6}) primes satisfy a simultaneous short-interval
bound at T=5(X/d)δ. The row is the actual conjugated χ_r. -/
theorem progression_exceptions (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X d u r : ℕ)
      (χ : (p : ℕ) → DirichletCharacter ℂ p) (δ : ℝ),
    P ⊆ Ioc X (2*X) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
    0<X → 0<d → d≤X → 0<δ →
    ∃ R : ℕ, 4*X<2^R ∧ 2^R ≤ 8*X ∧
      ((exceptional P R χ (progressionRow X d u r (χ r))
         (5*(X:ℝ)/(d:ℝ)*δ)).card : ℝ) ≤
      C * (2*(d:ℝ))^3 * (8*(X:ℝ))^ε * (δ⁻¹)^6 := by
  classical
  obtain ⟨C,hC,h⟩ := exceptional_count 3 (by decide) ε hε
  refine ⟨C,hC,?_⟩
  intro P X d u r χ δ hP hp hn hx hd hdx hδ
  obtain ⟨R,hR,hR'⟩ := nearby_dyadic (4*X) (by omega)
  have hR8 : 2^R ≤ 8*X := by omega
  refine ⟨R,hR,hR8,?_⟩
  let w := progressionRow X d u r (χ r)
  let F := (range (4*X+1)).filter (fun n => n ≡ u [MOD d])
  have hxR : 0<(X:ℝ) := by exact_mod_cast hx
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hS : 0<5*(X:ℝ)/(d:ℝ) := by positivity
  have hcardNat : (F.card)*d ≤ 5*X := by
    have h1 := Nat.mul_le_mul_right d (residue_count_card (4*X) d u)
    have h2 := Nat.div_mul_le_self (4*X) d
    dsimp only [F]
    nlinarith
  have hcardR : (F.card:ℝ) ≤ 5*(X:ℝ)/(d:ℝ) := by
    exact (le_div_iff₀ hdR).mpr (by exact_mod_cast hcardNat)
  have h0 : w 0 = 0 := by simp [w,progressionRow]
  have hmass : ∑ n∈range (2^R), ‖w n‖^2 ≤ (5*(X:ℝ)/(d:ℝ))*1^2 := by
    have hh := square_mass_of_support (range (2^R)) F w 1 (by norm_num) (by
      intro n _ hnot
      unfold w progressionRow
      split_ifs with ht
      · exact (hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),ht.2.2⟩)).elim
      · rfl) (by
      intro n _
      unfold w progressionRow
      split_ifs
      · simpa using (χ r).norm_le_one (n : ZMod r)
      · simp)
    simpa only [one_pow, mul_one] using (by simpa only [one_pow,mul_one] using hh.trans (mul_le_mul_of_nonneg_right hcardR (by positivity)))
  have hXpow : X^3 ≤ (2^R)^3 := Nat.pow_le_pow_left (by omega) _
  have hb := h P X R χ w (5*(X:ℝ)/(d:ℝ)) 1 δ hP hp hn h0 hXpow hS (by norm_num) hδ hmass
  simp only [mul_one] at hb
  apply hb.trans
  have h8 : (2:ℝ)^R ≤ 8*(X:ℝ) := by exact_mod_cast hR8
  have hratio : (2:ℝ)^R/(5*(X:ℝ)/(d:ℝ)) ≤ 2*(d:ℝ) := by
    apply (div_le_iff₀ hS).mpr
    rw [mul_div_assoc', ← mul_assoc, mul_comm (2*(d:ℝ)), mul_assoc]
    field_simp
    nlinarith
  gcongr

end CubicExceptional

end BundleSourceCubicProgressionBad

section BundleSourceCubicTypeITest
open Finset CubicDiagonalReduction CubicDiagonal
namespace CubicExceptional

private lemma restricted_mod_card (X a c u l t : ℕ) (ht : t≤4*X+1) :
    ((Ico l t).filter (fun n => n ≡ u [MOD a.lcm c])).card ≤ (4*X)/(a.lcm c)+1 := by
  refine (card_le_card (t := (range (4*X+1)).filter (fun n => n ≡ u [MOD a.lcm c])) ?_).trans (residue_count_card _ _ _)
  intro n h
  obtain ⟨hlr,hu⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hlr).2 ht),hu⟩

/-- Trivial interval bound for all rows, good or bad. -/
theorem typeI_trivial_interval (X p r a c u l t : ℕ) (ht : t≤4*X+1)
    (hd : 0<a.lcm c) (hdx : a.lcm c ≤ X) :
    ‖∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n‖ ≤ 5*(X:ℝ)/(a.lcm c : ℕ) := by
  classical
  let I := (Ico l t).filter (fun n => n ≡ u [MOD a.lcm c])
  have hrewrite : (∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n) =
      ∑ n∈I, star (chosenN r n)*chosenN p n := by
    simp only [I, sum_filter, typeIFixed, ite_mul, zero_mul]
  have hcard := restricted_mod_card X a c u l t ht
  have hN : I.card*(a.lcm c) ≤ 5*X := by
    have h1 := Nat.mul_le_mul_right (a.lcm c) hcard
    have h2 := Nat.div_mul_le_self (4*X) (a.lcm c)
    dsimp only [I]
    nlinarith
  rw [hrewrite]
  calc
    _ ≤ ∑ n∈I, ‖star (chosenN r n)*chosenN p n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈I, (1:ℝ) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul, norm_star]
      exact (mul_le_mul ((chosenCubic r).norm_le_one _) ((chosenCubic p).norm_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul (1:ℝ))
    _ = (I.card:ℝ) := by simp
    _ ≤ _ := (le_div_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast hN)

/-- Actual root definition agrees with the truncated progression row on all
N≤4X for a prime r, including N=0. -/
theorem progressionRow_eq_fixed (X a c u r n : ℕ) (hr : r.Prime) (hn : n≤4*X) :
    progressionRow X (a.lcm c) u r (chosenCubic r) n = typeIFixed r a c u n := by
  by_cases h : n=0
  · subst n
    letI : Fact r.Prime := ⟨hr⟩
    simp [progressionRow,typeIFixed,chosenN,MulChar.map_zero]
  · have hn1 : 1≤n := by omega
    simp [progressionRow,typeIFixed,chosenN,hn,hn1]

noncomputable def typeIBad (X R a c u r : ℕ) (δ : ℝ) : Finset ℕ :=
  exceptional (primeWindow X) R chosenCubic
    (progressionRow X (a.lcm c) u r (chosenCubic r))
    (5*(X:ℝ)/(a.lcm c:ℕ)*δ)

/-- One CRT residue's actual exceptional prime test used by Type-I rows. -/
theorem typeI_bad_card (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X a c u r : ℕ, ∀ δ : ℝ,
      0<X → 0<a.lcm c → a.lcm c ≤ X → 0<δ →
      ∃ R : ℕ, 4*X<2^R ∧ 2^R≤8*X ∧
        ((typeIBad X R a c u r δ).card:ℝ) ≤
          C*(2*(a.lcm c:ℕ):ℝ)^3*(8*(X:ℝ))^ε*(δ⁻¹)^6 := by
  classical
  obtain ⟨C,hC,h⟩ := progression_exceptions ε hε
  refine ⟨C,hC,?_⟩
  intro X a c u r δ hx hd hdx hδ
  exact h (primeWindow X) X (a.lcm c) u r chosenCubic δ (filter_subset _ _)
    (fun p hp => (mem_filter.mp hp).2.1) (fun p hp => (chosenCubic_spec (mem_filter.mp hp).2).1)
    hx hd hdx hδ

/-- Actual short-interval initial segment control for a nonexceptional p. -/
theorem typeI_good_interval (X R p r a c u l t : ℕ) (δ : ℝ)
    (hp : p ∈ primeWindow X) (hr : r.Prime)
    (hg : p ∉ typeIBad X R a c u r δ) (hR : 4*X<2^R)
    (hl : l≤t) (ht : t≤4*X+1) :
    ‖∑ n∈Ico l t, typeIFixed r a c u n * chosenN p n‖ ≤
        5*(X:ℝ)/(a.lcm c:ℕ)*δ := by
  have h := good_interval hp hg l t hl (by omega)
  apply le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [progressionRow_eq_fixed X a c u r n hr (by have := (mem_Ico.mp hn).2; omega)]
  rfl

private theorem ceil_dyadic_unique {X R S : ℕ} (hR : 4*X<2^R) (hR' : 2^R≤8*X)
    (hS : 4*X<2^S) (hS' : 2^S≤8*X) : R=S := by
  rcases lt_trichotomy R S with hh|hh|hh
  · have h : (2:ℕ)^(R+1) ≤ 2^S := Nat.pow_le_pow_right (by decide) hh
    rw [pow_succ] at h
    omega
  · exact hh
  · have h : (2:ℕ)^(S+1) ≤ 2^R := Nat.pow_le_pow_right (by decide) hh
    rw [pow_succ] at h
    omega

/-- Same R can be fixed for the entire task, not selected per test. -/
theorem typeI_bad_uniform (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X R a c u r : ℕ, ∀ δ : ℝ,
      0<X → 0<a.lcm c → a.lcm c ≤ X → 0<δ →
      4*X<2^R → 2^R≤8*X →
      ((typeIBad X R a c u r δ).card:ℝ) ≤
        C*((a.lcm c:ℕ):ℝ)^3*(X:ℝ)^ε*(δ⁻¹)^6 := by
  obtain ⟨K,hK,h⟩ := typeI_bad_card ε hε
  refine ⟨K*8*(8:ℝ)^ε,by positivity,?_⟩
  intro X R a c u r δ hx hd hdx hδ hR hR'
  obtain ⟨S,hS,hS',hs⟩ := h X a c u r δ hx hd hdx hδ
  obtain rfl : R=S := ceil_dyadic_unique hR hR' hS hS'
  apply hs.trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) (by positivity)]
  ring

end CubicExceptional


end BundleSourceCubicTypeITest

section BundleSourceCubicTypeIActualBound
namespace CubicDiagonal
open CubicDiagonalReduction CubicExceptional ArithmeticFunction Finset
noncomputable section

theorem typeI_actual_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (X W : ℕ) (f : ArithmeticFunction ℝ) (isLog : Bool) (F δ : ℝ),
      1≤X → Real.exp 1≤X → W^2≤X → 0≤F → 0<δ →
      (∀ a>W, f a=0) → (∀ a∈Icc 1 W, |f a|≤F) →
      cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN (f * typeIG isLog)) ≤
        C*F^2*((X:ℝ)^3*δ*(1+Real.log (W:ℝ))^3 +
          (X:ℝ)^2*((X:ℝ)^ε*(δ⁻¹)^6)*(W:ℝ)^7) := by
  obtain ⟨K,hK,hKbd⟩ := typeI_bad_uniform ε hε
  let C₀ : ℝ := max K 1
  have hC₀ : 0<C₀ := zero_lt_one.trans_le (le_max_right _ _)
  have h1C₀ : 1≤C₀ := le_max_right _ _
  refine ⟨10*C₀,by positivity,?_⟩
  intro X W f isLog F δ hX hExp hW hF hδ hf hfb
  let T : ℝ := (X:ℝ)^ε*(δ⁻¹)^6
  have hT : 0≤T := by dsimp [T]; positivity
  have hWX : W≤X := by
    by_cases hw : W=0
    · simp [hw]
    · have h1 : 1 ≤ W := by omega
      calc
        W = W*1 := by simp
        _ ≤ W*W := Nat.mul_le_mul_left W h1
        _ ≤ X := by simpa [pow_two] using hW
  obtain ⟨R, hR, hR8⟩ := nearby_dyadic (4*X) (by omega)
  have hXp : 0<X := hX
  have hXr : (0:ℝ)≤X := by positivity
  let P := primeWindow X
  let cost (r a c : ℕ) := ∑ p∈P, typeICost X p r a c f isLog
  have hP : (P.card:ℝ)≤X := by
    exact_mod_cast (show P.card≤X by
      have hh := card_le_card (filter_subset (fun p => p.Prime ∧ p % 3 = 1) (Ioc X (2*X)))
      change P.card ≤ (Ioc X (2*X)).card at hh
      rw [Nat.card_Ioc] at hh
      omega)
  have hbd (r : ℕ) (hr : r∈P) (a : ℕ) (ha : a∈Icc 1 W) (c : ℕ) (hc : c∈Icc 1 W) :
      cost r a c ≤ 10*C₀*F^2*((X:ℝ)^2*δ*((a.lcm c:ℕ):ℝ)⁻¹ +
        (X:ℝ)*T*(a:ℝ)*((a.lcm c:ℕ):ℝ)^2) := by
    let d := a.lcm c
    have ha0 := (mem_Icc.mp ha).1
    have hc0 := (mem_Icc.mp hc).1
    have hd : 0<d := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hdX : d ≤ X := by
      calc
        d ≤ a*c := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul a c)
        _ ≤ W*W := Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hc).2
        _ ≤ X := by simpa [pow_two] using hW
    have hdR : (0:ℝ)<d := by exact_mod_cast hd
    have hKX (u : ℕ) : ((typeIBad X R a c u r δ).card:ℝ)≤C₀*(d:ℝ)^3*T := by
      calc
        _ ≤ K*(d:ℝ)^3*(X:ℝ)^ε*(δ⁻¹)^6 := hKbd X R a c u r δ hXp hd hdX hδ hR (by omega)
        _ ≤ C₀*(d:ℝ)^3*T := by
          unfold T
          simp only [← mul_assoc]
          gcongr
          exact le_max_left _ _
    have hxR : 4*X+1 ≤ 2^R := hR
    have hh := typeI_fixed_cost_bound X W a c r f isLog hX hExp hWX ha hc hr F
      (C₀*(d:ℝ)^3*T) δ hF (by positivity) hδ.le hfb (fun u => typeIBad X R a c u r δ) hKX
      (fun u p hp hg l t hlt ht => typeI_good_interval X R p r a c u l t δ hp
        (mem_filter.mp hr).2.1 hg hR hlt ht)
      (fun u p _ l t ht => typeI_trivial_interval X p r a c u l t ht hd hdX)
    apply hh.trans
    change (2*F^2*(5*(X:ℝ)/(d:ℝ)))*((X:ℝ)*δ+(a:ℝ)*(C₀*(d:ℝ)^3*T)) ≤ _
    rw [show (2*F^2*(5*(X:ℝ)/(d:ℝ)))*((X:ℝ)*δ+(a:ℝ)*(C₀*(d:ℝ)^3*T)) =
      (10*F^2)*((X:ℝ)^2*δ*(d:ℝ)⁻¹ + C₀*((X:ℝ)*T*(a:ℝ)*(d:ℝ)^2)) by
        field_simp; ring]
    have hone : (X:ℝ)^2*δ*(d:ℝ)⁻¹ ≤ C₀*((X:ℝ)^2*δ*(d:ℝ)⁻¹) :=
      le_mul_of_one_le_left (by positivity) h1C₀
    calc
      _ ≤ (10*F^2)*(C₀*((X:ℝ)^2*δ*(d:ℝ)⁻¹) + C₀*((X:ℝ)*T*(a:ℝ)*(d:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hone _) (by positivity)
      _ = _ := by ring
  exact (typeI_energy_cost X W f isLog hf).trans
    (typeI_sum_aggregate P W X δ T (10*C₀*F^2) hXr hδ.le hT (by positivity) hP cost hbd)

end
end CubicDiagonal

end BundleSourceCubicTypeIActualBound

section BundleSourceCubicTypeIComplete
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

/-- Both concrete Type I contributions in the actual Vaughan decomposition.
This is independent of any hypotheses on character sums or the Type II part.
It reaches an exponent 2.95 uniformly for all sufficiently large X. -/
theorem actual_typeI_parts :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X : ℕ, X₀≤X →
      let U := hundredthCut X
      let W := fun f => cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN f)
      (W (afCut U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) ≤
        C*(X:ℝ)^(3-1/20:ℝ)) ∧
      (W ((afCut U (μ : ArithmeticFunction ℝ)*afCut U vonMangoldt)*(ζ : ArithmeticFunction ℝ)) ≤
        C*(X:ℝ)^(3-1/20:ℝ)) := by
  obtain ⟨C,hC,h⟩ := typeI_actual_bound (1/100:ℝ) (by norm_num)
  obtain ⟨K,hK,hcoeff⟩ := typeI_coeff_scale
  have hK' := zero_lt_one.trans_le hK
  refine ⟨C*K^2*(101^3+1),by positivity, max 4 ⌈Real.exp 1⌉₊,le_max_left _ _,?_⟩
  intro X hX₀
  have hx : 1≤X := by omega
  have hxR : 1≤(X:ℝ) := by exact_mod_cast hx
  have hxpos := zero_lt_one.trans_le hxR
  have he1 : Real.exp 1 ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 4 ⌈Real.exp 1⌉₊).trans hX₀))
  let U := hundredthCut X
  obtain ⟨hU1,hU,hU2⟩ := hundredthCut_window X hx
  have hgen (W : ℕ) (f : ArithmeticFunction ℝ) (b : Bool) (hWmin : 1≤W)
      (hWmax : (W:ℝ)≤(X:ℝ)^(1/50:ℝ)) (hf : ∀ a>W, f a=0)
      (hfb : ∀ a∈Icc 1 W, |f a| ≤ K*(X:ℝ)^(1/100:ℝ)) :
      cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN (f*typeIG b)) ≤
        (C*K^2*(101^3+1))*(X:ℝ)^(3-1/20:ℝ) := by
    have hW2 : W^2≤X := by
      have hh : (W:ℝ)^2≤(X:ℝ) := by
        calc
          _ ≤ ((X:ℝ)^(1/50:ℝ))^2 := pow_le_pow_left₀ (by positivity) hWmax _
          _ = (X:ℝ)^(1/25:ℝ) := by rw [← Real.rpow_mul_natCast hxpos.le]; norm_num
          _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hxR (show (1/25:ℝ)≤1 by norm_num)
      exact_mod_cast hh
    exact (h X W f b (K*(X:ℝ)^(1/100:ℝ)) ((X:ℝ)^(-1/10:ℝ)) hx he1 hW2
      (by positivity) (by positivity) hf hfb).trans
      (typeI_numeric_budget X W C K hxR (by exact_mod_cast hWmin) hWmax hC.le hK'.le)
  have hUmax : (U:ℝ)≤(X:ℝ)^(1/50:ℝ) :=
    hU.trans (Real.rpow_le_rpow_of_exponent_le hxR (by norm_num))
  have hUX : U≤X := by
    have hh := hU.trans (show (X:ℝ)^(1/100:ℝ) ≤ (X:ℝ) by
      simpa using Real.rpow_le_rpow_of_exponent_le hxR (show (1/100:ℝ)≤1 by norm_num))
    exact_mod_cast hh
  have hU2X : U*U≤X := by
    have hh := hU2.trans (show (X:ℝ)^(1/50:ℝ) ≤ (X:ℝ) by
      simpa using Real.rpow_le_rpow_of_exponent_le hxR (show (1/50:ℝ)≤1 by norm_num))
    exact_mod_cast hh
  constructor
  · simpa only [typeIG, if_true] using hgen U (afCut U (μ : ArithmeticFunction ℝ)) true hU1 hUmax
      (fun a ha => afCut_moebius_zero U a ha)
      (fun a ha => (hcoeff X U U a (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans hUX)).1)
  · simpa only [typeIG, Bool.false_eq_true, if_false] using hgen (U*U)
      (afCut U (μ : ArithmeticFunction ℝ)*afCut U vonMangoldt) false (Nat.mul_pos hU1 hU1) hU2
      (fun a ha => first_convolution_supported U U a ha _ _)
      (fun a ha => (hcoeff X U U a (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans hU2X)).2)

end
end CubicDiagonal

end BundleSourceCubicTypeIComplete

section BundleSourceCubicBilinearRows
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
noncomputable section

def bilinearTail (U V : ℕ) (f g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ((f-afCut U f)*(ζ : ArithmeticFunction ℝ))*(g-afCut V g)

def alphaTail (U : ℕ) (f : ArithmeticFunction ℝ) (a : ℕ) : ℝ :=
  ((f-afCut U f)*(ζ : ArithmeticFunction ℝ)) a

def betaTail (V : ℕ) (g : ArithmeticFunction ℝ) (b : ℕ) : ℝ :=
  (g-afCut V g) b

/-- The residual convolution written in the (a,b) coordinates used by the
short-character-moment estimate. This retains both original q bounds. -/
def natIIAtom (P : Finset ℕ) (X N U V : ℕ) (f g : ArithmeticFunction ℝ) (x : ℕ×ℕ) : ℂ :=
  if x.1*x.2 ≤ N ∧ N-x.1*x.2 ∈ P ∧ X<x.1*x.2 ∧ x.1*x.2≤2*X then
    ((alphaTail U f x.1 * betaTail V g x.2) / Real.log (x.1*x.2 : ℕ) : ℝ) *
      chosenN (N-x.1*x.2) (x.1*x.2)
  else 0

private theorem component_le_product (a b : ℕ) (h : 0<a*b) :
    a≤a*b ∧ b≤a*b := by
  have ha : 1≤a := Nat.pos_of_ne_zero (fun h' => by simp [h'] at h)
  have hb : 1≤b := Nat.pos_of_ne_zero (fun h' => by simp [h'] at h)
  exact ⟨by simpa using Nat.mul_le_mul_left a hb, by simpa using Nat.mul_le_mul_right b ha⟩

private theorem divisor_pairs_eq (U V q Y : ℕ) (h : 0<q) (hqY : q≤Y) :
    q.divisorsAntidiagonal.filter (fun ab => U<ab.1 ∧ V<ab.2) =
      ((Ioc U Y) ×ˢ (Ioc V Y)).filter (fun ab => ab.1*ab.2=q) := by
  ext ab
  simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨hm,_⟩,ha,hb⟩
    have hle := component_le_product ab.1 ab.2 (hm ▸ h)
    exact ⟨⟨⟨ha,(hm ▸ hle.1).trans hqY⟩,⟨hb,(hm ▸ hle.2).trans hqY⟩⟩,hm⟩
  · rintro ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,hm⟩
    exact ⟨⟨hm,h.ne'⟩,ha,hb⟩

theorem afRow_bilinear_tail (P : Finset ℕ) (X N U V : ℕ) (f g : ArithmeticFunction ℝ)
    (hPN : ∀ p∈P, p≤N) :
    afRow P X N chosenN (bilinearTail U V f g) =
      ∑ ab ∈ Ioc U (2*X) ×ˢ Ioc V (2*X), natIIAtom P X N U V f g ab := by
  classical
  let S := Ioc U (2*X) ×ˢ Ioc V (2*X)
  let T := fun (ab : ℕ×ℕ) (p : ℕ) =>
    ((alphaTail U f ab.1 * betaTail V g ab.2) / Real.log (ab.1*ab.2 : ℕ) : ℝ) *
      chosenN p (ab.1*ab.2)
  have hz (p : ℕ) (hp : p∈P) :
      (if X<N-p ∧ N-p≤2*X then
          (((bilinearTail U V f g) (N-p) / Real.log (N-p : ℕ) : ℝ):ℂ)*chosenN p (N-p)
        else 0) =
        ∑ ab∈S, if ab.1*ab.2=N-p ∧ X<ab.1*ab.2 ∧ ab.1*ab.2≤2*X then T ab p else 0 := by
    by_cases hq : X<N-p ∧ N-p≤2*X
    · have hq0 : 0<N-p := by omega
      rw [if_pos hq, bilinearTail, vaughan_last_factors, divisor_pairs_eq U V _ _ hq0 hq.2,
        sum_filter, sum_div, Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl
      intro ab hab
      by_cases he : ab.1*ab.2=N-p
      · have hb := (mem_Ioc.mp (mem_product.mp hab).2).1
        have hb' : betaTail V g ab.2 = g ab.2 := by
          unfold betaTail
          rw [afTail_apply, if_pos hb]
        have hh : ab.1*ab.2=N-p ∧ X<ab.1*ab.2 ∧ ab.1*ab.2≤2*X :=
          ⟨he,by rw [he]; exact hq.1,by rw [he]; exact hq.2⟩
        rw [if_pos he, if_pos hh]
        simp only [T,hb',alphaTail,he]
      · simp [he]
    · rw [if_neg hq]
      symm
      apply sum_eq_zero
      intro ab _
      split_ifs with he
      · exact (hq (he.1 ▸ ⟨he.2.1,he.2.2⟩)).elim
      · rfl
  unfold afRow partnerRows
  rw [sum_filter]
  calc
    _ = ∑ p∈P, ∑ ab∈S, if ab.1*ab.2=N-p ∧ X<ab.1*ab.2 ∧ ab.1*ab.2≤2*X then T ab p else 0 :=
      sum_congr rfl hz
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ab _
      by_cases hgate : ab.1*ab.2 ≤ N ∧ N-ab.1*ab.2 ∈ P ∧ X<ab.1*ab.2 ∧ ab.1*ab.2≤2*X
      · refine (sum_eq_single (N-ab.1*ab.2) ?_ ?_).trans ?_
        · intro p hp hne
          have hpN := hPN p hp
          exact if_neg (fun hh => hne (by omega))
        · exact fun hn => (hn hgate.2.1).elim
        · have he : ab.1*ab.2 = N-(N-ab.1*ab.2) := by omega
          have hh : ab.1*ab.2=N-(N-ab.1*ab.2) ∧ X<ab.1*ab.2 ∧ ab.1*ab.2≤2*X :=
            ⟨he,hgate.2.2⟩
          simp only [natIIAtom, if_pos hgate, if_pos hh]
          rfl
      · rw [natIIAtom,if_neg hgate]
        apply sum_eq_zero
        intro p hp
        have hpN := hPN p hp
        apply if_neg
        intro he
        have hsub : N-ab.1*ab.2=p := by omega
        exact hgate ⟨by omega,hsub ▸ hp,he.2⟩

end
end CubicDiagonal

end BundleSourceCubicBilinearRows

section BundleSourceCubicDyadicBlocks
namespace CubicDiagonal
open Finset

/-- A positive index above 1 belongs to exactly one (A,2A] power-of-two block. -/
def factorBlock (a : ℕ) : ℕ := (a-1).log2

theorem factorBlock_mem (a : ℕ) (ha : 1<a) :
    a ∈ Ioc (2^factorBlock a) (2*2^factorBlock a) := by
  have hpos : 0<a-1 := by omega
  have hlo := Nat.log2_self_le hpos.ne'
  have hhi := Nat.lt_log2_self (n := a-1)
  rw [pow_succ, Nat.mul_comm] at hhi
  exact mem_Ioc.mpr ⟨by simpa [factorBlock] using (show 2^(a-1).log2<a by omega),
    by simpa [factorBlock] using (show a≤2*2^(a-1).log2 by omega)⟩

theorem factorBlock_unique {a k : ℕ} (ha : a∈Ioc (2^k) (2*2^k)) :
    factorBlock a = k := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp ha
  have hp : 0<2^k := by positivity
  have ha1 : 1<a := by omega
  have hpos : 0<a-1 := by omega
  apply le_antisymm
  · have hpw : 2^factorBlock a < 2^(k+1) := by
      have hh := (mem_Ioc.mp (factorBlock_mem a ha1)).1
      rw [pow_succ, Nat.mul_comm]
      omega
    exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp hpw)
  · exact (Nat.le_log2 hpos.ne').mpr (by omega)

theorem factorBlock_mem_range (a Y : ℕ) (ha : 1<a) (hY : a≤Y) :
    factorBlock a ∈ range (Y.log2+1) := by
  have h0 : 0<Y := by omega
  apply mem_range.mpr
  apply Nat.lt_succ_iff.mpr
  apply (Nat.le_log2 h0.ne').mpr
  exact (mem_Ioc.mp (factorBlock_mem a ha)).1.le.trans hY

/-- Partition arbitrary finite multiplicative support into dyadic pairs.
The coefficient and all pre-existing restrictions stay inside the sum. -/
theorem sum_factor_blocks (S : Finset (ℕ×ℕ)) (Y : ℕ) (f : ℕ×ℕ → ℂ)
    (hS : ∀ x∈S, 1<x.1 ∧ x.1≤Y ∧ 1<x.2 ∧ x.2≤Y) :
    (∑ x∈S, f x) =
      ∑ i∈range (Y.log2+1), ∑ j∈range (Y.log2+1),
        ∑ x∈S.filter (fun x => x.1 ∈ Ioc (2^i) (2*2^i) ∧ x.2 ∈ Ioc (2^j) (2*2^j)), f x := by
  classical
  let I := range (Y.log2+1)
  let tag : ℕ×ℕ → ℕ×ℕ := fun x => (factorBlock x.1,factorBlock x.2)
  have htag : ∀ x∈S, tag x∈I×ˢ I := by
    intro x hx
    obtain ⟨h1,h2,h3,h4⟩ := hS x hx
    exact mem_product.mpr ⟨factorBlock_mem_range _ _ h1 h2, factorBlock_mem_range _ _ h3 h4⟩
  calc
    _ = ∑ v∈I×ˢ I, ∑ x∈S.filter (fun x => tag x=v), f x :=
      (sum_fiberwise_of_maps_to htag f).symm
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx,hv⟩
        obtain ⟨h1,_,h3,_⟩ := hS x hx
        have hi : factorBlock x.1 = i := congrArg Prod.fst hv
        have hj : factorBlock x.2 = j := congrArg Prod.snd hv
        exact ⟨hx,hi ▸ factorBlock_mem x.1 h1,hj ▸ factorBlock_mem x.2 h3⟩
      · rintro ⟨hx,hi,hj⟩
        exact ⟨hx,Prod.ext (factorBlock_unique hi) (factorBlock_unique hj)⟩

end CubicDiagonal

end BundleSourceCubicDyadicBlocks

section BundleSourceCubicBlockEnergy
namespace CubicDiagonal
open Finset

theorem combine_block_energy {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → κ → ℂ) (K : ℝ)
    (h : ∀ j∈J, ∑ i∈I, ‖f i j‖^2 ≤ K) :
    (∑ i∈I, ‖∑ j∈J, f i j‖^2) ≤ (J.card:ℝ)^2 * K := by
  have hh (i : ι) : ‖∑ j∈J, f i j‖^2 ≤ (J.card:ℝ) * ∑ j∈J, ‖f i j‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun j => ‖f i j‖))
  calc
    _ ≤ ∑ i∈I, (J.card:ℝ) * ∑ j∈J, ‖f i j‖^2 := sum_le_sum (fun i _ => hh i)
    _ = (J.card:ℝ)*∑ j∈J, ∑ i∈I, ‖f i j‖^2 := by rw [←mul_sum,sum_comm]
    _ ≤ (J.card:ℝ)*∑ _j∈J, K :=
      mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end CubicDiagonal

end BundleSourceCubicBlockEnergy

section BundleSourceTypeIIReindex
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

/-- Generic finite Type-II row before the first Cauchy–Schwarz. The function
u receives (p,a,b); it may already include the two dyadic cutoffs and
the exact factor 1/log(ab). -/
def typeIIRow (P A : Finset ℤ) (u : ℤ → ℤ → ℤ → ℂ) (N b : ℤ) : ℂ :=
  ∑ a ∈ A, if N-a*b ∈ P then u (N-a*b) a b else 0

theorem typeII_cauchy (J B : Finset ℤ) (β : ℤ → ℂ) (F : ℤ → ℤ → ℂ) :
    (∑ N ∈ J, ‖∑ b ∈ B, β b * F N b‖^2) ≤
      (∑ b ∈ B, ‖β b‖^2) * ∑ b ∈ B, ∑ N ∈ J, ‖F N b‖^2 := by
  rw [Finset.sum_comm (s := B) (t := J), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro N _
  have ht : ‖∑ b ∈ B, β b * F N b‖ ≤ ∑ b ∈ B, ‖β b‖*‖F N b‖ := by
    simpa only [Complex.norm_mul] using norm_sum_le B (fun b => β b * F N b)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq B (fun b => ‖β b‖) (fun b => ‖F N b‖))

private def sourceDomain (P A J : Finset ℤ) (b : ℤ) : Finset (ℤ × (ℤ × ℤ)) :=
  (J ×ˢ (A ×ˢ A)).filter fun x =>
    x.1-x.2.1*b ∈ P ∧ x.1-x.2.2*b ∈ P

private def targetDomain (P A J D : Finset ℤ) (b : ℤ) : Finset (ℤ × (ℤ × ℤ)) :=
  (P ×ˢ (D ×ˢ A)).filter fun x =>
    x.2.2-x.2.1 ∈ A ∧ x.1-x.2.1*b ∈ P ∧ x.1+(x.2.2-x.2.1)*b ∈ J

/-- Preserve the signed a-correlation: at fixed b, reindex using r=N-c*b
and d=a-c, so that p=r-d*b. No replacement of a signed sum by an elementwise
absolute bound is made. The finset D only needs to contain A-A. -/
theorem typeII_reindex (P A J D : Finset ℤ) (b : ℤ) (u : ℤ → ℤ → ℤ → ℂ)
    (hD : ∀ a ∈ A, ∀ c ∈ A, a-c ∈ D) :
    (∑ N ∈ J, typeIIRow P A u N b * conj (typeIIRow P A u N b)) =
      ∑ r ∈ P, ∑ d ∈ D, ∑ a ∈ A,
        if a-d ∈ A ∧ r-d*b ∈ P ∧ r+(a-d)*b ∈ J then
          u (r-d*b) a b * conj (u r (a-d) b) else 0 := by
  let f (x : ℤ × (ℤ × ℤ)) := u (x.1-x.2.1*b) x.2.1 b * conj (u (x.1-x.2.2*b) x.2.2 b)
  let g (x : ℤ × (ℤ × ℤ)) := u (x.1-x.2.1*b) x.2.2 b * conj (u x.1 (x.2.2-x.2.1) b)
  let T (x : ℤ × (ℤ × ℤ)) := (x.1-x.2.2*b,(x.2.1-x.2.2,x.2.1))
  let S (x : ℤ × (ℤ × ℤ)) := (x.1+(x.2.2-x.2.1)*b,(x.2.2,x.2.2-x.2.1))
  calc
    _ = ∑ x ∈ sourceDomain P A J b, f x := by
      simp only [sourceDomain, Finset.sum_filter, Finset.sum_product, f]
      apply Finset.sum_congr rfl
      intro N _
      simp only [typeIIRow, map_sum]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      by_cases ha : N-a*b ∈ P <;> by_cases hc : N-c*b ∈ P <;> simp [ha,hc]
    _ = ∑ x ∈ targetDomain P A J D b, g x := by
      refine Finset.sum_nbij' T S ?_ ?_ ?_ ?_ ?_
      · rintro ⟨N,a,c⟩ hx
        obtain ⟨hprod,hp,hr⟩ := Finset.mem_filter.mp hx
        obtain ⟨hN,hac⟩ := Finset.mem_product.mp hprod
        obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨hr,Finset.mem_product.mpr ⟨hD a ha c hc,ha⟩⟩,?_⟩
        change a-(a-c) ∈ A ∧ N-c*b-(a-c)*b ∈ P ∧ N-c*b+(a-(a-c))*b ∈ J
        simpa only [show a-(a-c)=c by ring, show N-c*b-(a-c)*b=N-a*b by ring,
          sub_add_cancel] using And.intro hc (And.intro hp hN)
      · rintro ⟨r,d,a⟩ hx
        obtain ⟨hprod,hc,hp,hN⟩ := Finset.mem_filter.mp hx
        obtain ⟨hr,hda⟩ := Finset.mem_product.mp hprod
        obtain ⟨_,ha⟩ := Finset.mem_product.mp hda
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨hN,Finset.mem_product.mpr ⟨ha,hc⟩⟩,?_⟩
        change r+(a-d)*b-a*b ∈ P ∧ r+(a-d)*b-(a-d)*b ∈ P
        simpa only [show r+(a-d)*b-a*b=r-d*b by ring, add_sub_cancel_right] using And.intro hp hr
      · rintro ⟨N,a,c⟩ _
        simp only [S,T]
        congr 1 <;> congr 1 <;> ring
      · rintro ⟨r,d,a⟩ _
        simp only [S,T]
        congr 1 <;> congr 1 <;> ring
      · rintro ⟨N,a,c⟩ _
        simp only [f,g,T,show N-c*b-(a-c)*b=N-a*b by ring,show a-(a-c)=c by ring]
    _ = _ := by simp [targetDomain, g, Finset.sum_filter, Finset.sum_product]

/-- Off the a=c diagonal, each possible prime p corresponds to at most one b. -/
theorem typeII_prime_row_injective (r : ℤ) {d : ℤ} (hd : d≠0) :
    Function.Injective (fun b : ℤ => r-d*b) := by
  intro b c h
  change r-d*b = r-d*c at h
  have hh : d*b = d*c := by omega
  exact mul_left_cancel₀ hd hh

/-- The a-coefficient is independent of p, once r,d are fixed. A real
denominator factor can remain inside the a sum for Abel summation. -/
theorem typeII_factor (χ : ℤ → ℤ → ℂ) (α : ℤ → ℂ) (w : ℤ → ℝ)
    (hmul : ∀ p m n, χ p (m*n) = χ p m * χ p n)
    (p r a d b : ℤ) :
    (α a * χ p (a*b) * (w (a*b) : ℂ)) *
      conj (α (a-d) * χ r ((a-d)*b) * (w ((a-d)*b):ℂ)) =
    (χ p b * conj (χ r b)) *
      ((α a * conj (α (a-d)) * conj (χ r (a-d))) * χ p a *
        ((w (a*b) : ℂ) * (w ((a-d)*b) : ℂ))) := by
  simp only [hmul, map_mul, Complex.conj_ofReal]
  ring

end
end CubicDiagonalReduction


end BundleSourceTypeIIReindex

section BundleSourceTypeIIActual
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

/-- Type-II arithmetic coefficient, carrying the actual q-cutoff and real
denominator weight. -/
def typeIIAtom (X : ℤ) (α : ℤ→ℂ) (χ : ℤ→ℤ→ℂ) (w : ℤ→ℝ) (p a b : ℤ) : ℂ :=
  if X<a*b ∧ a*b≤2*X then α a * χ p (a*b) * (w (a*b):ℂ) else 0

/-- For a fixed b,r,d of the actual expansion, all a support is one exact
interval. The remaining factor with p dependence is χ_p(a), not its
coefficient, and χ_p(b)conjχ_r(b) may be pulled out. -/
theorem typeII_actual_inner
    (X A b r d : ℤ) (P : Finset ℤ) (α : ℤ→ℂ) (χ : ℤ→ℤ→ℂ) (w : ℤ→ℝ)
    (hb : 0<b) (hP : P⊆dyadic X) (hr : r∈P) (hp : r-d*b∈P)
    (hmul : ∀ p m n, χ p (m*n)=χ p m * χ p n) :
    (∑ a∈dyadic A, if a-d∈dyadic A ∧ r-d*b∈P ∧
        r+(a-d)*b∈Finset.Icc (2*X) (4*X) then
        typeIIAtom X α χ w (r-d*b) a b * conj (typeIIAtom X α χ w r (a-d) b) else 0) =
      (χ (r-d*b) b * conj (χ r b)) *
      ∑ a∈Finset.Icc (typeIILower X A b d) (typeIIUpper X A b d),
        (α a * conj (α (a-d)) * conj (χ r (a-d))) * χ (r-d*b) a *
          ((w (a*b):ℂ)*(w ((a-d)*b):ℂ)) := by
  let J := Finset.Icc (typeIILower X A b d) (typeIIUpper X A b d)
  let K (a : ℤ) : Prop :=
    X<a*b ∧ a*b≤2*X ∧ X<(a-d)*b ∧ (a-d)*b≤2*X ∧ a-d∈dyadic A
  have hK (a : ℤ) : K a ∧ a∈dyadic A ↔ a∈J := by
    change K a ∧ a∈dyadic A ↔
      a∈Finset.Icc (typeIILower X A b d) (typeIIUpper X A b d)
    rw [← typeII_support_window X A b d a hb]
    simp only [K,dyadic,Finset.mem_Icc]
    omega
  have hJ : ((dyadic A).filter K)=J := by
    ext a
    exact ((Finset.mem_filter : _ ↔ a∈dyadic A ∧ K a).trans and_comm).trans (hK a)
  have hN (a : ℤ) (hlo : X<(a-d)*b) (hhi : (a-d)*b≤2*X) :
      r+(a-d)*b∈Finset.Icc (2*X) (4*X) := by
    have hr' := Finset.mem_Icc.mp (hP hr)
    exact Finset.mem_Icc.mpr (by omega)
  classical
  let f (a : ℤ) := (α a*χ (r-d*b) (a*b)*(w (a*b):ℂ)) *
    conj (α (a-d)*χ r ((a-d)*b)*(w ((a-d)*b):ℂ))
  calc
    _ = ∑ a∈(dyadic A).filter K, f a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases h1 : X<a*b ∧ a*b≤2*X
      · by_cases h2 : X<(a-d)*b ∧ (a-d)*b≤2*X
        · simp [typeIIAtom, f, h1.1, h1.2, h2.1, h2.2, hp, hN a h2.1 h2.2]
        · have hneg : ¬K a := fun h => h2 ⟨h.2.2.1,h.2.2.2.1⟩
          change ¬(X<a*b ∧ a*b≤2*X ∧ X<(a-d)*b ∧ (a-d)*b≤2*X ∧ a-d∈dyadic A) at hneg
          simp only [typeIIAtom,ite_eq_right h2,map_zero,mul_zero,ite_self,ite_eq_right hneg]
      · have hneg : ¬K a := fun h => h1 ⟨h.1,h.2.1⟩
        change ¬(X<a*b ∧ a*b≤2*X ∧ X<(a-d)*b ∧ (a-d)*b≤2*X ∧ a-d∈dyadic A) at hneg
        simp only [typeIIAtom,ite_eq_right h1,zero_mul,ite_self,ite_eq_right hneg]
    _ = _ := by
      rw [hJ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact typeII_factor χ α w hmul (r-d*b) r a d b

end
end CubicDiagonalReduction


end BundleSourceTypeIIActual

section BundleSourceTypeIIMomentLink
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

def toSignedChar (χ : (p:ℕ) → DirichletCharacter ℂ p) (p n : ℤ) : ℂ :=
  χ p.toNat (n : ZMod p.toNat)

lemma toSignedChar_mul (χ : (p:ℕ) → DirichletCharacter ℂ p) (p m n : ℤ) :
    toSignedChar χ p (m*n) = toSignedChar χ p m * toSignedChar χ p n := by
  simp [toSignedChar]

lemma toSignedChar_norm (χ : (p:ℕ) → DirichletCharacter ℂ p) (p n : ℤ) :
    ‖toSignedChar χ p n‖ ≤ 1 := by
  exact DirichletCharacter.norm_le_one (F:=ℂ) (n:=p.toNat) (χ p.toNat) (n:ZMod p.toNat)

lemma dyadic_nat_mem (A n : ℕ) :
    (n:ℤ)∈dyadic A ↔ n∈Finset.Ioc A (2*A) := by
  simp only [dyadic,Finset.mem_Icc,Finset.mem_Ioc]
  omega

def typeIISequence (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p)
    (r d : ℤ) (n : ℕ) : ℂ :=
  if (n:ℤ)∈dyadic A ∧ (n:ℤ)-d∈dyadic A then
    α n * conj (α ((n:ℤ)-d)) * conj (toSignedChar χ r ((n:ℤ)-d)) else 0

lemma typeIISequence_zero (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p) (r d : ℤ) :
    typeIISequence A α χ r d 0=0 := by
  have h : ¬(0:ℤ)∈dyadic A := by
    simp only [dyadic,Finset.mem_Icc]
    omega
  simp [typeIISequence,h]

lemma typeIISequence_norm
    (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p) (r d : ℤ)
    (W : ℝ) (hW : 0≤W) (hα : ∀ a∈dyadic A,‖α a‖≤W) (n : ℕ) :
    ‖typeIISequence A α χ r d n‖ ≤ W^2 := by
  unfold typeIISequence
  split
  · rename_i hs
    simp only [Complex.norm_mul, Complex.norm_conj]
    calc
      _ ≤ (W*W)*1 := by
        exact mul_le_mul (mul_le_mul (hα _ hs.1) (hα _ hs.2) (norm_nonneg _) hW)
          (toSignedChar_norm χ _ _) (norm_nonneg _) (mul_nonneg hW hW)
      _ = _ := by ring
  · simpa only [norm_zero] using sq_nonneg W

lemma typeIISequence_support (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p)
    (r d : ℤ) (n : ℕ) (hn : n∉Finset.Ioc A (2*A)) : typeIISequence A α χ r d n=0 := by
  have h : (n:ℤ)∉dyadic A := fun hh => hn ((dyadic_nat_mem A n).mp hh)
  simp [typeIISequence,h]

theorem typeIISequence_mass
    (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p) (r d : ℤ)
    (W : ℝ) (hW : 0≤W) (hα : ∀ a∈dyadic A,‖α a‖≤W) (I : Finset ℕ) :
    (∑ n∈I, ‖typeIISequence A α χ r d n‖^2) ≤ (A:ℝ)*(W^2)^2 := by
  have h := CubicExceptional.square_mass_of_support I (Finset.Ioc A (2*A))
    (typeIISequence A α χ r d) (W^2) (sq_nonneg W)
    (fun n _ hn => typeIISequence_support A α χ r d n hn)
    (fun n _ => typeIISequence_norm A α χ r d W hW hα n)
  have hcard : (Finset.Ioc A (2*A)).card = A := by rw [Nat.card_Ioc]; omega
  simpa only [hcard] using h

/-- The actual fixed-(r,d) coefficient sequence supports at most A points and
is independent of the candidate p. Markov at threshold A W² δ controls
all intervals at once, not just a preselected b-dependent interval. -/
theorem typeII_analytic_exceptions (k : ℕ) (hk : 0<k) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X A R : ℕ)
      (χ : (p:ℕ)→DirichletCharacter ℂ p) (α : ℤ→ℂ) (r d : ℤ) (W δ : ℝ),
      P⊆Finset.Ioc X (2*X) → (∀ p∈P,p.Prime) → (∀ p∈P,χ p≠1) →
      0<A → X^3≤(2^R)^k → 0<W → 0<δ → (∀ a∈dyadic A, ‖α a‖≤W) →
      ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d) ((A:ℝ)*W^2*δ)).card:ℝ) ≤
        C*(((2:ℝ)^R)/(A:ℝ))^k*((2:ℝ)^R)^ε*(δ⁻¹)^(2*k) := by
  obtain ⟨C,hC,h⟩ := CubicExceptional.exceptional_count k hk ε hε
  refine ⟨C,hC,?_⟩
  intro P X A R χ α r d W δ hP hPr hn hA hX hW hδ hα
  have hA' : 0<(A:ℝ) := by exact_mod_cast hA
  exact h P X R χ (typeIISequence A α χ r d) A (W^2) δ hP hPr hn
    (typeIISequence_zero A α χ r d) hX hA' (sq_pos_of_pos hW) hδ
    (typeIISequence_mass A α χ r d W hW.le hα (Finset.range (2^R)))

end
end CubicDiagonalReduction


end BundleSourceTypeIIMomentLink

section BundleSourceTypeIIRowLink
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

def natToSigned : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩

def inverseIntLog (n : ℤ) : ℝ := (Real.log (n:ℝ))⁻¹

def typeIICorrelation (P : Finset ℕ) (X A : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) : ℂ :=
  let S := P.map natToSigned
  ∑ a∈dyadic A, if a-d∈dyadic A ∧ r-d*b∈S ∧
      r+(a-d)*b∈Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)) then
    typeIIAtom X α (toSignedChar χ) inverseIntLog (r-d*b) a b *
      conj (typeIIAtom X α (toSignedChar χ) inverseIntLog r (a-d) b) else 0

lemma signed_mem_toNat (P : Finset ℕ) {p : ℤ} (hp : p∈P.map natToSigned) :
    p.toNat∈P := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hp
  simpa [natToSigned] using hn

lemma signed_prime_window {P : Finset ℕ} {X : ℕ} (hP : P⊆Finset.Ioc X (2*X)) :
    P.map natToSigned ⊆ dyadic X := by
  intro z hz
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hz
  exact (dyadic_nat_mem X n).mpr (hP hn)

private lemma typeII_window_map (l u : ℤ) (hl : 0≤l) (hlu : l≤u) :
    (Finset.Ico l.toNat (u.toNat+1)).map natToSigned = Finset.Icc l u := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hz
    have h := Finset.mem_Ico.mp hn
    change (n:ℤ)∈Finset.Icc l u
    exact Finset.mem_Icc.mpr (by omega)
  · intro hz
    have h := Finset.mem_Icc.mp hz
    refine Finset.mem_map.mpr ⟨z.toNat,Finset.mem_Ico.mpr (by omega),?_⟩
    change (z.toNat:ℤ)=z
    omega

/-- The actual signed Type II row is bounded by twice a common unweighted
interval maximum for its fixed-(r,d) coefficients. This checks the passage
from exponential-free exact reindexing to the numerical row inputs. -/
theorem typeII_row_from_interval (P : Finset ℕ) (X A R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) (M : ℝ)
    (hP : P⊆Finset.Ioc X (2*X)) (hb : 0<b) (hr : r∈P.map natToSigned)
    (hp : r-d*b∈P.map natToSigned) (hX : Real.exp 1≤(X:ℝ)) (hR : 2*A<2^R)
    (hM0 : 0≤M) (hM : ∀ l u:ℕ,l≤u → u≤2^R →
      ‖∑ n∈Finset.Ico l u,
        typeIISequence A α χ r d n * χ (r-d*b).toNat (n:ZMod (r-d*b).toNat)‖ ≤ M) :
    ‖typeIICorrelation P X A α χ b r d‖≤2*M := by
  let lo := typeIILower X A b d
  let hi := typeIIUpper X A b d
  let l := lo.toNat
  let u := hi.toNat+1
  let f (n:ℕ) := typeIISequence A α χ r d n * χ (r-d*b).toNat (n:ZMod (r-d*b).toNat)
  let w (n:ℕ) := inverseIntLog ((n:ℤ)*b) * inverseIntLog (((n:ℤ)-d)*b)
  let C := toSignedChar χ (r-d*b) b * conj (toSignedChar χ r b)
  have hphase : ‖C‖≤1 := by
    dsimp only [C]
    rw [Complex.norm_mul,Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul (toSignedChar_norm χ _ _)
      (toSignedChar_norm χ _ _) (norm_nonneg _) zero_le_one
  have he := typeII_actual_inner (X:ℤ) (A:ℤ) b r d (P.map natToSigned)
    α (toSignedChar χ) inverseIntLog hb (signed_prime_window hP) hr hp (toSignedChar_mul χ)
  by_cases hJ : lo≤hi
  · have hlo : 0≤lo := by
      have h := typeII_window_lower_ge X A b d
      dsimp only [lo]
      omega
    have hhi : hi≤2*(A:ℤ) := typeII_window_upper_le X A b d
    have hlu : l≤u := by dsimp [l,u]; omega
    have huR : u≤2^R := by dsimp [u]; omega
    have hmap : (Finset.Ico l u).map natToSigned = Finset.Icc lo hi := typeII_window_map lo hi hlo hJ
    have hs :
        (∑ a∈Finset.Icc lo hi,
          (α a * conj (α (a-d)) * conj (toSignedChar χ r (a-d))) * toSignedChar χ (r-d*b) a *
          ((inverseIntLog (a*b):ℂ)*(inverseIntLog ((a-d)*b):ℂ))) =
        ∑ n∈Finset.Ico l u, f n * (w n:ℂ) := by
      rw [← hmap,Finset.sum_map]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : (n:ℤ)∈Finset.Icc lo hi := by
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨n,hn,rfl⟩
      have hnF := (typeII_support_window X A b d (n:ℤ) hb).mpr hn'
      have hA₁ : (n:ℤ)∈dyadic A := Finset.mem_Icc.mpr (by omega)
      have hA₂ : (n:ℤ)-d∈dyadic A := Finset.mem_Icc.mpr (by omega)
      simp [natToSigned, f,w,typeIISequence,hA₁,hA₂,toSignedChar,Complex.ofReal_mul]
    have hs' : typeIICorrelation P X A α χ b r d = C*(∑ n∈Finset.Ico l u, f n*(w n:ℂ)) := by
      unfold typeIICorrelation
      rw [he]
      exact congrArg (C*·) hs
    have hqBase := (typeII_support_window X A b d lo hb).mpr
      (Finset.mem_Icc.mpr ⟨le_rfl,hJ⟩)
    have hExp : 1<Real.exp 1 := by
      simpa using (Real.exp_lt_exp.mpr (show (0:ℝ)<1 by norm_num))
    have hbig (n : ℕ) (hn : l≤n) :
        Real.exp 1 ≤ (((n:ℤ)*b:ℤ):ℝ) ∧ Real.exp 1 ≤ ((((n:ℤ)-d)*b:ℤ):ℝ) := by
      have hln : lo≤(n:ℤ) := by dsimp [l] at hn; omega
      have h1 := (le_of_lt hqBase.1).trans (mul_le_mul_of_nonneg_right hln hb.le)
      have h2 := (le_of_lt hqBase.2.2.1).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hln d) hb.le)
      exact ⟨hX.trans (by exact_mod_cast h1), hX.trans (by exact_mod_cast h2)⟩
    have hw (n : ℕ) (hn : l≤n) (_ : n≤u) : 0≤w n ∧ w n≤1 := by
      obtain ⟨h1,h2⟩ := hbig n hn
      have h1' := (Real.log_pos (hExp.trans_le h1)).le
      have h2' := (Real.log_pos (hExp.trans_le h2)).le
      refine ⟨mul_nonneg (inv_nonneg.mpr h1') (inv_nonneg.mpr h2'),?_⟩
      dsimp [w,inverseIntLog]
      simpa only [one_mul] using mul_le_mul (reciprocal_log_le_one h1) (reciprocal_log_le_one h2)
        (inv_nonneg.mpr h2') zero_le_one
    have hwmono (n : ℕ) (hn : l≤n) (_ : n<u) : w (n+1)≤w n := by
      obtain ⟨h1,h2⟩ := hbig n hn
      exact reciprocal_log_product_antitone (hExp.trans_le h1) (hExp.trans_le h2)
        (by exact_mod_cast (show (n:ℤ)*b ≤ ((n+1:ℕ):ℤ)*b from
          mul_le_mul_of_nonneg_right (by omega) hb.le))
        (by exact_mod_cast (show ((n:ℤ)-d)*b ≤ (((n+1:ℕ):ℤ)-d)*b from
          mul_le_mul_of_nonneg_right (by omega) hb.le))
    have hsum := abel_Ico_unit_monotone f w l u M hlu hM0
      (fun t ht htu => hM l t ht (htu.trans huR)) hw (Or.inl hwmono)
    calc
      _ = ‖C‖ * ‖∑ n∈Finset.Ico l u, f n*(w n:ℂ)‖ := by
        rw [hs', Complex.norm_mul]
      _ ≤ 1*(2*M) := mul_le_mul hphase hsum (norm_nonneg _) zero_le_one
      _ = _ := by ring
  · have hempty : Finset.Icc lo hi = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hJ ((Finset.mem_Icc.mp hn).1.trans (Finset.mem_Icc.mp hn).2)
    have hh : typeIICorrelation P X A α χ b r d = 0 := by
      unfold typeIICorrelation
      rw [he]
      change C*(∑ a∈Finset.Icc lo hi, _) = 0
      simp [hempty]
    simpa only [hh,norm_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2) hM0

end
end CubicDiagonalReduction


namespace CubicDiagonalReduction

noncomputable section

/-- Outside the maximal exceptional set, the actual Type-II row obeys the
good threshold. No p-dependent interval is fixed in advance. -/
theorem typeII_row_good (P : Finset ℕ) (X A R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) (T : ℝ)
    (hP : P⊆Finset.Ioc X (2*X)) (hb : 0<b) (hr : r∈P.map natToSigned)
    (hp : r-d*b∈P.map natToSigned) (hX : Real.exp 1≤(X:ℝ)) (hR : 2*A<2^R)
    (hT : 0≤T)
    (hgood : (r-d*b).toNat ∉ CubicExceptional.exceptional P R χ (typeIISequence A α χ r d) T) :
    ‖typeIICorrelation P X A α χ b r d‖≤2*T := by
  refine typeII_row_from_interval P X A R α χ b r d T hP hb hr hp hX hR hT ?_
  classical
  intro l u hlu hu
  apply not_lt.mp
  intro hbad
  apply hgood
  exact Finset.mem_filter.mpr ⟨signed_mem_toNat P hp,⟨l,u,hlu,hu,hbad⟩⟩

theorem typeII_sequence_trivial (A : ℕ) (α : ℤ→ℂ) (χ : (p:ℕ)→DirichletCharacter ℂ p)
    (r d : ℤ) (p : ℕ) (I : Finset ℕ) (W : ℝ) (hW : 0≤W)
    (hα : ∀ a∈dyadic A,‖α a‖≤W) :
    ‖∑ n∈I, typeIISequence A α χ r d n * χ p (n : ZMod p)‖≤ (A:ℝ)*W^2 := by
  let S := Finset.Ioc A (2*A)
  let f (n:ℕ) := typeIISequence A α χ r d n * χ p (n:ZMod p)
  have he : (∑ n∈I∩S,f n) = ∑ n∈I,f n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn h
    have hns : n∉S := fun hs => h (Finset.mem_inter.mpr ⟨hn,hs⟩)
    simp [f,typeIISequence_support A α χ r d n hns]
  change ‖∑ n∈I,f n‖≤_
  rw [←he]
  calc
    _ ≤ ∑ n∈I∩S,‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈I∩S,W^2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      simp only [f,Complex.norm_mul]
      simpa only [mul_one] using mul_le_mul (typeIISequence_norm A α χ r d W hW hα n)
        (DirichletCharacter.norm_le_one (F:=ℂ) (n:=p) (χ p) (n:ZMod p))
        (norm_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hcard : S.card=A := by dsimp [S]; rw [Nat.card_Ioc]; omega
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hcard

theorem typeII_row_trivial (P : Finset ℕ) (X A R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) (W : ℝ)
    (hP : P⊆Finset.Ioc X (2*X)) (hb : 0<b) (hr : r∈P.map natToSigned)
    (hp : r-d*b∈P.map natToSigned) (hX : Real.exp 1≤(X:ℝ)) (hR : 2*A<2^R)
    (hW : 0≤W) (hα : ∀ a∈dyadic A,‖α a‖≤W) :
    ‖typeIICorrelation P X A α χ b r d‖≤2*((A:ℝ)*W^2) := by
  refine typeII_row_from_interval P X A R α χ b r d _ hP hb hr hp hX hR (by positivity) ?_
  intro l u _ _
  exact typeII_sequence_trivial A α χ r d (r-d*b).toNat (Finset.Ico l u) W hW hα

end
end CubicDiagonalReduction


end BundleSourceTypeIIRowLink

section BundleSourceTypeIIFiberCounting
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

/-- Pull an exceptional p-row bound back to b without increasing its
cardinality: the key nonzero-d difference mechanism. -/
theorem typeII_bad_pullback (B P : Finset ℤ) (r d : ℤ) (hd : d≠0)
    (bad : ℤ→Prop) [DecidablePred bad] (hB : ∀ b∈B, r-d*b∈P) :
    ((B.filter (fun b => bad (r-d*b))).card) ≤ (P.filter bad).card := by
  refine Finset.card_le_card_of_injOn (fun b => r-d*b) ?_
    (typeII_prime_row_injective r hd).injOn
  intro b hb
  obtain ⟨hb1,hb2⟩ := Finset.mem_filter.mp (show b∈B.filter _ from hb)
  exact Finset.mem_filter.mpr ⟨hB b hb1,hb2⟩

/-- Fixed (r,d) Type-II signed correlation budget after the maximal moment. -/
theorem typeII_budget_fixed_row (B P : Finset ℤ) (r d : ℤ) (hd : d≠0)
    (bad : ℤ→Prop) [DecidablePred bad] (hB : ∀ b∈B, r-d*b∈P)
    (z : ℤ→ℝ) (B₀ M U δ : ℝ)
    (hU : 0≤U) (hδ : 0≤δ) (hB₀ : (B.card:ℝ)≤B₀)
    (hbadC : ((P.filter bad).card:ℝ)≤M)
    (hbad : ∀ b∈B, bad (r-d*b) → z b≤U)
    (hgood : ∀ b∈B, ¬bad (r-d*b) → z b≤U*δ) :
    (∑ b∈B,z b) ≤ U*(B₀*δ+M) := by
  refine finite_good_bad B (fun b => bad (r-d*b)) z B₀ M U δ hU hδ hB₀ ?_ hbad hgood
  exact (Nat.cast_le.mpr (typeII_bad_pullback B P r d hd bad hB)).trans hbadC

/-- The zero difference forces the same p row and costs at most #B*#P*#A
times a uniform square bound. The X³/A occurs after multiplication by
the outer Cauchy factor (#B up to subpower losses). -/
theorem typeII_diagonal_count (B P A J : Finset ℤ) (u : ℤ→ℤ→ℤ→ℂ) (W : ℝ)
    (hW : 0≤W) (hb : ∀ b∈B,∀ r∈P,∀ a∈A, ‖u r a b‖^2≤W) :
    (∑ b∈B,∑ r∈P,∑ a∈A, ‖if r+a*b∈J then u r a b * conj (u r a b) else 0‖) ≤
      (B.card:ℝ)*(P.card:ℝ)*(A.card:ℝ)*W := by
  calc
    _ ≤ ∑ b∈B,∑ r∈P,∑ a∈A, W := by
      refine Finset.sum_le_sum fun b hb' => Finset.sum_le_sum fun r hr' => Finset.sum_le_sum fun a ha' => ?_
      by_cases h : r+a*b∈J
      · simpa only [ite_eq_left h, Complex.norm_mul, Complex.norm_conj, ←pow_two] using hb b hb' r hr' a ha'
      · simpa only [ite_eq_right h,norm_zero] using hW
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end CubicDiagonalReduction


end BundleSourceTypeIIFiberCounting

section BundleSourceTypeIIEnergyBound
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

lemma typeII_dyadic_card (X : ℕ) : (dyadic (X:ℤ)).card=X := by
  have h := card_dyadic (X:=(X:ℤ)) (by omega)
  exact_mod_cast h

lemma natSigned_nonneg {P : Finset ℕ} {p : ℤ} (hp : p∈P.map natToSigned) :
    0≤p := by
  obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hp
  change 0≤(n:ℤ)
  omega

/-- Sum the actual b-indexed signed correlations at fixed (r,d).
Cubic nonprincipal Markov concerns p rows, and the p↦b relation is injective. -/
theorem typeII_fixed_actual_budget (P : Finset ℕ) (X A B R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (r d : ℤ) (W δ M : ℝ)
    (hP : P⊆Finset.Ioc X (2*X)) (hr : r∈P.map natToSigned) (hd : d≠0)
    (hX : Real.exp 1≤(X:ℝ)) (hR : 2*A<2^R)
    (hW : 0≤W) (hδ : 0≤δ) (hα : ∀ a∈dyadic A,‖α a‖≤W)
    (hcount : ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
      ((A:ℝ)*W^2*δ)).card:ℝ)≤M) :
    (∑ b∈dyadic B, ‖typeIICorrelation P X A α χ b r d‖) ≤
      (2*(A:ℝ)*W^2)*((B:ℝ)*δ+M) := by
  let Pz := P.map natToSigned
  let S := (dyadic B).filter (fun b => r-d*b∈Pz)
  let E := CubicExceptional.exceptional P R χ (typeIISequence A α χ r d) ((A:ℝ)*W^2*δ)
  let bad (p : ℤ) : Prop := p.toNat∈E
  have hPbad : ((Pz.filter bad).card:ℝ)≤M := by
    have hh : (Pz.filter bad).card≤E.card := by
      refine Finset.card_le_card_of_injOn Int.toNat ?_ ?_
      · intro p hp
        exact (Finset.mem_filter.mp (show p∈Pz.filter bad from hp)).2
      · intro p hp q hq h
        have hp' := natSigned_nonneg (Finset.mem_filter.mp (show p∈Pz.filter bad from hp)).1
        have hq' := natSigned_nonneg (Finset.mem_filter.mp (show q∈Pz.filter bad from hq)).1
        omega
    exact (Nat.cast_le.mpr hh).trans hcount
  have hS : (S.card:ℝ)≤(B:ℝ) := by
    apply Nat.cast_le.mpr
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (typeII_dyadic_card B)
  have hsum : (∑ b∈S, ‖typeIICorrelation P X A α χ b r d‖) =
      ∑ b∈dyadic B, ‖typeIICorrelation P X A α χ b r d‖ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hb'
    have hpn : r-d*b∉Pz := fun hp => hb' (Finset.mem_filter.mpr ⟨hb,hp⟩)
    have hpn2 : r-d*b∉P.map natToSigned := hpn
    simp [typeIICorrelation,hpn2]
  rw [←hsum]
  refine typeII_budget_fixed_row S Pz r d hd bad
    (fun b hb => (Finset.mem_filter.mp hb).2) _ B M (2*(A:ℝ)*W^2) δ
      (by positivity) hδ hS hPbad ?_ ?_
  · intro b hb _
    obtain ⟨hbB,hp⟩ := Finset.mem_filter.mp hb
    have hb' : 0<b := by have := Finset.mem_Icc.mp hbB; omega
    simpa only [mul_assoc] using typeII_row_trivial P X A R α χ b r d W hP hb' hr hp hX hR hW hα
  · intro b hb hgood
    obtain ⟨hbB,hp⟩ := Finset.mem_filter.mp hb
    have hb' : 0<b := by have := Finset.mem_Icc.mp hbB; omega
    simpa only [mul_assoc] using typeII_row_good P X A R α χ b r d
      ((A:ℝ)*W^2*δ) hP hb' hr hp hX hR (by positivity) hgood

def typeIIBlockEnergy (P : Finset ℕ) (X A B : ℕ) (α β : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) : ℝ :=
  let u := typeIIAtom (X:ℤ) α (toSignedChar χ) inverseIntLog
  ∑ N∈Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)),
    ‖∑ b∈dyadic B, β b*typeIIRow (P.map natToSigned) (dyadic A) u N b‖^2

/-- End-to-end finite Type II feasibility once the exceptional cardinal is
known. There is no unproved Type II estimate in this theorem's hypotheses:
only the already supplied count of above-threshold p rows and elementary
coefficient and scale bounds. -/
theorem typeIIBlockEnergy_bound (P : Finset ℕ) (X A B R : ℕ) (α β : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (W δ M C : ℝ)
    (hP : P⊆Finset.Ioc X (2*X)) (hA : 0<A) (hB : 0<B)
    (hX : Real.exp 1≤(X:ℝ)) (hR : 2*A<2^R)
    (hW : 0≤W) (hδ : 0≤δ) (hM : 0≤M) (hC : 0≤C)
    (hAB : (A:ℝ)*(B:ℝ)≤C*(X:ℝ))
    (hα : ∀ a∈dyadic A,‖α a‖≤W) (hβ : (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2)
    (hcount : ∀ r∈P.map natToSigned,∀ d∈shifts A,d≠0 →
      ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
        ((A:ℝ)*W^2*δ)).card:ℝ)≤M) :
    typeIIBlockEnergy P X A B α β χ ≤
      (4*W^2)^2*C^2*(X:ℝ)^3*((A:ℝ)⁻¹+δ+M/(B:ℝ)) := by
  let J := Finset.Icc (2*(X:ℤ)) (4*(X:ℤ))
  let Pz := P.map natToSigned
  let u := typeIIAtom (X:ℤ) α (toSignedChar χ) inverseIntLog
  let v := typeIICorrelation P X A α χ
  let βMass := ∑ b∈dyadic B,‖β b‖^2
  let K := 4*W^2
  let D := (X:ℝ)*(A:ℝ)*(B:ℝ)*K
  let G := (X:ℝ)*(A:ℝ)*((B:ℝ)*(A:ℝ)*δ)*K
  let H := (X:ℝ)*(A:ℝ)*((A:ℝ)*M)*K
  have hPcardN : Pz.card≤X :=
    (Finset.card_le_card (signed_prime_window hP)).trans_eq (typeII_dyadic_card X)
  have hPcard : (Pz.card:ℝ)≤X := by exact_mod_cast hPcardN
  have hdiag0 : (0:ℤ)∈shifts A := by
    simp only [shifts,Finset.mem_Icc]
    omega
  have hshift : ((shifts (A:ℤ)).erase 0).card≤2*A := by
    refine Finset.card_erase_le.trans ?_
    rw [shifts,Int.card_Icc]
    omega
  have hWcap (b : ℤ) (hb : b∈dyadic B) (r : ℤ) (hr : r∈Pz)
      (a : ℤ) (ha : a∈dyadic A) : ‖u r a b‖^2≤W^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [u,typeIIAtom]
    split
    · rename_i hq
      have hqr : Real.exp 1 ≤ (a*b:ℤ) := hX.trans (by exact_mod_cast hq.1.le)
      have h1 := reciprocal_log_le_one hqr
      have h0 : 0 ≤ inverseIntLog (a*b) := inv_nonneg.mpr (Real.log_nonneg
        ((show (1:ℝ)≤Real.exp 1 by simpa using Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)).trans hqr))
      simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
      dsimp only [inverseIntLog]
      calc
        _ ≤ W*1*1 := mul_le_mul (mul_le_mul (hα a ha) (toSignedChar_norm χ r (a*b)) (norm_nonneg _) hW)
          h1 h0 (by positivity)
        _ = _ := by ring
    · simpa only [norm_zero] using hW
  have hDiag : (∑ r∈Pz, ∑ b∈dyadic B,‖v b r 0‖) ≤ D := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ b∈dyadic B,∑ r∈Pz,∑ a∈dyadic A,
          ‖if r+a*b∈J then u r a b * conj (u r a b) else 0‖ := by
        refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun r hr => ?_
        change ‖typeIICorrelation P X A α χ b r 0‖≤_
        unfold typeIICorrelation
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun a ha => ?_
        have hrex := Finset.mem_map.mp (show r∈P.map natToSigned from hr)
        simp [ha,hrex,J,u]
      _ ≤ ((dyadic (B:ℤ)).card:ℝ)*(Pz.card:ℝ)*((dyadic (A:ℤ)).card:ℝ)*W^2 :=
        typeII_diagonal_count (dyadic B) Pz (dyadic A) J u (W^2) (sq_nonneg W) hWcap
      _ ≤ D := by
        rw [typeII_dyadic_card,typeII_dyadic_card]
        dsimp only [D,K]
        calc
          _ ≤ (B:ℝ)*X*A*W^2 := by gcongr
          _ ≤ _ := by nlinarith [show 0≤(B:ℝ)*X*A*W^2 by positivity]
  have hOff : (∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,∑ b∈dyadic B,‖v b r d‖) ≤ G+H := by
    let T := (2*(A:ℝ)*W^2)*((B:ℝ)*δ+M)
    have hT : 0≤T := by dsimp [T]; positivity
    calc
      _ ≤ ∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,T := by
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun d hd => ?_
        exact typeII_fixed_actual_budget P X A B R α χ r d W δ M hP hr
          (Finset.ne_of_mem_erase hd) hX hR hW hδ hα
          (hcount r hr d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
      _ = (Pz.card:ℝ)*(((shifts (A:ℤ)).erase 0).card:ℝ)*T := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ (X:ℝ)*(2*(A:ℝ))*T := by
        have hS : (((shifts (A:ℤ)).erase 0).card:ℝ)≤2*(A:ℝ) := by exact_mod_cast hshift
        exact mul_le_mul_of_nonneg_right (mul_le_mul hPcard hS (by positivity) (by positivity)) hT
      _ = _ := by dsimp [T,G,H,K]; ring
  have hcorr (b : ℤ) :
      (∑ N∈J,‖typeIIRow Pz (dyadic A) u N b‖^2)≤
        ∑ r∈Pz,∑ d∈shifts A,‖v b r d‖ := by
    let f (N:ℤ) := typeIIRow Pz (dyadic A) u N b
    have hD (a : ℤ) (ha : a∈dyadic A) (c : ℤ) (hc : c∈dyadic A) : a-c∈shifts A :=
      shifts_of_pair ha hc
    have he : ((∑ N∈J,‖f N‖^2:ℝ):ℂ) = ∑ r∈Pz,∑ d∈shifts A,v b r d := by
      simp_rw [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj]
      exact typeII_reindex Pz (dyadic A) J (shifts A) b u hD
    calc
      _ = ‖((∑ N∈J,‖f N‖^2:ℝ):ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ _ := by
        rw [he]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have htotal : (∑ b∈dyadic B,∑ N∈J,‖typeIIRow Pz (dyadic A) u N b‖^2)≤D+G+H := by
    calc
      _ ≤ ∑ b∈dyadic B,∑ r∈Pz,∑ d∈shifts A,‖v b r d‖ := Finset.sum_le_sum fun b _ => hcorr b
      _ = ∑ r∈Pz,∑ d∈shifts A,∑ b∈dyadic B,‖v b r d‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ = (∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,∑ b∈dyadic B,‖v b r d‖) +
          ∑ r∈Pz,∑ b∈dyadic B,‖v b r 0‖ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        exact (Finset.sum_erase_add _ _ hdiag0).symm
      _ ≤ _ := by linarith [add_le_add hOff hDiag]
  have hE : typeIIBlockEnergy P X A B α β χ ≤ βMass*(D+G+H) :=
    (typeII_cauchy J (dyadic B) β (fun N b => typeIIRow Pz (dyadic A) u N b)).trans
      (mul_le_mul_of_nonneg_left htotal (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hβK : βMass≤(B:ℝ)*K := by
    refine hβ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [K]
    nlinarith [sq_nonneg W]
  exact typeII_aggregate _ βMass D G H X A B δ M K C (by positivity) (by exact_mod_cast hA)
    (by exact_mod_cast hB) hδ hM (by dsimp [K]; positivity) hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hAB hE hβK le_rfl le_rfl le_rfl

end
end CubicDiagonalReduction


end BundleSourceTypeIIEnergyBound

section BundleSourceTypeIINatBridge
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

lemma map_nat_dyadic (A : ℕ) : (Finset.Ioc A (2*A)).map natToSigned = dyadic A := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hz
    exact (dyadic_nat_mem A n).mpr hn
  · intro hz
    have h := Finset.mem_Icc.mp hz
    have hpos : 0≤z := by omega
    have he : (z.toNat:ℤ)=z := by omega
    refine Finset.mem_map.mpr ⟨z.toNat,(dyadic_nat_mem A z.toNat).mp ?_,?_⟩
    · rwa [he]
    · exact he

lemma map_nat_target (X : ℕ) :
    (Finset.Icc (2*X) (4*X)).map natToSigned = Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hz
    have h := Finset.mem_Icc.mp hn
    change (n:ℤ)∈Finset.Icc (2*(X:ℤ)) (4*(X:ℤ))
    exact Finset.mem_Icc.mpr (by omega)
  · intro hz
    have h := Finset.mem_Icc.mp hz
    have he : (z.toNat:ℤ)=z := by omega
    exact Finset.mem_map.mpr ⟨z.toNat,Finset.mem_Icc.mpr (by omega),he⟩

lemma typeII_signed_sub_mem (P : Finset ℕ) (N q : ℕ)
    (hP : ∀ p∈P,0<p) :
    (N:ℤ)-(q:ℤ)∈P.map natToSigned ↔ q≤N ∧ N-q∈P := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_map.mp h
    change (p:ℤ)=(N:ℤ)-(q:ℤ) at he
    have hp' := hP p hp
    have hpn : p=N-q := by omega
    exact ⟨by omega,hpn ▸ hp⟩
  · intro h
    refine Finset.mem_map.mpr ⟨N-q,h.2,?_⟩
    change ((N-q:ℕ):ℤ)=(N:ℤ)-(q:ℤ)
    exact Int.ofNat_sub h.1

lemma typeII_signed_sub_mem_no_guard (P : Finset ℕ) (N q : ℕ)
    (hP : ∀ p∈P,0<p) :
    (N:ℤ)-(q:ℤ)∈P.map natToSigned ↔ N-q∈P := by
  rw [typeII_signed_sub_mem P N q hP]
  exact ⟨And.right, fun h => ⟨by have hp := hP (N-q) h; omega,h⟩⟩

/-- Nat-coordinate expression for the actual dyadic block. The subtracted
conductor is positive on P, so the natural subtraction needs no extra guard. -/
def typeIINatBlock (P : Finset ℕ) (X A B N : ℕ) (α β : ℕ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) : ℂ :=
  ∑ b∈Finset.Ioc B (2*B), β b * ∑ a∈Finset.Ioc A (2*A),
    if N-a*b∈P then
      if X<a*b ∧ a*b≤2*X then
        α a * χ (N-a*b) ((a*b:ℕ):ZMod (N-a*b)) * (((Real.log ((a*b:ℕ):ℝ))⁻¹:ℝ):ℂ)
      else 0
    else 0

theorem typeIIBlockEnergy_eq_nat (P : Finset ℕ) (X A B : ℕ) (α β : ℕ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (hP : ∀ p∈P,0<p) :
    typeIIBlockEnergy P X A B (fun a => α a.toNat) (fun b => β b.toNat) χ =
      ∑ N∈Finset.Icc (2*X) (4*X), ‖typeIINatBlock P X A B N α β χ‖^2 := by
  unfold typeIIBlockEnergy
  rw [←map_nat_target, Finset.sum_map]
  refine Finset.sum_congr rfl fun N hN => ?_
  unfold typeIINatBlock
  rw [←map_nat_dyadic B, Finset.sum_map]
  apply congrArg (fun z : ℂ => ‖z‖^2)
  refine Finset.sum_congr rfl fun b hb => ?_
  change (β b * typeIIRow (P.map natToSigned) (dyadic A)
    (typeIIAtom (X:ℤ) (fun a => α a.toNat) (toSignedChar χ) inverseIntLog) (N:ℤ) (b:ℤ)) = _
  congr 1
  rw [typeIIRow, ←map_nat_dyadic A,Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => ?_
  change (if (N:ℤ)-(a:ℤ)*(b:ℤ)∈P.map natToSigned then
    typeIIAtom (X:ℤ) (fun a => α a.toNat) (toSignedChar χ) inverseIntLog
      ((N:ℤ)-(a:ℤ)*(b:ℤ)) (a:ℤ) (b:ℤ) else 0) = _
  have hPN : (N:ℤ)-(a:ℤ)*(b:ℤ)∈P.map natToSigned ↔ N-a*b∈P := by
    simpa only [Int.natCast_mul] using typeII_signed_sub_mem_no_guard P N (a*b) hP
  by_cases hp : N-a*b∈P
  · have hsub : a*b≤N := by have := hP (N-a*b) hp; omega
    have he : (N:ℤ)-(a:ℤ)*(b:ℤ)=((N-a*b:ℕ):ℤ) := by
      rw [Int.ofNat_sub hsub,Int.natCast_mul]
    have hpz : ((N-a*b:ℕ):ℤ)∈P.map natToSigned := Finset.mem_map.mpr ⟨N-a*b,hp,rfl⟩
    rw [he]
    simp only [ite_eq_left hpz,ite_eq_left hp]
    by_cases hq : X<a*b∧a*b≤2*X
    · have hqz : (X:ℤ)<(a:ℤ)*(b:ℤ)∧(a:ℤ)*(b:ℤ)≤2*(X:ℤ) := by exact_mod_cast hq
      simp only [typeIIAtom,ite_eq_left hqz,ite_eq_left hq,toSignedChar,Int.toNat_natCast,
        inverseIntLog,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    · have hqz : ¬((X:ℤ)<(a:ℤ)*(b:ℤ)∧(a:ℤ)*(b:ℤ)≤2*(X:ℤ)) := by exact_mod_cast hq
      simp only [typeIIAtom,ite_eq_right hqz,ite_eq_right hq]
  · simp only [ite_eq_right (fun h => hp (hPN.mp h)),ite_eq_right hp]

end
end CubicDiagonalReduction


end BundleSourceTypeIINatBridge

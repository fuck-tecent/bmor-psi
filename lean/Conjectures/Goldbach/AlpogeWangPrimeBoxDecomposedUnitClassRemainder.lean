import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Expansion

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses
variable {k : ℕ}

lemma total {X Z l u q : ℕ} [NeZero q] {t C M : ℝ}
    (hC : 0 < C) (hs : shortBound C) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (W : Walls k) (score : (Fin (k+1) → ℝ) → ℝ)
    (hX : 2 ≤ X) (hq : q ≤ X) (hl : X ≤ 4*l) (hu : u ≤ X)
    (ht : 0 < t) (hz : (X:ℝ)^t ≤ Z) (hz' : 0 < Z) (hM : 0 ≤ M)
    (hscore : ∀ x ∈ ordered (k+1) t, |score x| ≤ M)
    (hconst : ∀ x ∈ ordered (k+1) t, ∀ y ∈ ordered (k+1) t, same (k+1) W x y → score x = score y) :
    ‖∑ n ∈ Ioc l u, χ (n:ZMod q) * (value (k+1) X Z score n:ℂ)‖ ≤
      (2*(1+2*C))*M*((W.card:ℝ)+1)*(X:ℝ)*(logs X)^(k+4)/Real.sqrt Z := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx' : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hx
  have hlx := Real.log_nonneg hx
  have hlogs := logs_ge (show 1 ≤ X by omega)
  have hll : 1 + Real.log (X:ℝ) ≤ logs X := by
    exact add_le_add_right (Real.log_le_log hx' (show (X:ℝ) ≤ 2*X by linarith)) _
  let D := (2*(W.card:ℝ)+1)*M*(1+2*C)*(logs X)^3
  have hD : 0 ≤ D := by unfold D; positivity
  have hstock : ∀ p ∈ stock k X Z, (∀ j, 1 ≤ p j ∧ p j ≤ X) ∧ Z*(∏ j, p j) ≤ X := by
    intro p hp
    obtain ⟨hpb, hpm⟩ := mem_filter.mp hp
    refine ⟨fun j => ?_, hpm⟩
    have hpr := mem_filter.mp (Fintype.mem_piFinset.mp hpb j)
    exact ⟨hpr.2.pos, (mem_Icc.mp hpr.1).2⟩
  have hm := BoxClassInputs.inputPrefixSquareRootBudget k X Z (stock k X Z) (by omega) hz' hstock
  rw [expand χ score hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlx]
  calc
    _ ≤ Real.log (X:ℝ) * ∑ p ∈ stock k X Z, D*Real.sqrt ((X:ℝ)/mult p) := by
      apply mul_le_mul_of_nonneg_left _ hlx
      apply norm_sum_le_of_le
      intro p hp
      exact slice_bound hC hs χ hχ hX hq hl hu ht hz hM hscore hconst (mem_filter.mp hp).1
    _ ≤ Real.log (X:ℝ) * (D * ((X:ℝ)/Real.sqrt Z * (1+Real.log (X:ℝ))^k)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hD) hlx
    _ ≤ logs X * ((2*((W.card:ℝ)+1)*M*(1+2*C)*(logs X)^3) *
        ((X:ℝ)/Real.sqrt Z * (logs X)^k)) := by
      unfold D
      have h1 : Real.log (X:ℝ) ≤ logs X := by linarith
      have h2 : 2*(W.card:ℝ)+1 ≤ 2*((W.card:ℝ)+1) := by linarith
      gcongr
    _ = _ := by rw [pow_add]; ring

end BoxClasses
end

open BoxClasses

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder : (by
  classical
  exact
    let ordered := fun (k : ℕ) (t : ℝ) =>
      {x : Fin k → ℝ | Monotone x ∧ (∀ i, t ≤ x i) ∧ (∑ i, x i)=1}
    let same := fun (k : ℕ) (W : Finset (Finset (Fin k) × ℚ)) (x y : Fin k → ℝ) =>
      ∀ wall ∈ W,
        (((∑ i ∈ wall.1, x i) < (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) < (wall.2 : ℝ))) ∧
        (((∑ i ∈ wall.1, x i) = (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) = (wall.2 : ℝ)))
    let scoreAt := fun (k X Z : ℕ) (score : (Fin k → ℝ) → ℝ) (n : ℕ) =>
      let primes := (Finset.Icc Z X).filter Nat.Prime
      let tuples : Finset (Fin k → ℕ) :=
        (Fintype.piFinset (fun _ : Fin k => primes)).filter
          (fun p => StrictMono p ∧ (∏ i, p i)=n)
      Real.log (X : ℝ) * ∑ p ∈ tuples, score (fun i => Real.log (p i : ℝ)/Real.log (n : ℝ))
    let zeroLine := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    zeroLine →
    ∀ (t : ℝ) (k : ℕ), 1/15 < t → t < 1/6 → 0 < k → (k : ℝ)*t ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ,
        ∀ (X l u : ℕ) (q : ℕ) [NeZero q] (r : (ZMod q)ˣ)
          (W : Finset (Finset (Fin k) × ℚ)) (score : (Fin k → ℝ) → ℝ) (M : ℝ),
          8 ≤ X → (X : ℝ)/4 ≤ (l : ℝ) → l ≤ u → u ≤ X →
          (q : ℝ) ≤ (X : ℝ)^(1/30 : ℝ) → 0 ≤ M →
          (∀ x ∈ ordered k t, |score x| ≤ M) →
          (∀ x ∈ ordered k t, ∀ y ∈ ordered k t, same k W x y → score x = score y) →
          let Z : ℕ := ⌈(2*(X : ℝ))^t⌉₊
          let V := scoreAt k X Z score
          |(∑ n ∈ (Finset.Ioc l u).filter (fun (n : ℕ) => (n : ZMod q)=(r : ZMod q)), V n) -
            (∑ n ∈ Finset.Ioc l u, V n)/(q.totient : ℝ)| ≤
            C*M*((W.card : ℝ)+1)*(X : ℝ)*(1+Real.log (2*(X : ℝ)))^B/Real.sqrt (Z : ℝ)) := by
  classical
  intro o s v zero h t m ht _ hk _
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨C, hC, hs⟩ := short_of_zero h
    refine ⟨2*(1+2*C), by positivity, k+4, ?_⟩
    intro X l u q _ r W score M hX hl _ hu hq hM hscore hconst Z V
    have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hx' : (0:ℝ) < X := by linarith
    have htp : 0 < t := by linarith
    have hz : (X:ℝ)^t ≤ Z :=
      (Real.rpow_le_rpow hx'.le (show (X:ℝ) ≤ 2*X by linarith) htp.le).trans (Nat.le_ceil _)
    have hqz : q < Z := by
      have ha : (q:ℝ) < (Z:ℝ) :=
        (hq.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx
          (show (1/30:ℝ) < t by linarith))).trans_le hz
      exact_mod_cast ha
    have hqx : q ≤ X := by
      have ha : (q:ℝ) ≤ X := hq.trans (Real.rpow_le_self_of_one_le hx.le (by norm_num))
      exact_mod_cast ha
    have hl' : X ≤ 4*l := by exact_mod_cast (show (X:ℝ) ≤ 4*l by linarith)
    have hlogs := logs_ge (show 1 ≤ X by omega)
    change |(∑ n ∈ (Finset.Ioc l u).filter (fun (n : ℕ) => (n : ZMod q)=(r : ZMod q)), V n) -
      (∑ n ∈ Finset.Ioc l u, V n)/(q.totient : ℝ)| ≤
      2*(1+2*C)*M*((W.card:ℝ)+1)*(X:ℝ)*(logs X)^(k+4)/Real.sqrt (Z:ℝ)
    refine project (by positivity) r (Finset.Ioc l u) V ?_ ?_
    · intro n hn
      exact vanish hqz hn score
    · intro χ hχ
      exact total hC hs χ hχ W score (by omega) hqx hl' hu htp hz (by omega) hM hscore hconst

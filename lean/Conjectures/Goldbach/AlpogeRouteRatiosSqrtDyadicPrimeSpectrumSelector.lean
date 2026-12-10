import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimeSpectrumSelector.Character
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicParityFamilyProjector

open DyadicSelector MeasureTheory Set


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimeSpectrumSelector : (by
  classical
  exact
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let parityKernel := fun (q : ℕ) [NeZero q] (n m : ℕ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q)*χ (n : ZMod q)*star (χ (m : ZMod q))
    let divisorTerm := fun (d s : ℕ) =>
      if d ∣ s then (d.totient : ℂ) else 0
    let coprimePart := fun (M n m : ℕ) =>
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ n*m), p^(M.factorization p)
    let indicator := fun (M lo hi n m : ℕ) =>
      if Odd n ∧ Odd m then
        let c := coprimePart M n m
        divisorTerm c (n+m)*
          (divisorTerm (2^hi) (n+m)-divisorTerm (2^(lo-1)) (n+m))
      else 0
    let conductors := fun (M lo hi : ℕ) =>
      ((2^hi*M).divisors).filter (fun q => 2^lo ∣ q)
    let F := fun (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (a : ℕ → ℂ) (θ : ℝ) =>
      ∑' n : ℕ, a n*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    ∀ (N M lo hi : ℕ), 0 < N → Odd M → 1 ≤ lo → lo ≤ hi →
      ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → Summable (fun n => ‖b n‖) →
        (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1,
          (1-|θ|)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
            (∑ q ∈ conductors M lo hi, if hq : q = 0 then (0 : ℂ) else
              letI : NeZero q := ⟨hq⟩
              ∑ χ ∈ prim q, χ (-1 : ZMod q)*F N q χ a θ*star (F N q χ b (-θ)))).re) =
        (∑' p : ℕ × ℕ, a p.1*star (b p.2)*indicator M lo hi p.1 p.2*
          ((Real.sinc (Real.pi*(((p.1 : ℝ)+(p.2 : ℝ))/(N : ℝ)-1))^2 : ℝ) : ℂ)).re) := by
  classical
  intro prim parityKernel divisorTerm coprimePart indicator conductors F N M lo hi _ hm hl hlh a b ha hb
  let coeff (q : ℕ) (p : ℕ × ℕ) : ℂ :=
    if hq : q=0 then 0 else
      letI : NeZero q := ⟨hq⟩
      ∑ χ ∈ prim q, scalar a b p*kernel χ p
  let block (q : ℕ) (θ : ℝ) : ℂ :=
    if hq : q=0 then 0 else
      letI : NeZero q := ⟨hq⟩
      ∑ χ ∈ prim q, χ (-1:ZMod q)*F N q χ a θ*star (F N q χ b (-θ))
  have hF (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℕ → ℂ) (θ : ℝ) :
      F N q χ u θ = line N χ u θ := by
    apply tsum_congr
    intro n
    simp [phase,div_eq_mul_inv,mul_assoc]
  have hq (q : ℕ) (θ : ℝ) :
      Summable (fun p => ‖coeff q p‖) ∧
      phase θ (-1)*block q θ = series (coeff q) (freq N) θ := by
    by_cases h : q=0
    · simp [coeff,block,h,series]
    · letI : NeZero q := ⟨h⟩
      have hh := finite_series (prim q) (fun χ p => scalar a b p*kernel χ p)
        (fun χ _ => abs_char χ a b ha hb) (freq N) θ
      simp only [coeff,block,dif_neg h,Finset.mul_sum,hF]
      exact ⟨hh.1,(Finset.sum_congr rfl (fun χ _ => char_series N χ a b ha hb θ)).trans hh.2.symm⟩
  let c := fun p : ℕ × ℕ => ∑ q ∈ conductors M lo hi, coeff q p
  have allc (θ : ℝ) := finite_series (conductors M lo hi) coeff
    (fun q _ => (hq q θ).1) (freq N) θ
  have hleft (θ : ℝ) :
      phase θ (-1)*(∑ q ∈ conductors M lo hi, block q θ) = series c (freq N) θ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun q _ => (hq q θ).2)).trans (allc θ).2.symm
  have val (p : ℕ × ℕ) : c p = scalar a b p * indicator M lo hi p.1 p.2 := by
    have pr := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicParityFamilyProjector
      M lo hi p.1 p.2 hm hl hlh
    change (∑ q ∈ conductors M lo hi,
      if hq : q=0 then (0:ℂ) else @parityKernel q ⟨hq⟩ p.1 p.2) = indicator M lo hi p.1 p.2 at pr
    rw [← pr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : q=0 <;> simp [coeff,h,parityKernel,kernel,Finset.mul_sum]
  have hcenter (θ : ℝ) : Complex.exp (-((2*Real.pi*θ:ℝ):ℂ)*Complex.I) = phase θ (-1) := by
    simp [phase]
  change (∫ θ : ℝ in Icc (-1:ℝ) 1, (1-|θ|)*(Complex.exp (-((2*Real.pi*θ:ℝ):ℂ)*Complex.I)*
    (∑ q ∈ conductors M lo hi, block q θ)).re) = _
  simp_rw [hcenter,hleft]
  rw [angular c (allc 0).1]
  simp only [val,scalar,freq]

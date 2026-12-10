import Mathlib
import Conjectures.QuadraticPrimes.RedASquarefreeMarkedPrimeDensity

private theorem squarefree_radicand_unique {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (f : QuadraticAlgebra ℚ (a:ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (b:ℚ) 0) : a=b := by
  let w : QuadraticAlgebra ℚ (a:ℚ) 0 := QuadraticAlgebra.omega
  let z := f w
  have hz : z*z = algebraMap ℚ _ (a:ℚ) := by
    change f w*f w=_
    rw [← map_mul,show w*w=algebraMap ℚ _ (a:ℚ) by simp [w,QuadraticAlgebra.omega_mul_omega_eq_algebraMap],f.commutes]
  have hzi : z.im ≠ 0 := by
    intro he
    have eq : z = algebraMap ℚ _ z.re := by ext <;> simp [he]
    have hw := f.injective (eq.trans (f.commutes z.re).symm)
    have hh := congrArg QuadraticAlgebra.im hw
    simpa [w,QuadraticAlgebra.omega] using hh
  have im := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_im,zero_mul,add_zero] at im
  have hr0 := (mul_eq_zero.mp (show z.re * z.im = 0 by linarith [mul_comm z.im z.re])).resolve_right hzi
  have re := congrArg QuadraticAlgebra.re hz
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,hr0,zero_mul,zero_add] at re
  have hab : IsSquare (((a*b : ℕ):ℚ)) := by
    refine ⟨(b:ℚ)*z.im,?_⟩
    push_cast
    rw [← re]
    ring
  obtain ⟨u,hu⟩ := Rat.isSquare_natCast_iff.mp hab
  have hu0 : u ≠ 0 := by rintro rfl; simp [ha.ne_zero,hb.ne_zero] at hu
  apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
  intro p
  have h := congrArg (fun n : ℕ => n.factorization p) hu
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero,Nat.factorization_mul hu0 hu0,Finsupp.add_apply] at h
  have := ha.natFactorization_le_one p
  have := hb.natFactorization_le_one p
  omega

theorem Conjectures.QuadraticPrimes.RedACommonMarkerCofactorFields : (by
  classical
  exact
    ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀, ∃ q : ℕ,
      q.Prime ∧ 2*X < q^5 ∧ q^4 < X ∧
      let W := (Finset.Ioc X (2*X)).filter (fun n => Even n ∧ Squarefree (n^2+1) ∧ q ∣ n^2+1)
      let u := fun n : ℕ => (n^2+1)/q
      c*Real.rpow (X : ℝ) (3/4 : ℝ)*Real.log (X : ℝ) ≤ (W.card : ℝ) ∧
      (∀ n ∈ W, 1<u n ∧ Squarefree (u n) ∧ ¬q ∣ u n) ∧
      (∀ n ∈ W, ∀ m ∈ W, n ≠ m →
        ¬ Nonempty (QuadraticAlgebra ℚ (u n : ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (u m : ℚ) 0)) ∧
      ∀ M : ℕ, 0<M → (∀ n ∈ W, ∀ p ∈ (u n).primeFactors, p ∣ M) →
        W.card ≤ 2^M.primeFactors.card - 1) := by
  classical
  obtain ⟨c,hc,X₀,h₀,density⟩ := Conjectures.QuadraticPrimes.RedASquarefreeMarkedPrimeDensity
  let D := 5*Real.log 4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨c/D,by positivity,X₀,h₀,?_⟩
  intro X hX
  have hX3 : 3 ≤ X := h₀.trans hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  let Y := (X:ℝ)^(1/4:ℝ)
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hY4 : Y^4 = (X:ℝ) := by
    rw [← Real.rpow_natCast Y 4,← Real.rpow_mul hx.le]; norm_num
  let Q := (Finset.Icc 0 ⌊Y⌋₊).filter (fun q : ℕ => q.Prime ∧ 2*X < q^5 ∧ q^4<X)
  let W := fun q => (Finset.Ioc X (2*X)).filter (fun n => Even n ∧ Squarefree (n^2+1) ∧ q ∣ n^2+1)
  let S := (Finset.Ioc X (2*X)).filter (fun n => Even n ∧ Squarefree (n^2+1) ∧
    ∃ q : ℕ, q.Prime ∧ 2*X < q^5 ∧ q^4 < X ∧ q ∣ n^2+1)
  have cover : S ⊆ Q.biUnion W := by
    intro n hn
    obtain ⟨hn,he,hs,q,hq,hlo,hhi,hd⟩ := Finset.mem_filter.mp hn
    have hqY : (q:ℝ) ≤ Y := le_of_pow_le_pow_left₀ (n:=4) (by decide) hY.le
      (by rw [hY4]; exact_mod_cast hhi.le)
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor hqY⟩,hq,hlo,hhi⟩,
      Finset.mem_filter.mpr ⟨hn,he,hs,hd⟩⟩
  have hd : c*(X:ℝ) ≤ (S.card:ℝ) := density X hX
  have non : Q.Nonempty := by
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast (mul_pos hc hx).trans_le hd)
    obtain ⟨q,hq,_⟩ := Finset.mem_biUnion.mp (cover hn)
    exact ⟨q,hq⟩
  have hQ : (Q.card:ℝ)*Real.log X ≤ D*Y := by
    calc
      _ = ∑ _q ∈ Q, Real.log X := by simp
      _ ≤ ∑ q ∈ Q, 5*Real.log q := by
        apply Finset.sum_le_sum
        intro q hq
        have h := (Finset.mem_filter.mp hq).2
        have hn : X ≤ q^5 := by omega
        have hlog := Real.log_le_log hx (show (X:ℝ) ≤ (q:ℝ)^5 by exact_mod_cast hn)
        simpa [Real.log_pow] using hlog
      _ = 5*∑ q ∈ Q, Real.log q := (Finset.mul_sum ..).symm
      _ ≤ 5*Chebyshev.theta Y := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Chebyshev.theta_eq_sum_Icc]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq; have h := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨h.1,h.2.1⟩
        · intro q hq _; exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le)
      _ ≤ D*Y := by dsimp [D]; linarith [Chebyshev.theta_le_log4_mul_x hY.le]
  have hpow : Y*(X:ℝ)^(3/4:ℝ) = X := by
    dsimp [Y]; rw [← Real.rpow_add hx]; norm_num
  obtain ⟨q,hq,rich⟩ : ∃ q ∈ Q, c/D*(X:ℝ)^(3/4:ℝ)*Real.log X ≤ ((W q).card:ℝ) := by
    by_contra! H
    have hcount : (S.card:ℝ) ≤ ∑ q ∈ Q, ((W q).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
    have hs := Finset.sum_lt_sum_of_nonempty non H
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    have hlim : (Q.card:ℝ)*(c/D*(X:ℝ)^(3/4:ℝ)*Real.log X) ≤ c*X := by
      calc
        _ = ((Q.card:ℝ)*Real.log X)*(c/D*(X:ℝ)^(3/4:ℝ)) := by ring
        _ ≤ (D*Y)*(c/D*(X:ℝ)^(3/4:ℝ)) := mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = c*(Y*(X:ℝ)^(3/4:ℝ)) := by field_simp
        _ = _ := by rw [hpow]
    exact (not_lt_of_ge (hlim.trans (hd.trans hcount))) hs
  obtain ⟨hp,hq5,hq4⟩ := (Finset.mem_filter.mp hq).2
  refine ⟨q,hp,hq5,hq4,rich,?_,?_,?_⟩
  · intro n hn
    obtain ⟨hi,_,hs,hdv⟩ := Finset.mem_filter.mp hn
    let u := (n^2+1)/q
    have hu : q*u=n^2+1 := Nat.mul_div_cancel' hdv
    have sf : Squarefree (q*u) := hu.symm ▸ hs
    have hc := Nat.coprime_of_squarefree_mul sf
    have hbig : 1 < u := by
      have hn := (Finset.mem_Ioc.mp hi).1
      have hqle : q ≤ q^4 := Nat.le_self_pow (by decide) _
      by_contra! HH
      have := Nat.mul_le_mul_left q HH
      nlinarith [Nat.le_self_pow (n:=2) (by decide) n]
    exact ⟨hbig,Squarefree.squarefree_of_dvd (dvd_mul_left u q) sf,(hp.coprime_iff_not_dvd.mp hc)⟩
  · intro n hn m hm hne ⟨f⟩
    have hsn := (Finset.mem_filter.mp hn).2.2
    have hsm := (Finset.mem_filter.mp hm).2.2
    have he := squarefree_radicand_unique
      (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hsn.2) hsn.1)
      (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hsm.2) hsm.1) f
    have h := congrArg (fun v : ℕ => q*v) he
    rw [Nat.mul_div_cancel' hsn.2,Nat.mul_div_cancel' hsm.2] at h
    apply hne
    nlinarith [sq_nonneg ((n:ℤ)-m)]
  · intro M hM all
    let u := fun n : ℕ => (n^2+1)/q
    apply le_trans (Finset.card_le_card_of_injOn (s:=W q) (t:=M.primeFactors.powerset.erase ∅)
      (fun n => (u n).primeFactors) ?_ ?_)
    · simp
    · intro n hn
      obtain ⟨hi,_,hs,hdv⟩ := Finset.mem_filter.mp hn
      have he : q * u n = n^2+1 := Nat.mul_div_cancel' hdv
      have hnX := (Finset.mem_Ioc.mp hi).1
      have hqle : q ≤ q^4 := Nat.le_self_pow (by decide) _
      have hu1 : 1 < u n := by
        by_contra! H; have := Nat.mul_le_mul_left q H; nlinarith [Nat.le_self_pow (n:=2) (by decide) n]
      have hpF : (u n).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hu1
      refine Finset.mem_erase.mpr ⟨hpF.ne_empty,Finset.mem_powerset.mpr fun p hp => ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,all n hn p hp,hM.ne'⟩
    · intro n hn m hm h
      obtain ⟨_,_,sn,dn⟩ := Finset.mem_filter.mp hn
      obtain ⟨_,_,sm,dm⟩ := Finset.mem_filter.mp hm
      have eqn := Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd dn) sn)
      have eqm := Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd dm) sm)
      change (u n).primeFactors = (u m).primeFactors at h
      have he : u n = u m := eqn.symm.trans (by rw [h]; exact eqm)
      have he' := congrArg (fun v : ℕ => q*v) he
      dsimp [u] at he'
      rw [Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dm] at he'
      nlinarith [sq_nonneg ((n:ℤ)-m)]

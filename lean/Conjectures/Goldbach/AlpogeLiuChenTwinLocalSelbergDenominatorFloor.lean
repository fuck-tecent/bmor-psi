import Mathlib

namespace SelbergDenominator

open scoped BigOperators

noncomputable def hyperbola (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun xy => xy.1*xy.2 ≤ D)

noncomputable def harmonicMass (D : ℕ) : ℝ :=
  ∑ xy ∈ hyperbola D, 1/((xy.1:ℝ)*(xy.2:ℝ))

private theorem logarithmic_steps (D J : ℕ) (hJ : 1 ≤ J) (hJD : J ≤ D) :
    ((Real.log (D:ℝ))^2 - (Real.log (D:ℝ) - Real.log (J:ℝ))^2)/2 ≤
      ∑ j ∈ Finset.Ico 1 J, (Real.log (D:ℝ) - Real.log (j:ℝ))/(j:ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    have hsplit : Finset.Ico 1 (J+1) = insert J (Finset.Ico 1 J) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hJ0 : (0:ℝ) < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
    have hincr : Real.log ((J+1:ℕ):ℝ) - Real.log (J:ℝ) ≤ 1/(J:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ((J:ℝ)+1)/(J:ℝ) by positivity)
      rw [Real.log_div (by positivity) hJ0.ne'] at h
      push_cast
      rw [add_div, div_self hJ0.ne'] at h
      linarith only [h]
    have hdiff : 0 ≤ Real.log (D:ℝ) - Real.log (J:ℝ) := by
      exact sub_nonneg.mpr (Real.log_le_log hJ0 (by exact_mod_cast (show J ≤ D by omega)))
    have hstep := mul_le_mul_of_nonneg_left hincr hdiff
    have hs := sq_nonneg (Real.log ((J+1:ℕ):ℝ) - Real.log (J:ℝ))
    have hprev := ih (by omega)
    have hval : (Real.log (D:ℝ)-Real.log (J:ℝ)) *
        (Real.log ((J+1:ℕ):ℝ)-Real.log (J:ℝ)) ≤
        (Real.log (D:ℝ)-Real.log (J:ℝ))/(J:ℝ) := by
      simpa only [div_eq_mul_inv, one_mul] using hstep
    have heq : ((Real.log (D:ℝ))^2 -
        (Real.log (D:ℝ)-Real.log ((J+1:ℕ):ℝ))^2)/2 =
        ((Real.log (D:ℝ))^2 - (Real.log (D:ℝ)-Real.log (J:ℝ))^2)/2 +
        (Real.log (D:ℝ)-Real.log (J:ℝ))*(Real.log ((J+1:ℕ):ℝ)-Real.log (J:ℝ)) -
        (Real.log ((J+1:ℕ):ℝ)-Real.log (J:ℝ))^2/2 := by ring
    rw [heq]
    linarith only [hval,hs,hprev]

theorem lower (D : ℕ) (hD : 1 ≤ D) : (Real.log (D:ℝ))^2/2 ≤ harmonicMass D := by
  let R := Finset.Icc 1 D
  have hrow (j : ℕ) (hj : j ∈ R) :
      (Real.log (D:ℝ) - Real.log (j:ℝ))/(j:ℝ) ≤
        ∑ k ∈ R, if j*k ≤ D then 1/((j:ℝ)*(k:ℝ)) else 0 := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    have hjpos : 0 < j := by omega
    have hjreal : (0:ℝ) < j := by exact_mod_cast hjpos
    have hDreal : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have he : (R.filter (fun k => j*k ≤ D)) = Finset.Icc 1 (D / j) := by
      ext k
      simp only [R, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1,_⟩,h2⟩
        exact ⟨h1,(Nat.le_div_iff_mul_le hjpos).2 (by simpa [mul_comm] using h2)⟩
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h1,h2.trans (Nat.div_le_self _ _)⟩,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hjpos).1 h2⟩
    have hfloor : ⌊(D:ℝ)/(j:ℝ)⌋₊ = D/j := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hH := log_le_harmonic_floor ((D:ℝ)/(j:ℝ)) (by positivity)
    rw [hfloor, Real.log_div hDreal.ne' hjreal.ne'] at hH
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hH
    rw [← Finset.sum_filter, he]
    have hv := mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr hjreal.le)
    rw [Finset.mul_sum] at hv
    simpa only [div_eq_mul_inv, mul_inv, one_mul, mul_one, mul_comm] using hv
  have hbound := logarithmic_steps D D hD le_rfl
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hbound
  calc
    _ ≤ ∑ j ∈ Finset.Ico 1 D, (Real.log (D:ℝ) - Real.log (j:ℝ))/(j:ℝ) := hbound
    _ ≤ ∑ j ∈ R, (Real.log (D:ℝ) - Real.log (j:ℝ))/(j:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩
      · intro j hj _
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
        have tj : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log tj (by exact_mod_cast hu))) tj.le
    _ ≤ ∑ j ∈ R, ∑ k ∈ R, if j*k ≤ D then 1/((j:ℝ)*(k:ℝ)) else 0 :=
      Finset.sum_le_sum hrow
    _ = _ := by
      simp only [harmonicMass, hyperbola, R, Finset.sum_filter, Finset.sum_product]

noncomputable def rootPart (n : ℕ) : ℕ := (exists_sq_mul_squarefree n).choose
noncomputable def freePart (n : ℕ) : ℕ := (exists_sq_mul_squarefree n).choose_spec.choose

theorem parts (n : ℕ) : rootPart n ^ 2 * freePart n = n ∧ Squarefree (freePart n) :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec

noncomputable def gWeight (p : ℕ) : ℝ := if p=2 then 1 else 2/((p:ℝ)-2)
noncomputable def sieveMass (D : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, ∏ p ∈ d.primeFactors, gWeight p

private theorem card_divisors_over_nat (d : ℕ) (hd : Squarefree d) :
    (d.divisors.card:ℝ)/(d:ℝ) ≤ ∏ p ∈ d.primeFactors, gWeight p := by
  have hn : d ≠ 0 := hd.ne_zero
  have hp (p : ℕ) (hpd : p ∈ d.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hpd
  have hcard : d.divisors.card = ∏ p ∈ d.primeFactors, (2:ℕ) := by
    rw [Nat.card_divisors hn]
    apply Finset.prod_congr rfl
    intro p hpd
    rw [Nat.factorization_eq_one_of_squarefree hd (hp p hpd) (Nat.dvd_of_mem_primeFactors hpd)]
  have hprod : d = ∏ p ∈ d.primeFactors, p := by
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hpd
        rw [Nat.factorization_eq_one_of_squarefree hd (hp p hpd) (Nat.dvd_of_mem_primeFactors hpd), pow_one]
  have heq : (d.divisors.card:ℝ)/(d:ℝ) = ∏ p ∈ d.primeFactors, 2/(p:ℝ) := by
    rw [hcard, Finset.prod_div_distrib, ← Nat.cast_prod, ← hprod]
    norm_cast
  rw [heq]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro p hpd
  have h := (hp p hpd).two_le
  by_cases hp2 : p=2
  · norm_num [hp2,gWeight]
  · have h3 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    simpa only [gWeight, ite_eq_right hp2] using
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (sub_pos.mpr h3)
        (by linarith : (p:ℝ)-2 ≤ p))

private noncomputable def slot (D : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.Icc 1 D
  ((Finset.Icc 1 D).filter Squarefree).sigma (fun d => d.divisors ×ˢ (R ×ˢ (R ×ˢ R)))

/-- Remove the common gcd, then split each coprime factor into its square
and squarefree parts. The gcd and the two square roots are kept as separate
coordinates so their total weight factors into three sums. -/
private noncomputable def pairSlot (xy : ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ :=
  let k := Nat.gcd xy.1 xy.2
  let x := xy.1/k
  let y := xy.2/k
  ⟨freePart x * freePart y, freePart x, k, rootPart x, rootPart y⟩

private def decode (t : Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (t.2.2.1 * t.2.2.2.1^2 * t.2.1, t.2.2.1 * t.2.2.2.2^2 * (t.1/t.2.1))

private theorem slot_decode (xy : ℕ × ℕ) : decode (pairSlot xy) = xy := by
  let k := Nat.gcd xy.1 xy.2
  let x := xy.1/k
  let y := xy.2/k
  have hx := (parts x).1
  have hy := (parts y).1
  have ha : 0 < freePart x := (parts x).2.ne_zero.bot_lt
  have hq : freePart x * freePart y / freePart x = freePart y := by
    exact Nat.mul_div_cancel_left _ ha
  have hu : k*x = xy.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : k*y = xy.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply Prod.ext
  · change k * rootPart x ^ 2 * freePart x = xy.1
    rw [mul_assoc,hx,hu]
  · change k * rootPart y ^ 2 * (freePart x * freePart y / freePart x) = xy.2
    rw [hq,mul_assoc,hy,hv]

private noncomputable def slotWeight (t : Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (1/(t.1:ℝ)) * ((1/(t.2.2.1:ℝ)^2) *
    ((1/(t.2.2.2.1:ℝ)^2) * (1/(t.2.2.2.2:ℝ)^2)))

private theorem pairSlot_mem {D : ℕ} {xy : ℕ × ℕ} (hxy : xy ∈ hyperbola D) :
    pairSlot xy ∈ slot D ∧ xy.1*xy.2 =
      ((pairSlot xy).1 * (pairSlot xy).2.2.1^2 *
        (pairSlot xy).2.2.2.1^2 * (pairSlot xy).2.2.2.2^2) := by
  obtain ⟨hR,hBD⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hP,hQ⟩ := Finset.mem_product.mp hR
  obtain ⟨hP₁,hP₂⟩ := Finset.mem_Icc.mp hP
  obtain ⟨hQ₁,hQ₂⟩ := Finset.mem_Icc.mp hQ
  let k := Nat.gcd xy.1 xy.2
  let x := xy.1/k
  let y := xy.2/k
  let u := rootPart x
  let v := rootPart y
  let a := freePart x
  let b := freePart y
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ (by omega)
  have hxycop : x.Coprime y := Nat.coprime_div_gcd_div_gcd hk
  have hxg : k*x = xy.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hyg : k*y = xy.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hxp : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hxg
    omega
  have hyp : 0 < y := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hyg
    omega
  have hx : u^2*a = x := (parts x).1
  have hy : v^2*b = y := (parts y).1
  have hu : 0 < u := by
    by_contra! hh
    have hh' : u = 0 := by omega
    rw [hh'] at hx
    simp at hx
    omega
  have hv : 0 < v := by
    by_contra! hh
    have hh' : v = 0 := by omega
    rw [hh'] at hy
    simp at hy
    omega
  have ha : Squarefree a := (parts x).2
  have hb : Squarefree b := (parts y).2
  have hcop : a.Coprime b := Nat.Coprime.of_dvd ⟨u^2, by rw [← hx,mul_comm]⟩
    ⟨v^2, by rw [← hy,mul_comm]⟩ hxycop
  have hsq : Squarefree (a*b) := (Nat.squarefree_mul hcop).2 ⟨ha,hb⟩
  have hfact : xy.1*xy.2 = a*b*k^2*u^2*v^2 := by
    rw [← hxg, ← hyg, ← hx, ← hy]
    ring
  have hpos : 0 < xy.1*xy.2 := by positivity
  have hab : a*b ≤ D := (Nat.le_of_dvd hpos ⟨k^2*u^2*v^2, by rw [hfact]; ring⟩).trans hBD
  have huD : u ≤ D := (Nat.le_of_dvd hpos ⟨a*b*k^2*u*v^2, by rw [hfact]; ring⟩).trans hBD
  have hvD : v ≤ D := (Nat.le_of_dvd hpos ⟨a*b*k^2*u^2*v, by rw [hfact]; ring⟩).trans hBD
  have hkD : k ≤ D := (Nat.le_of_dvd (show 0 < xy.1 by omega) (Nat.gcd_dvd_left _ _)).trans hP₂
  refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hsq.ne_zero.bot_lt,hab⟩,hsq⟩,
    Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a b,hsq.ne_zero⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hkD⟩,Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu,huD⟩,Finset.mem_Icc.mpr ⟨hv,hvD⟩⟩⟩⟩⟩,hfact⟩

theorem upper (D : ℕ) : harmonicMass D ≤ 5*sieveMass D := by
  let R := Finset.Icc 1 D
  let Z : ℝ := ∑ u ∈ R, 1/(u:ℝ)^2
  have hZ₀ : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => by positivity)
  have hZ : Z ≤ 17/10 := by
    have hsum := hasSum_zeta_two.summable.sum_le_tsum (s := R) (fun u _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hsum
    exact hsum.trans (by nlinarith [sq_nonneg Real.pi, Real.pi_pos, Real.pi_lt_d2])
  have hZ3 : Z^3 ≤ 5 := (pow_le_pow_left₀ hZ₀ hZ 3).trans (by norm_num)
  have hS : (∑ d ∈ R.filter Squarefree, (d.divisors.card:ℝ)/(d:ℝ)) ≤ sieveMass D :=
    Finset.sum_le_sum (fun d hd => card_divisors_over_nat d (Finset.mem_filter.mp hd).2)
  have hS₀ : 0 ≤ ∑ d ∈ R.filter Squarefree, (d.divisors.card:ℝ)/(d:ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hm : harmonicMass D ≤ ∑ t ∈ slot D, slotWeight t := by
    unfold harmonicMass
    apply Finset.sum_le_sum_of_injOn pairSlot
    · intro x _ y _ h
      exact (slot_decode x).symm.trans ((congrArg decode h).trans (slot_decode y))
    · intro t ht
      obtain ⟨xy,hxy,rfl⟩ := Finset.mem_image.mp ht
      exact (pairSlot_mem hxy).1
    · intro xy hxy
      have hm := (pairSlot_mem hxy).2
      have he := congrArg (fun n : ℕ => (n:ℝ)) hm
      push_cast at he
      unfold slotWeight
      rw [he]
      simp only [one_div,mul_inv]
      apply le_of_eq
      ring
    · intro t _ _
      unfold slotWeight
      positivity
  calc
    harmonicMass D ≤ ∑ t ∈ slot D, slotWeight t := hm
    _ = (∑ d ∈ R.filter Squarefree, (d.divisors.card:ℝ)/(d:ℝ))*Z^3 := by
      simp only [slot, Finset.sum_sigma, slotWeight, Finset.sum_product]
      simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      change (∑ d ∈ R.filter Squarefree, (1/(d:ℝ))*((d.divisors.card:ℝ)*
        ∑ i ∈ R, (1/(i:ℝ)^2)*(∑ j ∈ R, (1/(j:ℝ)^2)*Z))) = _
      have h₁ : (∑ j ∈ R, (1/(j:ℝ)^2)*Z) = Z*Z := by rw [Finset.sum_mul]
      have h₂ : (∑ i ∈ R, (1/(i:ℝ)^2)*(Z*Z)) = Z*(Z*Z) :=
        (Finset.sum_mul R (fun i => (1:ℝ)/(i:ℝ)^2) (Z*Z)).symm
      simp_rw [h₁,h₂]
      conv_rhs => rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ (∑ d ∈ R.filter Squarefree, (d.divisors.card:ℝ)/(d:ℝ))*5 :=
      mul_le_mul_of_nonneg_left hZ3 hS₀
    _ ≤ _ := by
      rw [mul_comm _ (5:ℝ)]
      exact mul_le_mul_of_nonneg_left hS (by norm_num)

end SelbergDenominator

theorem Conjectures.Goldbach.AlpogeLiuChenTwinLocalSelbergDenominatorFloor : (by
  classical
  exact
    let g := fun p : ℕ => if p=2 then (1 : ℝ) else 2/((p : ℝ)-2)
    ∀ D : ℕ, 2 ≤ D →
      (Real.log (D : ℝ))^2/10 ≤
        ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, ∏ p ∈ d.primeFactors, g p) := by

  classical
  dsimp only
  intro D hD
  change (Real.log (D:ℝ))^2/10 ≤ SelbergDenominator.sieveMass D
  linarith only [SelbergDenominator.lower D (by omega), SelbergDenominator.upper D]

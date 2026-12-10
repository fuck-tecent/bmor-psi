import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Selberg

namespace IwaniecShift.Selberg
open Finset OAI.Problem337 Filter
noncomputable section

private theorem affineRoots {a d : ℕ} (hd : Squarefree d) :
    cofRootCount 1 (2*a) d = goldbachSieveRootCount (2*a) d := by
  rw [cofRootCount_squarefree _ _ _ hd,goldbachSieveRootCount_squarefree _ _ hd]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  let : NeZero p := ⟨hpp.ne_zero⟩
  by_cases h : p ∣ 2*a
  · rw [ite_eq_left h]; exact cofRootCount_prime_of_dvd _ _ _ hpp h hpp.not_dvd_one
  · rw [ite_eq_right h,cofRootCount_eq_goldbach _ _ _ (hpp.coprime_iff_not_dvd.mpr h).symm,
        goldbachSieveRootCount_prime _ _ hpp,ite_eq_right hpp.not_dvd_one]

private theorem affineDiscrepancy (a Y d : ℕ) [NeZero d] (hd : Squarefree d) :
    |(((Icc 1 Y).filter (fun s => d ∣ s*(2*a*s+1))).card : ℝ) -
        goldbachSieveDensity (2*a) d * (Y:ℝ)| ≤ goldbachSieveRootCount (2*a) d := by
  classical
  let P (x : ZMod d) := x*((2*a:ℕ)*x+1)=0
  have hset : (Icc 1 Y).filter (fun s => d ∣ s*(2*a*s+1)) =
      (Ico 1 (1+Y)).filter (fun s : ℕ => P s) := by
    ext s
    simp only [mem_filter,mem_Icc,mem_Ico]
    apply and_congr
    · omega
    · rw [← ZMod.natCast_eq_zero_iff]; simp [P]
  have hcard : (univ.filter P).card = cofRootCount 1 (2*a) d := by
    rw [cofRootCount_eq_filter_card]
    apply Finset.card_bij' (fun x _ => -x) (fun x _ => -x)
    · intros; simp
    · intros; simp
    · intro x hx
      have hp := (mem_filter.mp hx).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change x * (((2*a:ℕ):ZMod d)*x+1)=0 at hp
      push_cast at hp ⊢
      linear_combination hp
    · intro x hx
      have hp := (mem_filter.mp hx).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change -(x:ZMod d)*(((2*a:ℕ):ZMod d)*(-x)+1)=0
      push_cast at hp ⊢
      linear_combination hp
  have hh := zmod_predicate_Ico_discrepancy d P 1 Y
  rw [hcard,affineRoots hd] at hh
  rw [hset]
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc,mul_comm] using hh

def affineSieve (Y r P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := (Finset.Icc 1 Y).image (fun s => s * (2*r*s + 1))
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := PrimePairSieve.fiberWeight (Finset.Icc 1 Y) (fun s => s * (2*r*s + 1))
  weights_nonneg := fun n => PrimePairSieve.fiberWeight_nonneg _ _ n
  totalMass := (Y : ℝ)
  nu := goldbachSieveDensity (2*r)
  nu_mult := goldbachSieveDensity_isMultiplicative (2*r)
  nu_pos_of_prime := fun p hp _ => goldbachSieveDensity_prime_pos (2*r) p hp
  nu_lt_one_of_prime := fun p hp _ =>
    goldbachSieveDensity_prime_lt_one (2*r) p hp (fun _ => ⟨r, rfl⟩)

theorem affineSieve_totalMass (Y r P : ℕ) (hP : Squarefree P) :
    (affineSieve Y r P hP).totalMass = (Y : ℝ) := rfl

theorem affineSieve_multSum (Y r P : ℕ) (hP : Squarefree P) (d : ℕ) :
    (affineSieve Y r P hP).multSum d =
      ((((Finset.Icc 1 Y).filter (fun s => d ∣ s * (2*r*s + 1))).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => d ∣ y)

theorem affineSieve_siftedSum (Y r P : ℕ) (hP : Squarefree P) :
    (affineSieve Y r P hP).siftedSum =
      ((((Finset.Icc 1 Y).filter
        (fun s => P.Coprime (s * (2*r*s + 1)))).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => P.Coprime y)

theorem affineSieve_rem (Y r P : ℕ) (hP : Squarefree P) (d : ℕ) :
    (affineSieve Y r P hP).rem d =
      ((((Finset.Icc 1 Y).filter (fun s => d ∣ s * (2*r*s + 1))).card : ℕ) : ℝ) -
        goldbachSieveDensity (2*r) d * (Y : ℝ) := by
  rw [BoundingSieve.rem, affineSieve_multSum]
  rfl

theorem cof_normalizer (Y r P z : ℕ) (hP : Squarefree P) :
    SelbergOptimal.normalizer (affineSieve Y r P hP) z =
      GoldbachSelberg.denominator (2*r) P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem cof_denominator_pos (Y r P : ℕ) (hP : Squarefree P) {z : ℕ} (hz : 1 ≤ z) :
    0 < GoldbachSelberg.denominator (2*r) P z := by
  rw [← cof_normalizer Y r P z hP]
  exact SelbergOptimal.normalizer_pos _ hz

theorem cof_rem_bound (Y r P d : ℕ) 
    (hP : Squarefree P) (hd : Squarefree d) [NeZero d] :
    |(affineSieve Y r P hP).rem d| ≤ goldbachSieveRootCount (2*r) d := by
  rw [affineSieve_rem]
  exact affineDiscrepancy r Y d hd

theorem cof_rem_lcm_bound (Y r P : ℕ) 
    (hP : Squarefree P) (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(affineSieve Y r P hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have hsq : Squarefree (Nat.lcm a b) :=
    hP.squarefree_of_dvd (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
  have ha2 := goldbachSieveRootCount_le_two_pow (2*r) a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow (2*r) b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (goldbachSieveRootCount (2*r) (Nat.lcm a b) : ℝ) :=
      cof_rem_bound Y r P _ hP hsq
    _ ≤ (goldbachSieveRootCount (2*r) a : ℝ) * goldbachSieveRootCount (2*r) b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le (2*r) a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

theorem cof_card_le_sifted (Y r P : ℕ) 
    (hP : Squarefree P) {z : ℕ} (hz : 1 ≤ z) :
    ((((Finset.Icc 1 Y).filter
        (fun s => P.Coprime (s * (2*r*s + 1)))).card : ℕ) : ℝ) ≤
      (Y:ℝ) / GoldbachSelberg.denominator (2*r) P z +
        (z:ℝ)^2 * (1 + Real.log z)^4 := by
  have he := SelbergOptimal.siftedSum_le_log_error (affineSieve Y r P hP) hz
    (fun a ha b hb => cof_rem_lcm_bound Y r P hP a ha b hb)
  rw [affineSieve_siftedSum, affineSieve_totalMass, cof_normalizer Y r P z hP] at he
  exact he

def affinePrimeSet (Y a : ℕ) := (Icc 1 Y).filter (fun r => r.Prime ∧ (2*a*r+1).Prime)

/-- A two-dimensional upper sieve, uniform in the slope of the second form. -/
theorem affine_prime_bound : ∀ᶠ Y : ℕ in atTop, ∀ a : ℕ, 0 < a →
    (affinePrimeSet Y a).card * (Real.log Y)^2 ≤
      4114 * CentralSelberg.singular (2*a) * Y := by
  filter_upwards [CentralSelberg.scales2,eventually_ge_atTop (3:ℕ)] with Y hY h3
  intro a ha
  obtain ⟨y,hy2,_,hlog,herror⟩ := hY
  let P := primorial y
  let D := GoldbachSelberg.denominator (2*a) P (y^8)
  let A := affinePrimeSet Y a
  let S := (Icc 1 Y).filter fun s => P.Coprime (s*(2*a*s+1))
  have hsub : A ⊆ Icc 1 y ∪ S := by
    intro s hs
    obtain ⟨hsI,hsp,hsp'⟩ := mem_filter.mp hs
    by_cases hsy : s ≤ y
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hsI).1,hsy⟩)
    · have big (p : ℕ) (hp : p.Prime) (hy : y<p) : P.Coprime p := by
        apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,primorial_ne_zero y⟩
        change p ∈ (primorial y).primeFactors at hm
        rw [primeFactors_primorial] at hm
        exact hy.not_ge (Nat.mem_primesLE.mp hm).1
      have hle : s ≤ (2*a)*s := Nat.le_mul_of_pos_left _ (by omega)
      exact mem_union_right _ (mem_filter.mpr ⟨hsI,(big s hsp (by omega)).mul_right
        (big _ hsp' (by omega))⟩)
  have hcar : (A.card:ℝ) ≤ y + (S.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp))
  have hz : 1≤y^8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := cof_denominator_pos Y a P (squarefree_primorial y) hz
  have hsing := CentralSelberg.singular_one_le (2*a)
  have hlogpos : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hs := pow_le_pow_left₀ hlogpos hlog 2
  have he := CentralSelberg.euler_mass (2*a) y ⟨a,rfl⟩ (by omega)
  have hc := CentralSelberg.retained (2*a) y ⟨a,rfl⟩ hy2
  change _ ≤ 2*CentralSelberg.singular (2*a)*CentralSelberg.mass (2*a) y at he
  change CentralSelberg.mass (2*a) y ≤ 2*D at hc
  have hden : (Real.log Y)^2 ≤ 4096*CentralSelberg.singular (2*a)*D := by
    nlinarith only [hs,he,mul_le_mul_of_nonneg_left hc (a := CentralSelberg.singular (2*a)) (by linarith)]
  have hfirst : ((Y:ℝ)/D)*(Real.log Y)^2 ≤ 4096*CentralSelberg.singular (2*a)*Y := by
    calc _ ≤ (Y/D)*(4096*CentralSelberg.singular (2*a)*D) := by gcongr
         _ = _ := by field_simp
  have hcount := cof_card_le_sifted Y a P (squarefree_primorial y) hz
  change (S.card:ℝ) ≤ (Y:ℝ)/D + _ at hcount
  change (A.card:ℝ) * _ ≤ _
  have hmass := mul_le_mul_of_nonneg_right (hcar.trans (add_le_add_right hcount (y:ℝ))) (sq_nonneg (Real.log Y))
  have hsave := mul_le_mul_of_nonneg_right hsing (Nat.cast_nonneg (α := ℝ) Y)
  nlinarith only [hmass,hfirst,herror,hsave,mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log Y))]

end
end IwaniecShift.Selberg

import Mathlib
import Conjectures.Goldbach.PythagoreanShiftCubicMass.PointSieve
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergDensity

/-!
Adapted from the Apache-2.0 licensed Goldbach Proofs repository,
Conjectures.Goldbach.PythagoreanShiftCubicMass.PointSieve,
which in turn adapts KcShiftThm115RTupleAverage (SelbergResidues and
TupleSelberg, b7a38dcd7963b0841cdf18d5c0752a1ca729963d).
Here both the leading and constant coefficients are allowed to vary
independently. Primes where a leading coefficient or determinant vanishes
are excluded from the sieve.
-/
open Finset KcShiftTuple

namespace QuadEnergy

def lin {R : Type*} [CommRing R] (a b : Fin 2 → ℤ) (x : R) : R :=
  ∏ i, ((a i : R) * x + (b i : R))

noncomputable def sieveRootCount (a b : Fin 2 → ℤ) (d : ℕ) : ℕ :=
  Nat.card {x : ZMod d // lin a b x = 0}

private theorem root_set_card {d : ℕ} [NeZero d] (a b : Fin 2 → ℤ) :
    (univ.filter (fun x : ZMod d => lin a b x = 0)).card = sieveRootCount a b d := by
  classical
  simp [sieveRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem map_sieve (a b : Fin 2 → ℤ) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (lin a b x) = lin a b (f x) := by simp [lin]

private theorem sieve_count_mul {m n : ℕ} (a b : Fin 2 → ℤ) (h : m.Coprime n) :
    sieveRootCount a b (m*n) = sieveRootCount a b m * sieveRootCount a b n := by
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m*n)) : e (lin a b x) = lin a b (e x) := by
    simp [lin]
  have hfst (x : ZMod m × ZMod n) : (lin a b x).1 = lin a b x.1 := by
    exact map_sieve a b (RingHom.fst (ZMod m) (ZMod n)) x
  have hsnd (x : ZMod m × ZMod n) : (lin a b x).2 = lin a b x.2 := by
    exact map_sieve a b (RingHom.snd (ZMod m) (ZMod n)) x
  let rep : {x : ZMod (m*n) // lin a b x = 0} ≃
      {x : ZMod m // lin a b x = 0} × {x : ZMod n // lin a b x = 0} :=
    (Equiv.subtypeEquiv e.toEquiv (fun x => by
      change lin a b x = 0 ↔ lin a b (e x).1 = 0 ∧ lin a b (e x).2 = 0
      rw [← e.injective.eq_iff, map_zero, he, Prod.ext_iff, hfst, hsnd]; rfl)).trans
      Equiv.subtypeProdEquivProd
  exact (Nat.card_congr rep).trans (Nat.card_prod _ _)

theorem sieve_count_prime {p : ℕ} (a b : Fin 2 → ℤ) (hp : p.Prime)
    (ha : ∀ i, ¬ (p:ℤ) ∣ a i)
    (hab : ∀ i j, i ≠ j → ¬ (p:ℤ) ∣ a i * b j - a j * b i) :
    sieveRootCount a b p = 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn (i : Fin 2) : (a i : ZMod p) ≠ 0 :=
    fun hi => ha i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi)
  let f (i : Fin 2) : ZMod p := -(b i : ZMod p) / (a i : ZMod p)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    apply hab i j hij
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h := (div_eq_div_iff (hn i) (hn j)).mp he
    linear_combination h
  have hset : univ.filter (fun x : ZMod p => lin a b x = 0) = univ.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, lin, Finset.prod_eq_zero_iff,
      mem_image]
    apply exists_congr
    intro i
    unfold f
    rw [div_eq_iff (hn i), mul_comm, eq_comm (a := -(b i : ZMod p)), eq_neg_iff_add_eq_zero]
  rw [← root_set_card, hset, card_image_of_injective _ hinj]
  simp

theorem sieve_count_squarefree {d : ℕ} (a b : Fin 2 → ℤ) (hd : Squarefree d) :
    sieveRootCount a b d = ∏ p ∈ d.primeFactors, sieveRootCount a b p := by
  have h (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      sieveRootCount a b (∏ p ∈ s, p) = ∏ p ∈ s, sieveRootCount a b p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      rw [← root_set_card]
      rw [filter_true_of_mem (fun x _ => Subsingleton.elim _ _)]
      simp
    | @insert p s hps ih =>
      have hpr := hs p (mem_insert_self p s)
      have hrest := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
      have hcop := Nat.Coprime.prod_right (fun q (hq : q ∈ s) =>
        (Nat.coprime_primes hpr (hrest q hq)).mpr (fun h => hps (h ▸ hq)))
      rw [prod_insert hps,prod_insert hps,sieve_count_mul a b hcop,ih hrest]
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    h d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

/-- Count roots on the whole interval using the Chinese remainder theorem. -/
theorem pair_interval_remainder {d : ℕ} [NeZero d] (a b : Fin 2 → ℤ) (l X : ℕ) :
    |(((Ico l (l+X)).filter (fun n : ℕ => d ∣ (lin a b (n : ℤ)).natAbs)).card : ℝ) -
      (X : ℝ) * sieveRootCount a b d / d| ≤ sieveRootCount a b d := by
  classical
  have hd (n : ℕ) : d ∣ (lin a b (n : ℤ)).natAbs ↔ lin a b (n : ZMod d) = 0 := by
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [lin]
  have h := OAI.Problem337.zmod_predicate_Ico_discrepancy d (fun x : ZMod d => lin a b x = 0) l X
  rw [root_set_card a b] at h
  simpa only [hd] using h

open BuchstabSwitching OAI.Problem337

/-- A Selberg upper sieve on the actual integer cofactors, valid for any
set of good primes. The elementary progression errors cost at most ξ^8. -/
theorem pair_sieve (a b : Fin 2 → ℤ) (l X : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧
      (∀ i, ¬ (p:ℤ) ∣ a i) ∧ (∀ i j, i ≠ j → ¬ (p:ℤ) ∣ a i * b j - a j * b i))
    {ξ : ℕ} (hξ : 1 < ξ) (hm : 2 * ∑ p ∈ P, ((2 : ℝ)/p) * Real.log p ≤ Real.log ξ) :
    (((Ico l (l+X)).filter fun n : ℕ => ∀ p ∈ P, ¬p ∣ (lin a b (n : ℤ)).natAbs).card : ℝ) ≤
      2 * X * (∏ p ∈ P, (1-(2 : ℝ)/p)) + (ξ : ℝ)^8 := by
  classical
  let V := Ico l (l+X)
  let f := fun n : ℕ => (lin a b (n : ℤ)).natAbs
  let I := V.image f
  let W := PrimePairSieve.fiberWeight V f
  let g := fun p : ℕ => (2 : ℝ)/p
  have hpr (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  have hg (p : ℕ) (hp : p ∈ P) : 0 < g p ∧ g p < 1 := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hpr _ hp).pos
    exact ⟨div_pos (by positivity) hpos,(div_lt_one hpos).mpr (by exact_mod_cast (hP _ hp).2.1)⟩
  have hmass : sieveMass I W = X := by
    have h := PrimePairSieve.sum_fiberWeight_indicator V f (fun _ => True)
    simpa [sieveMass,I,W,V] using h
  have hc : sieveCount I W P = ((V.filter (fun n => ∀ p ∈ P, ¬p ∣ f n)).card : ℝ) := by
    simpa only [sieveCount,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f
      (fun n => ∀ p ∈ P, ¬p ∣ n)
  have hS := selberg_optimal_upper_bound I P W g ξ hpr hg
    (fun n _ => PrimePairSieve.fiberWeight_nonneg _ _ n) hξ.le
  rw [hmass,hc] at hS
  have hden := selberg_normalizer_lower hpr g hg hξ hm
  let Z := ∏ p ∈ P, (1-g p)
  have hZ : 0 < Z := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  rw [prod_inv_distrib] at hden
  change Z⁻¹ ≤ 2 * selbergJ g P ξ at hden
  have hj : 0 < selbergJ g P ξ := zero_lt_one.trans_le (selbergJ_pos hpr hg hξ.le)
  have hmain : (X : ℝ) / selbergJ g P ξ ≤ 2*X*Z := by
    have h := (inv_le_iff_one_le_mul₀ hZ).mp hden
    rw [div_le_iff₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X)]
  have hrem (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : |sieveRem I W (gProd g) d| ≤ d := by
    have ds := squarefree_of_mem_D_xi hpr hd
    have : NeZero d := ⟨ds.ne_zero⟩
    have hs := primeFactors_subset_of_mem_D_xi hpr hd
    have heq : gProd g d = (sieveRootCount a b d : ℝ) / d := by
      rw [sieve_count_squarefree a b ds,Nat.cast_prod]
      unfold gProd
      rw [show (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ds],
        ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [sieve_count_prime a b (hpr p (hs hp)) (hP p (hs hp)).2.2.1 (hP p (hs hp)).2.2.2]
      norm_num [g]
    have hdv : sieveDivMass I W d = ((V.filter (fun n => d ∣ f n)).card : ℝ) := by
      simpa only [sieveDivMass,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f (fun n => d ∣ n)
    rw [sieveRem,hmass,hdv,heq]
    have hb := pair_interval_remainder (d := d) a b l X
    have hn : sieveRootCount a b d ≤ d := by
      dsimp [sieveRootCount]
      exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_zmod _)
    convert hb.trans (by exact_mod_cast hn : (sieveRootCount a b d : ℝ) ≤ d) using 2
    ring
  have hweight (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : (3 : ℝ)^d.primeFactors.card ≤ (d : ℝ)^2 := by
    have hs := squarefree_of_mem_D_xi hpr hd
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    push_cast
    rw [← prod_pow]
    calc (3 : ℝ)^d.primeFactors.card = ∏ _p ∈ d.primeFactors, (3 : ℝ) := (prod_const _).symm
         _ ≤ _ := prod_le_prod₀ (by intros; positivity) (fun p h => by
                    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
                    nlinarith)
  have hsub : D_xi P (ξ^2) ⊆ Icc 1 (ξ^2) := fun d hd => mem_Icc.mpr
    ⟨pos_of_mem_D_xi hpr hd, (mem_D_xi_iff P _ d).mp hd |>.2⟩
  have herr : (∑ d ∈ D_xi P (ξ^2), (3 : ℝ)^d.primeFactors.card * |sieveRem I W (gProd g) d|) ≤ (ξ : ℝ)^8 := calc
    _ ≤ ∑ _d ∈ D_xi P (ξ^2), ((ξ : ℝ)^2)^3 := by
      apply sum_le_sum
      intro d hd
      have hb : (d : ℝ) ≤ (ξ : ℝ)^2 := by exact_mod_cast (mem_Icc.mp (hsub hd)).2
      calc _ ≤ (d : ℝ)^2 * d := mul_le_mul (hweight d hd) (hrem d hd) (abs_nonneg _) (by positivity)
           _ = (d : ℝ)^3 := by ring
           _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ ((ξ : ℝ)^2)*(((ξ : ℝ)^2)^3) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc' := card_le_card hsub
      simpa using (show ((D_xi P (ξ^2)).card : ℝ) ≤ ((Icc 1 (ξ^2)).card : ℝ) by exact_mod_cast hc')
    _ = _ := by ring
  exact hS.trans (add_le_add hmain herr)

end QuadEnergy
namespace QuadEnergy
open Filter Real

theorem card_factors : ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, D ≠ 0 → D ≤ ((2*N)^3)^30 →
    (D.primeFactors.card : ℝ) ≤ (Real.log (N:ℝ))^2 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 250), eventually_gt_atTop 0]
    with N hL hN
  intro D hD hB
  have h : 2 ^ D.primeFactors.card ≤ ((2*N)^3)^30 := by
    calc
      _ = ∏ _ ∈ D.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ D.primeFactors, p :=
        Finset.prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.prod_primeFactors_dvd D)
      _ ≤ _ := hB
  have h' : (2 : ℝ) ^ D.primeFactors.card ≤ ((2*(N:ℝ))^3)^30 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)] at hl
  norm_num at hl
  change 250 ≤ Real.log (N : ℝ) at hL
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) D.primeFactors.card),
    Real.log_two_lt_d9, sq_nonneg (Real.log (N : ℝ) - 250)]

end QuadEnergy
namespace QuadEnergy
open Filter Real

private theorem qe_log_small (s : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^s ≤ c * X^ε := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (s : ℝ) hε).bound hc,
    eventually_ge_atTop (1 : ℝ)] with X h hx
  simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) s),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) ε)] using h

theorem scales (C : ℝ) (hc : 0 < C) : ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N:ℝ)
    let w := L^2
    ∃ z : ℝ, ∃ ξ : ℕ, 5 ≤ w ∧ w ≤ z ∧ 1 < ξ ∧
      10*(Real.log z+Real.log 4+4) ≤ Real.log ξ ∧
      (∀ X : ℕ, (2*X*(C*(Real.log w / Real.log z)^2)+(ξ:ℝ)^8+2*(z+1))*
        (16*L) ≤ (X:ℝ) + (N:ℝ)^(1/4:ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (4 : ℝ)),
    hnat.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (6400*(Real.log 4+4)+3))),
    hnat.eventually (qe_log_small 2 (by norm_num : (0:ℝ)<1/1600) (by norm_num : (0:ℝ)<1)),
    hnat.eventually (qe_log_small 1 (by norm_num : (0:ℝ)<1/8) (by norm_num : (0:ℝ)<1/80)),
    hnat.eventually (Real.tendsto_log_atTop.eventually
      (qe_log_small 2 (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<1/(32*C*3200^2)))),
    hnat.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/128)).eventually (eventually_ge_atTop 2))]
    with N hQ hL hwz hpow hlogpow2 hx
  let Q := (N : ℝ)
  let L := Real.log Q
  let w := L^2
  let z := Q^(1/1600:ℝ)
  let ξ := ⌊Q^(1/64:ℝ)⌋₊
  change 4 ≤ Q at hQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hl4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  change 6400*(Real.log 4+4)+3 ≤ L at hL
  have hL2 : 3 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hprod : Q^(1/128:ℝ) * Q^(1/128:ℝ) = Q^(1/64:ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
  change 2 ≤ Q^(1/128:ℝ) at hx
  have hξ : Q^(1/128:ℝ) ≤ (ξ : ℝ) := by
    have hf := Nat.lt_floor_add_one (Q^(1/64:ℝ))
    dsimp [ξ]; nlinarith [hprod,sq_nonneg (Q^(1/128:ℝ)-2)]
  have hξ2 : 2 ≤ ξ := by exact_mod_cast hx.trans hξ
  have hlogξ := Real.log_le_log (by positivity) hξ
  rw [Real.log_rpow hQ0] at hlogξ
  have hlogz : Real.log z = (1/1600:ℝ)*L := Real.log_rpow hQ0 _
  have hξup : (ξ : ℝ) ≤ Q^(1/64:ℝ) := Nat.floor_le (by positivity)
  have hξpow := pow_le_pow_left₀ (Nat.cast_nonneg ξ) hξup 8
  have heighth : (ξ:ℝ)^8 ≤ Q^(1/8:ℝ) := by
    convert hξpow using 1
    rw [← Real.rpow_natCast (Q^(1/64:ℝ)), ← Real.rpow_mul hQ0.le]
    norm_num
  have hzeighth : z ≤ Q^(1/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have hone : 1 ≤ Q^(1/8:ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hsmall : 16*L ≤ 1/5 * Q^(1/8:ℝ) := by
    change L^1 ≤ 1/80 * Q^(1/8:ℝ) at hpow
    rw [pow_one] at hpow
    linarith only [hpow]
  have herr : ((ξ:ℝ)^8 + 2*(z+1)) * (16*L) ≤ Q^(1/4:ℝ) := by
    calc
      _ ≤ (5*Q^(1/8:ℝ)) * (1/5 * Q^(1/8:ℝ)) :=
        mul_le_mul (by linarith only [heighth,hzeighth,hone]) hsmall (by positivity) (by positivity)
      _ = Q^(1/4:ℝ) := by
        have he : Q^(1/8:ℝ) * Q^(1/8:ℝ) = Q^(1/4:ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
        linarith only [he]
  refine ⟨z,ξ,?_,?_,by omega,?_,?_⟩
  · change 5 ≤ L^2
    nlinarith only [hL2]
  · simpa [L,Q,z] using hwz
  · rw [hlogz]
    change (1/128 : ℝ)*L ≤ Real.log ξ at hlogξ
    linarith only [hlogξ,hL,hL0]
  · intro X
    change (2*(X:ℝ)*(C*(Real.log w / Real.log z)^2)+(ξ:ℝ)^8+2*(z+1))*(16*L) ≤ (X:ℝ) + Q^(1/4:ℝ)
    change (Real.log L)^2 ≤ 1/(32*C*3200^2) * L^(1:ℝ) at hlogpow2
    rw [Real.rpow_one] at hlogpow2
    have hmain : C*(Real.log w / Real.log z)^2 * (16*L) ≤ 1/2 := by
      rw [hlogz, show Real.log w = 2 * Real.log L by simp [w,Real.log_pow]]
      rw [show 2*Real.log L / ((1/1600:ℝ)*L) = 3200*Real.log L/L by ring, div_pow, mul_pow]
      calc
        _ ≤ C * (3200^2 * (1/(32*C*3200^2) * L) / L^2) * (16*L) := by
          gcongr
        _ = 1/2 := by field_simp; norm_num
    rw [add_assoc (2*(X:ℝ)*_), add_mul, mul_assoc (2*(X:ℝ))]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2*(X:ℝ))).trans (by linarith)) herr

end QuadEnergy
namespace QuadEnergy
open Finset Filter KcShiftTuple ShiftCube.PointSieve
open scoped Classical

lemma pair_sieve_bound (N d : ℕ) (hd : 1 ≤ d) {w z : ℝ} {ξ : ℕ}
    (hw : 5 ≤ w) (hwz : w ≤ z) (hx : 1 < ξ)
    (hm : 10 * (Real.log z + Real.log 4 + 4) ≤ Real.log ξ) :
    let X := N/d
    (((Icc 1 X).filter fun m => (d*m+1).Prime ∧ (N-(d*m+1)).Prime).card : ℝ) ≤
      2*(X:ℝ)*(∏ p ∈ selbergPrimes w z (d*N), (1-2/(p:ℝ))) + (ξ:ℝ)^8 + 2*(z+1) := by
  intro X
  let a : Fin 2 → ℤ := fun _ => d
  let b : Fin 2 → ℤ := ![1,1-(N:ℤ)]
  let P := selbergPrimes w z (d*N)
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧
      (∀ i, ¬ (p:ℤ) ∣ a i) ∧ (∀ i j, i ≠ j → ¬ (p:ℤ) ∣ a i * b j - a j * b i) := by
    intro p hp
    obtain ⟨hpr, hwp, hn⟩ := mem_filter.mp hp
    have hn' : ¬ (p:ℤ) ∣ (d:ℤ)*N := by exact_mod_cast hn
    refine ⟨(mem_filter.mp hpr).2, by exact_mod_cast (show 2 < (p:ℝ) by linarith), ?_, ?_⟩
    · exact fun _ hh => hn' (dvd_mul_of_dvd_left hh _)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [a,b]
      all_goals
        ring_nf
        simpa using hn'
  have hbound : 2 * ∑ p ∈ P, ((2:ℝ)/p) * Real.log p ≤ Real.log ξ := by
    have h := selberg_log_moment (w:=w) (z:=z) (by linarith) (d*N) 2
    have hz := Real.log_nonneg (show 1 ≤ z by linarith)
    have h4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    norm_num at h ⊢
    unfold P
    linarith
  let R := (Ico 1 (1+X)).filter fun m : ℕ => ∀ p ∈ P,
        ¬ p ∣ (lin a b (m:ℤ)).natAbs
  have hr := pair_sieve a b 1 X P hP hx hbound
  let T := Icc 1 ⌊z⌋₊ ∪ Icc (X-(⌊z⌋₊+1)) X
  have ht : (T.card : ℝ) ≤ 2*(z+1) := by
    have hc : T.card ≤ 2*(⌊z⌋₊+1) := by
      apply (Finset.card_union_le _ _).trans
      rw [Nat.card_Icc,Nat.card_Icc]
      omega
    have hr' : (T.card : ℝ) ≤ 2*((⌊z⌋₊:ℝ)+1) := by exact_mod_cast hc
    exact hr'.trans (by gcongr; exact Nat.floor_le (by linarith))
  have hsub : ((Icc 1 X).filter fun m => (d*m+1).Prime ∧ (N-(d*m+1)).Prime) ⊆ R ∪ T := by
    intro x hx'
    obtain ⟨hI,hx₁,hx₂⟩ := mem_filter.mp hx'
    obtain ⟨hxlo,hxhi⟩ := mem_Icc.mp hI
    have hxn : d*x+1 ≤ N := by have := hx₂.pos; omega
    by_cases hex : x ∈ T
    · exact mem_union_right _ hex
    simp only [T,mem_union,mem_Icc] at hex
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_⟩)
    intro p hp
    have hpr := (hP p hp).1
    have hpz : p ≤ ⌊z⌋₊ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have he : lin a b (x:ℤ) = -(((d*x+1)*(N-(d*x+1)):ℕ):ℤ) := by
      simp [lin,Fin.prod_univ_two,a,b,Nat.cast_sub hxn]
      ring
    rw [he,Int.natAbs_neg,Int.natAbs_natCast]
    apply hpr.not_dvd_mul
    · intro h
      have := (hx₁.dvd_iff_eq hpr.ne_one).mp h
      have : x ≤ d*x := Nat.le_mul_of_pos_left _ hd
      omega
    · intro h
      have := (hx₂.dvd_iff_eq hpr.ne_one).mp h
      have ht : d*X ≤ N := Nat.mul_div_le _ _
      have hg : X-x ≤ d*X-d*x := by rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_left _ hd
      omega
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le R T))).trans
  rw [Nat.cast_add]
  exact add_le_add hr ht
end QuadEnergy

namespace QuadEnergy
open Filter KcShiftTuple
theorem bound_all : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N →
    (((Finset.Icc 1 (N / d)).filter fun m => (d*m+1).Prime ∧ (N-(d*m+1)).Prime).card:ℝ) *
       (16 * Real.log (N:ℝ)) ≤ (↑(N/d):ℝ) + (N:ℝ)^(1/4:ℝ) := by
  obtain ⟨C, hc, hdens⟩ := selberg_density 2
  filter_upwards [scales C hc, card_factors, eventually_ge_atTop 2] with N hsc hcf hN
  obtain ⟨z, ξ, hw, hwz, hx, hm, hs⟩ := hsc
  intro d hd hdn
  let w := Real.log (N:ℝ)^2
  have hD : d*N ≤ ((2*N)^3)^30 := by
    calc
      _ ≤ (2*N)^2 := by nlinarith
      _ ≤ (2*N)^3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.le_self_pow (by decide : (30:ℕ) ≠ 0) _
  have h0 : d*N ≠ 0 := (Nat.mul_pos hd (show 0 < N by omega)).ne'
  have h := hdens w z (d*N) (by unfold w; linarith) hwz h0 (hcf _ h0 hD) (by norm_num; linarith)
  norm_num at h
  have hL : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  apply le_trans _ (hs (N/d))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (pair_sieve_bound N d hd hw hwz hx hm).trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl) le_rfl
end QuadEnergy

namespace QuadEnergy

theorem power (N : ℕ) (T : Finset ℕ)
    (h : ∀ x ∈ T, x.Prime ∧ x ≤ N ∧ (N-x).Prime ∧
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ N ≤ (p^k)^3 ∧ p^k ∣ x-1) :
    ∃ S : Finset ℕ, ∃ d : ℕ → ℕ, (∀ p ∈ S, 1 ≤ p ∧ p^2 ≤ N) ∧
      (∀ p ∈ S, p^2 ≤ d p ∧ N ≤ (d p)^3 ∧ d p ≤ N) ∧
      T.card ≤ ∑ p ∈ S, ((Finset.Icc 1 (N / d p)).filter fun m =>
        (d p*m+1).Prime ∧ (N-(d p*m+1)).Prime).card := by
  classical
  let Q (p k : ℕ) : Prop := 2 ≤ k ∧ N ≤ (p^k)^3 ∧ p^k ≤ N
  let S := (Finset.Icc 1 N).filter fun p => ∃ k, Q p k
  let e (p : ℕ) := if he : ∃ k, Q p k then Nat.find he else 0
  let d (p : ℕ) := p ^ e p
  have spec (p : ℕ) (hp : p ∈ S) : Q p (e p) := by
    have hq : ∃ k, Q p k := (Finset.mem_filter.mp hp).2
    rw [show e p = Nat.find hq by simp [e, hq]]
    exact Nat.find_spec hq
  have one (p : ℕ) (hp : p ∈ S) : 1 ≤ p :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hd (p : ℕ) (hp : p ∈ S) : p^2 ≤ d p ∧ N ≤ (d p)^3 ∧ d p ≤ N :=
    ⟨pow_le_pow_right₀ (one p hp) (spec p hp).1, (spec p hp).2⟩
  refine ⟨S, d, fun p hp => ⟨one p hp, (hd p hp).1.trans (hd p hp).2.2⟩, hd, ?_⟩
  let cells (p : ℕ) := (Finset.Icc 1 (N / d p)).filter fun m =>
    (d p*m+1).Prime ∧ (N-(d p*m+1)).Prime
  let values (p : ℕ) := (cells p).image fun m => d p*m+1
  have cover : T ⊆ S.biUnion values := by
    intro x hx
    obtain ⟨hprime, hxN, hcomp, p, k, hp, hk, hNk, hdvd⟩ := h x hx
    have hxp := hprime.two_le
    have hpk : p^k ≤ N := (Nat.le_of_dvd (by omega : 0 < x-1) hdvd).trans (by omega)
    have hpN : p ≤ N :=
      (show p ≤ p^k from by
        simpa using (pow_le_pow_right₀ hp.one_le (by omega : 1 ≤ k))).trans hpk
    have hq : Q p k := ⟨hk,hNk,hpk⟩
    have hex : ∃ k, Q p k := ⟨k, hq⟩
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,hpN⟩,hex⟩
    have he : e p ≤ k := by
      rw [show e p = Nat.find hex by simp [e, hex]]
      exact Nat.find_min' hex hq
    have hdvd' : d p ∣ x-1 := dvd_trans (pow_dvd_pow p he) hdvd
    obtain ⟨m, hm⟩ := hdvd'
    have hval : d p*m+1 = x := by omega
    have hm1 : 1 ≤ m := by
      by_contra! hlt
      rw [show m = 0 by omega, Nat.mul_zero] at hm
      omega
    have hmN : m ≤ N / d p := by
      have hdpos : 0 < d p := pow_pos hp.pos _
      rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm, ← hm]
      omega
    refine Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image.mpr ⟨m, ?_, hval⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1,hmN⟩,
      by rw [hval]; exact ⟨hprime,hcomp⟩⟩
  calc
    _ ≤ (S.biUnion values).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ S, (values p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ S, (cells p).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le

end QuadEnergy

namespace QuadEnergy
open Finset Filter

private theorem budget_step (N a p d : ℝ) (hN : 0 < N) (ha : 0 < a) (hp : 1 ≤ p)
    (hp' : p^2 ≤ d) (ha' : a^2 ≤ d) :
    N / d ≤ 6*N/(p+a) - 6*N/(p+1+a) := by
  have h1 : 0 < p + a := by linarith
  have h2 : 0 < p + 1 + a := by linarith
  have hd : 0 < d := (sq_pos_of_pos ha).trans_le ha'
  have ht : (p+a)*(p+1+a) ≤ 6*d := by
    have hle : (p+a)*(p+1+a) ≤ (p+a)*(p+p+a) :=
      mul_le_mul_of_nonneg_left (by linarith) h1.le
    nlinarith [sq_nonneg (p-a)]
  calc
    _ ≤ 6*N/((p+a)*(p+1+a)) := by
      apply (div_le_div_iff₀ hd (mul_pos h1 h2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left ht hN.le]
    _ = _ := by field_simp; ring

theorem budget : ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p ∧ p^2 ≤ N) →
    ∀ d : ℕ → ℕ, (∀ p ∈ S, p^2 ≤ d p ∧ N ≤ (d p)^3) →
      (∑ p ∈ S, ((↑(N / d p) : ℝ) + (N:ℝ)^(1/4:ℝ))) ≤ 16 * (N:ℝ)^(5/6:ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro S hs d hd
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  let a := (N:ℝ)^(1/6:ℝ)
  have ha : 0 < a := by unfold a; positivity
  let F := fun p : ℕ => 6*(N:ℝ)/((p:ℝ)+a)
  have hsub : S ⊆ Icc 1 N.sqrt := by
    intro p hp
    exact mem_Icc.mpr ⟨(hs p hp).1, Nat.le_sqrt.mpr (by simpa [pow_two] using (hs p hp).2)⟩
  have hstep (p : ℕ) (hp : p ∈ S) : (↑(N / d p) : ℝ) ≤ F p - F (p+1) := by
    have hpow : a^2 ≤ (d p : ℝ) := by
      calc
        a^2 = (N:ℝ)^(1/3:ℝ) := by
          unfold a
          rw [← Real.rpow_mul_natCast hN0.le]
          norm_num
        _ ≤ ((d p:ℝ)^3)^(1/3:ℝ) :=
          Real.rpow_le_rpow hN0.le (by exact_mod_cast (hd p hp).2) (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast_mul (by positivity)]
          norm_num
    unfold F
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.cast_div_le.trans (budget_step _ _ _ _ hN0 ha (by exact_mod_cast (hs p hp).1)
      (by exact_mod_cast (hd p hp).1) hpow)
  have hsum : (∑ p ∈ S, (↑(N / d p) : ℝ)) ≤ 6*(N:ℝ)^(5/6:ℝ) := by
    calc
      _ ≤ ∑ p ∈ S, (F p - F (p+1)) := sum_le_sum hstep
      _ ≤ ∑ p ∈ range (N.sqrt+1), (F p - F (p+1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hsub hp)).2)
        · intro p _ _
          apply sub_nonneg.mpr
          unfold F
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          simp
      _ = F 0 - F (N.sqrt+1) := sum_range_sub' F _
      _ ≤ F 0 := sub_le_self _ (by unfold F; positivity)
      _ = _ := by
        unfold F a
        rw [Nat.cast_zero, zero_add, mul_div_assoc, show (5/6:ℝ) = 1 - 1/6 by norm_num,
          Real.rpow_sub hN0, Real.rpow_one]
  have hsize : (S.card:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    have hcard : S.card ≤ N.sqrt := by
      simpa [Nat.card_Icc] using card_le_card hsub
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show S.card ^ 2 ≤ N by
      rw [pow_two]
      exact (Nat.mul_le_mul hcard hcard).trans (Nat.sqrt_le N))
  have hconst : (S.card:ℝ) * (N:ℝ)^(1/4:ℝ) ≤ (N:ℝ)^(5/6:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith [show (0:ℝ) ≤ (N:ℝ)^(5/6:ℝ) by positivity]

end QuadEnergy
open Finset

theorem Conjectures.Goldbach.AlpogeResearchContactHighModuli : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let T := S.filter fun x => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ N ≤ (p^k)^3 ∧ p^k ∣ x-1
    (T.card:ℝ) ≤ (N:ℝ)^((5:ℝ)/6) / L) := by
  classical
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp (QuadEnergy.bound_all.and QuadEnergy.budget)
  refine ⟨max 2 n, ?_⟩
  intro N hN _ S M L T
  obtain ⟨hb,hq⟩ := hn N (by omega)
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨A,d,hA,hd,ht⟩ := QuadEnergy.power N T (by
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,hp,hr⟩ := Finset.mem_filter.mp hx
    exact ⟨hp,(Finset.mem_Icc.mp hx).2.trans (Nat.sub_le _ _),hr,h⟩)
  have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht)
    (show 0 ≤ 16*Real.log (N:ℝ) by positivity))
  rw [Nat.cast_sum, Finset.sum_mul] at hh
  have hf := hh.trans ((Finset.sum_le_sum (fun p hp => hb (d p)
    ((Nat.one_le_pow 2 _ (hA p hp).1).trans (hd p hp).1) (hd p hp).2.2)).trans
      (hq A hA d (fun p hp => ⟨(hd p hp).1,(hd p hp).2.1⟩)))
  exact (le_div_iff₀ hL).mpr (by linarith only [hf])

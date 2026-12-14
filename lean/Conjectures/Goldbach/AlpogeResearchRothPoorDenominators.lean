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
        (200*L) ≤ (X:ℝ) + (N:ℝ)^(1/16:ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (4 : ℝ)),
    hnat.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (25600*(Real.log 4+4)+3))),
    hnat.eventually (qe_log_small 2 (by norm_num : (0:ℝ)<1/6400) (by norm_num : (0:ℝ)<1)),
    hnat.eventually (qe_log_small 1 (by norm_num : (0:ℝ)<1/32) (by norm_num : (0:ℝ)<1/1000)),
    hnat.eventually (Real.tendsto_log_atTop.eventually
      (qe_log_small 2 (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<1/(400*C*12800^2)))),
    hnat.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/512)).eventually (eventually_ge_atTop 2))]
    with N hQ hL hwz hpow hlogpow2 hx
  let Q := (N : ℝ)
  let L := Real.log Q
  let w := L^2
  let z := Q^(1/6400:ℝ)
  let ξ := ⌊Q^(1/256:ℝ)⌋₊
  change 4 ≤ Q at hQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hl4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  change 25600*(Real.log 4+4)+3 ≤ L at hL
  have hL2 : 3 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hprod : Q^(1/512:ℝ) * Q^(1/512:ℝ) = Q^(1/256:ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
  change 2 ≤ Q^(1/512:ℝ) at hx
  have hξ : Q^(1/512:ℝ) ≤ (ξ : ℝ) := by
    have hf := Nat.lt_floor_add_one (Q^(1/256:ℝ))
    dsimp [ξ]; nlinarith [hprod,sq_nonneg (Q^(1/512:ℝ)-2)]
  have hξ2 : 2 ≤ ξ := by exact_mod_cast hx.trans hξ
  have hlogξ := Real.log_le_log (by positivity) hξ
  rw [Real.log_rpow hQ0] at hlogξ
  have hlogz : Real.log z = (1/6400:ℝ)*L := Real.log_rpow hQ0 _
  have hξup : (ξ : ℝ) ≤ Q^(1/256:ℝ) := Nat.floor_le (by positivity)
  have hξpow := pow_le_pow_left₀ (Nat.cast_nonneg ξ) hξup 8
  have heighth : (ξ:ℝ)^8 ≤ Q^(1/32:ℝ) := by
    convert hξpow using 1
    rw [← Real.rpow_natCast (Q^(1/256:ℝ)), ← Real.rpow_mul hQ0.le]
    norm_num
  have hzeighth : z ≤ Q^(1/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have hone : 1 ≤ Q^(1/32:ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hsmall : 200*L ≤ 1/5 * Q^(1/32:ℝ) := by
    change L^1 ≤ 1/1000 * Q^(1/32:ℝ) at hpow
    rw [pow_one] at hpow
    linarith only [hpow]
  have herr : ((ξ:ℝ)^8 + 2*(z+1)) * (200*L) ≤ Q^(1/16:ℝ) := by
    calc
      _ ≤ (5*Q^(1/32:ℝ)) * (1/5 * Q^(1/32:ℝ)) :=
        mul_le_mul (by linarith only [heighth,hzeighth,hone]) hsmall (by positivity) (by positivity)
      _ = Q^(1/16:ℝ) := by
        have he : Q^(1/32:ℝ) * Q^(1/32:ℝ) = Q^(1/16:ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
        linarith only [he]
  refine ⟨z,ξ,?_,?_,by omega,?_,?_⟩
  · change 5 ≤ L^2
    nlinarith only [hL2]
  · simpa [L,Q,z] using hwz
  · rw [hlogz]
    change (1/512 : ℝ)*L ≤ Real.log ξ at hlogξ
    linarith only [hlogξ,hL,hL0]
  · intro X
    change (2*(X:ℝ)*(C*(Real.log w / Real.log z)^2)+(ξ:ℝ)^8+2*(z+1))*(200*L) ≤ (X:ℝ) + Q^(1/16:ℝ)
    change (Real.log L)^2 ≤ 1/(400*C*12800^2) * L^(1:ℝ) at hlogpow2
    rw [Real.rpow_one] at hlogpow2
    have hmain : C*(Real.log w / Real.log z)^2 * (200*L) ≤ 1/2 := by
      rw [hlogz, show Real.log w = 2 * Real.log L by simp [w,Real.log_pow]]
      rw [show 2*Real.log L / ((1/6400:ℝ)*L) = 12800*Real.log L/L by ring, div_pow, mul_pow]
      calc
        _ ≤ C * (12800^2 * (1/(400*C*12800^2) * L) / L^2) * (200*L) := by
          gcongr
        _ = 1/2 := by field_simp; norm_num
    rw [add_assoc (2*(X:ℝ)*_), add_mul, mul_assoc (2*(X:ℝ))]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2*(X:ℝ))).trans (by linarith)) herr

end QuadEnergy
namespace QuadEnergy
open Finset Filter KcShiftTuple ShiftCube.PointSieve
open scoped Classical

noncomputable def V (N d X : ℕ) (c : ℤ) := (Finset.range X).filter fun j : ℕ =>
  ∃ x : ℕ, x ≤ N ∧ x.Prime ∧ (N-x).Prime ∧ (x:ℤ) = c+(d:ℤ)*j

lemma pair_sieve_bound (N d X : ℕ) (c : ℤ) (hd : 1 ≤ d) {w z : ℝ} {ξ : ℕ}
    (hw : 5 ≤ w) (hwz : w ≤ z) (hx : 1 < ξ)
    (hm : 10 * (Real.log z + Real.log 4 + 4) ≤ Real.log ξ) :
    ((V N d X c).card : ℝ) ≤
      2*(X:ℝ)*(∏ p ∈ selbergPrimes w z (d*N), (1-2/(p:ℝ))) + (ξ:ℝ)^8 + 2*(z+1) := by
  let a : Fin 2 → ℤ := fun _ => d
  let b : Fin 2 → ℤ := ![c,c-(N:ℤ)]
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
  let R := (Ico 0 (0+X)).filter fun m : ℕ => ∀ p ∈ P,
        ¬ p ∣ (lin a b (m:ℤ)).natAbs
  have hr := pair_sieve a b 0 X P hP hx hbound
  let Y := Icc 0 ⌊z⌋₊ ∪ Icc (N-⌊z⌋₊) N
  let f := fun j : ℕ => (c+(d:ℤ)*j).toNat
  let T := (V N d X c).filter (fun j => f j ∈ Y)
  have ht : (T.card : ℝ) ≤ 2*(z+1) := by
    have hi : T.card ≤ Y.card := by
      refine card_le_card_of_injOn f (fun j hj => (mem_filter.mp hj).2) ?_
      intro i hi j hj he
      obtain ⟨x,_,_,_,hx⟩ := (mem_filter.mp (show i ∈ V N d X c from (mem_filter.mp hi).1)).2
      obtain ⟨y,_,_,_,hy⟩ := (mem_filter.mp (show j ∈ V N d X c from (mem_filter.mp hj).1)).2
      simp only [f,← hx,← hy, Int.toNat_natCast] at he
      subst y
      have he' := mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega)
        (add_left_cancel (hx.symm.trans hy))
      exact_mod_cast he'
    have hc : T.card ≤ 2*(⌊z⌋₊+1) := by
      apply hi.trans
      apply (Finset.card_union_le _ _).trans
      rw [Nat.card_Icc,Nat.card_Icc]
      omega
    have hr' : (T.card : ℝ) ≤ 2*((⌊z⌋₊:ℝ)+1) := by exact_mod_cast hc
    exact hr'.trans (by gcongr; exact Nat.floor_le (by linarith))
  have hsub : V N d X c ⊆ R ∪ T := by
    intro j hj
    obtain ⟨hI,x,hxn,hx₁,hx₂,hxe⟩ := mem_filter.mp hj
    by_cases hex : f j ∈ Y
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hex⟩)
    simp only [Y,mem_union,mem_Icc,f,← hxe,Int.toNat_natCast] at hex
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by simpa using hI⟩,?_⟩)
    intro p hp
    have hpr := (hP p hp).1
    have hpz : p ≤ ⌊z⌋₊ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have he : lin a b (j:ℤ) = -((x*(N-x):ℕ):ℤ) := by
      simp [lin,Fin.prod_univ_two,a,b,Nat.cast_sub hxn,hxe]
      ring
    rw [he,Int.natAbs_neg,Int.natAbs_natCast]
    apply hpr.not_dvd_mul
    · intro h
      have := (hx₁.dvd_iff_eq hpr.ne_one).mp h
      omega
    · intro h
      have := (hx₂.dvd_iff_eq hpr.ne_one).mp h
      omega
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le R T))).trans
  rw [Nat.cast_add]
  exact add_le_add hr ht
end QuadEnergy

namespace QuadEnergy
open Filter KcShiftTuple
theorem bound_all : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ 2*N^2 → ∀ X : ℕ, ∀ c : ℤ,
    ((V N d X c).card:ℝ) *
       (200 * Real.log (N:ℝ)) ≤ (X:ℝ) + (N:ℝ)^(1/16:ℝ) := by
  obtain ⟨C, hc, hdens⟩ := selberg_density 2
  filter_upwards [scales C hc, card_factors, eventually_ge_atTop 2] with N hsc hcf hN
  obtain ⟨z, ξ, hw, hwz, hx, hm, hs⟩ := hsc
  intro d hd hdn X c
  let w := Real.log (N:ℝ)^2
  have hD : d*N ≤ ((2*N)^3)^30 := by
    calc
      _ ≤ (2*N)^3 := by nlinarith [Nat.mul_le_mul_right N hdn]
      _ ≤ _ := Nat.le_self_pow (by decide : (30:ℕ) ≠ 0) _
  have h0 : d*N ≠ 0 := (Nat.mul_pos hd (show 0 < N by omega)).ne'
  have h := hdens w z (d*N) (by unfold w; linarith) hwz h0 (hcf _ h0 hD) (by norm_num; linarith)
  norm_num at h
  have hL : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  apply le_trans _ (hs X)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (pair_sieve_bound N d X c hd hw hwz hx hm).trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl) le_rfl
end QuadEnergy

namespace QuadEnergy

theorem dir_approx (N q H : ℕ) (hq : 1 ≤ q) (hH : 2 ≤ H) (hn : 2*q ≤ N) (hb : H ≤ N) :
    ∃ h k : ℕ, 1 ≤ h ∧ h ≤ H ∧ 1 ≤ k ∧ k ≤ 2*N^2 ∧
      |(h:ℤ)*N-(k:ℤ)*q| * (H:ℤ) ≤ q := by
  obtain ⟨k,h,hh,hmax,he⟩ := Real.exists_int_int_abs_mul_sub_le ((N:ℝ)/q)
    (show 0 < H by omega)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hreal : |(h:ℝ)*N-(k:ℝ)*q| * (H:ℝ) ≤ (q:ℝ) := by
    have he' := (le_div_iff₀ (by positivity : (0:ℝ) < (H:ℝ)+1)).mp he
    have hw : |(h:ℝ)*((N:ℝ)/q)-k| * H ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        (abs_nonneg _)).trans he'
    rw [show (h:ℝ)*N-(k:ℝ)*q = ((h:ℝ)*((N:ℝ)/q)-k)*q by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hq0.ne'], abs_mul, abs_of_pos hq0, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hw hq0.le).trans (by simp)
  have hint : |h*(N:ℤ)-k*q| * (H:ℤ) ≤ (q:ℤ) := by exact_mod_cast hreal
  have hs : |h*(N:ℤ)-k*q| ≤ (q:ℤ) :=
    (le_mul_of_one_le_right (abs_nonneg _) (by omega : (1:ℤ) ≤ H)).trans hint
  have hn' : 2*(q:ℤ) ≤ N := by exact_mod_cast hn
  have hl : (N:ℤ) ≤ h*N := le_mul_of_one_le_left (by omega) (by omega)
  have hu : h*N ≤ (N:ℤ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hk : 0 < k := by
    by_contra! hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0:ℤ) ≤ q)
    omega
  have hk' : k ≤ 2*(N:ℤ)^2 := by
    have hkq : k ≤ k*q := le_mul_of_one_le_right hk.le (by omega)
    have hns : (N:ℤ) ≤ (N:ℤ)^2 := hl.trans hu
    omega
  refine ⟨h.toNat,k.toNat,by omega,by omega,by omega,?_,?_⟩
  · have hb' : k ≤ ((2*N^2:ℕ):ℤ) := by exact_mod_cast hk'
    omega
  · simpa only [Int.toNat_of_nonneg hh.le, Int.toNat_of_nonneg hk.le] using hint

end QuadEnergy

namespace QuadEnergy

theorem geo (N q H h k a x : ℕ) (hq : 1 ≤ q) (hH : 2 ≤ H) (hh : 1 ≤ h)
    (he : |(h:ℤ)*N-(k:ℤ)*q| *(H:ℤ) ≤ q) (ha : a ≤ q)
    (hx : |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ)) :
    ∃ r < h, ∃ t < q/h/H+1, ∃ j < H, ∃ u : ℤ, u ∈ Finset.Icc (-3:ℤ) 3 ∧
      (x:ℤ) = ((((r+h*(t*H))*N/q:ℕ):ℤ)+u)+(k:ℤ)*j := by
  let r := a  %  h
  let t := a / h / H
  let j := (a / h)  %  H
  let z := r + h*(t*H)
  let y := z*N/q
  let u : ℤ := x - (y:ℤ) - (k:ℤ)*j
  have hj : j < H := Nat.mod_lt _ (by omega)
  have ht : t < q/h/H + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right ha))
  refine ⟨r, Nat.mod_lt _ hh, t, ht, j, hj, u, ?_, ?_⟩
  · have hz : (a:ℤ) = (z:ℤ) + (h:ℤ)*j := by
      have hs : j + t*H = a/h := Nat.mod_add_div' _ _
      have hz' : a = z + h*j := by
        unfold z
        rw [add_assoc, ← mul_add, add_comm (t*H) j, hs]
        exact (Nat.mod_add_div _ _).symm
      exact_mod_cast hz'
    have hy : ((z*N  %  q : ℕ) : ℤ) + (y:ℤ)*q = (z:ℤ)*N := by
      exact_mod_cast Nat.mod_add_div' (z*N) q
    have hu : u*q = ((x:ℤ)*q-(a:ℤ)*N) + ((h:ℤ)*N-(k:ℤ)*q)*j + ((z*N  %  q : ℕ):ℤ) := by
      unfold u
      rw [hz]
      linear_combination -hy
    have hsmall : |((h:ℤ)*N-(k:ℤ)*q)*j| ≤ q := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg j)]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (abs_nonneg _)).trans he
    have hrem : ((z*N  %  q : ℕ):ℤ) < q := by exact_mod_cast Nat.mod_lt (z*N) hq
    have hu' : |u| ≤ 3 := by
      apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hq)
      rw [← abs_of_nonneg (Int.natCast_nonneg q), ← abs_mul, abs_of_nonneg (Int.natCast_nonneg q),
        hu, abs_le]
      obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
      obtain ⟨hs₁,hs₂⟩ := abs_le.mp hsmall
      omega
    exact Finset.mem_Icc.mpr (abs_le.mp hu')
  · change (x:ℤ) = ((y:ℤ)+u)+(k:ℤ)*j
    unfold u
    ring

end QuadEnergy

namespace QuadEnergy

private lemma union272 {α : Type} (s : Finset α) (f : α → Finset ℕ) (L B : ℝ)
    (hl : 0 ≤ L) (hf : ∀ i, ((f i).card:ℝ)*L ≤ B) :
    ((s.biUnion f).card:ℝ)*L ≤ (s.card:ℝ)*B := by
  have h : (s.biUnion f).card ≤ ∑ i ∈ s, (f i).card := Finset.card_biUnion_le
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hl) ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) (fun i _ => hf i))

theorem cover272 (N q H h Q : ℕ) (A : Finset ℕ) (hL : 0 ≤ Real.log N)
    (hh : h ≤ H) (hq : q ≤ Q) (hQ : H^2 ≤ Q)
    (U : ℕ → ℕ → ℤ → Finset ℕ)
    (hu : ∀ r t u, ((U r t u).card:ℝ)*(200*Real.log N) ≤ 2*(H:ℝ))
    (ha : ∀ x ∈ A, ∃ r < h, ∃ t < q/h/H+1, ∃ u ∈ Finset.Icc (-3:ℤ) 3, x ∈ U r t u) :
    (A.card:ℝ)*(200*Real.log N) ≤ 28*(Q:ℝ) := by
  let R := Finset.range h
  let T := Finset.range (q/h/H+1)
  let I := Finset.Icc (-3:ℤ) 3
  let B := fun r t => I.biUnion (U r t)
  let C := fun r => T.biUnion (B r)
  have hs : A ⊆ R.biUnion C := by
    intro x hx
    obtain ⟨r,hr,t,ht,u,hi,hu'⟩ := ha x hx
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr hr,
      Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr ht,
        Finset.mem_biUnion.mpr ⟨u,hi,hu'⟩⟩⟩
  have hl : 0 ≤ 200 * Real.log N := mul_nonneg (by norm_num) hL
  have hc := union272 R C _ _ hl (fun r =>
    union272 T (B r) _ _ hl (fun t => union272 I (U r t) _ _ hl (hu r t)))
  have hi : I.card = 7 := by decide
  rw [hi, show R.card = h from Finset.card_range _,
    show T.card = q/h/H+1 from Finset.card_range _] at hc
  have hn : (q/h/H+1)*h*H ≤ 2*Q := by
    have h1 := Nat.mul_le_mul_right h (Nat.div_mul_le_self (q/h) H)
    have h2 := (h1.trans (Nat.div_mul_le_self q h)).trans hq
    have h3 : h*H ≤ Q :=
      (Nat.mul_le_mul_right H hh).trans (by simpa [sq] using hQ)
    calc
      _ = q/h/H*H*h + h*H := by ring
      _ ≤ Q + Q := Nat.add_le_add h2 h3
      _ = _ := (two_mul _).symm
  have hn' : ((q/h/H+1:ℕ):ℝ) * h * H ≤ 2*(Q:ℝ) := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) hl)
    (hc.trans ?_)
  rw [Nat.cast_ofNat]
  linarith

end QuadEnergy

namespace QuadEnergy

theorem outer (N H Q : ℕ) (T : Finset ℕ) (hL : 0 ≤ Real.log N)
    (ht : ∀ x ∈ T, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℕ,
      a ≤ q ∧ |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ))
    (hf : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ A : Finset ℕ, A ⊆ T →
      (∀ x ∈ A, ∃ a : ℕ, a ≤ q ∧ |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ)) →
      (A.card:ℝ)*(200*Real.log N) ≤ 28*(Q:ℝ))
    (hQ : (Q:ℝ)^2 ≤ Real.sqrt N) :
    (T.card:ℝ) * Real.log N ≤ Real.sqrt N := by
  classical
  let D := Finset.Icc 1 Q
  let A := fun q : ℕ => T.filter fun x : ℕ =>
    ∃ a : ℕ, a ≤ q ∧ |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ)
  have sub : T ⊆ D.biUnion A := by
    intro x hx
    obtain ⟨q, hq, hq', h⟩ := ht x hx
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq,hq'⟩,
      Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have hc : T.card ≤ ∑ q ∈ D, (A q).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have hc' : (T.card:ℝ) ≤ ∑ q ∈ D, ((A q).card:ℝ) := by exact_mod_cast hc
  have hd : D.card = Q := by simp [D]
  calc
    (T.card:ℝ) * Real.log N ≤ (∑ q ∈ D, ((A q).card:ℝ)) * Real.log N :=
      mul_le_mul_of_nonneg_right hc' hL
    _ = ∑ q ∈ D, ((A q).card:ℝ) * Real.log N := Finset.sum_mul _ _ _
    _ ≤ ∑ _q ∈ D, (Q:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
      have hh := hf q h1 h2 (A q) (Finset.filter_subset _ _)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
      linarith [Nat.cast_nonneg (α := ℝ) Q]
    _ = (Q:ℝ)^2 := by simp [Finset.sum_const, hd, sq]
    _ ≤ Real.sqrt N := hQ

end QuadEnergy

namespace QuadEnergy

theorem roots : ∀ᶠ N : ℕ in Filter.atTop, ∃ H Q : ℕ, 2 ≤ H ∧ H ≤ N ∧ H^2 ≤ Q ∧
    2*Q ≤ N ∧ (Q:ℝ)^2 ≤ Real.sqrt N ∧ (N:ℝ)^(1/16:ℝ) ≤ H ∧
    ∀ q : ℕ, q^4 ≤ N → q ≤ Q := by
  filter_upwards [Filter.eventually_ge_atTop 65536] with N hN
  let Q := Nat.sqrt (Nat.sqrt N)
  let H := Nat.sqrt Q
  have hQ (q : ℕ) : q ≤ Q ↔ q^4 ≤ N := by
    unfold Q
    rw [Nat.le_sqrt, Nat.le_sqrt]
    ring_nf
  have hH (q : ℕ) : q ≤ H ↔ q^8 ≤ N := by
    unfold H
    rw [Nat.le_sqrt, hQ]
    ring_nf
  have hQ4 := (hQ Q).mp le_rfl
  have hH2 : 2 ≤ H := (hH 2).mpr (by norm_num; omega)
  have hHQ : H^2 ≤ Q := by simpa [pow_two, H] using Nat.sqrt_le Q
  have hQQ : 2*Q ≤ N := by
    have hQ2 : 2 ≤ Q := (hQ 2).mpr (by norm_num; omega)
    calc
      _ ≤ Q^2 := by nlinarith
      _ ≤ Q^4 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ N := hQ4
  refine ⟨H, Q, hH2, by nlinarith, hHQ, hQQ, ?_, ?_, fun q => (hQ q).mpr⟩
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact_mod_cast hQ4
  · have hlt : N < (H+1)^8 := lt_of_not_ge (fun h => Nat.not_succ_le_self H ((hH _).mpr h))
    have hh : N ≤ H^16 := by
      calc
        _ ≤ (H+1)^8 := hlt.le
        _ ≤ (H^2)^8 := Nat.pow_le_pow_left (by nlinarith) 8
        _ = _ := by ring
    have hreal : (N:ℝ) ≤ (H:ℝ)^16 := by exact_mod_cast hh
    calc
      _ ≤ ((H:ℝ)^16)^(1/16:ℝ) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
      _ = (H:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num

end QuadEnergy
open Finset

theorem Conjectures.Goldbach.AlpogeResearchRothPoorDenominators : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let T := S.filter fun x => ∃ a q : ℕ, 1 ≤ q ∧ q^4 ≤ N ∧ a ≤ q ∧
          a.Coprime q ∧ |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ)
    (T.card:ℝ)*L ≤ Real.sqrt N) := by
  classical
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp (QuadEnergy.bound_all.and QuadEnergy.roots)
  refine ⟨n,?_⟩
  intro N hN _ S M L T
  obtain ⟨hb,H,Q,hH,hHN,hHQ,hQN,hQ,hH',hqQ⟩ := hn N hN
  have hL : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let R := S.filter (fun x : ℕ => ∃ a q : ℕ, 1 ≤ q ∧ q^4 ≤ N ∧ a ≤ q ∧
          a.Coprime q ∧ |(x:ℤ)*q-(a:ℤ)*N| ≤ (q:ℤ))
  have htr : T ⊆ R.image Nat.cast := by
    intro x hx
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hx
    simp at hi
    obtain ⟨y, hy, rfl⟩ := hi
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,h⟩,rfl⟩
  have hcard := (Finset.card_le_card htr).trans Finset.card_image_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hL).trans ?_
  refine QuadEnergy.outer N H Q R hL ?_ ?_ hQ
  · intro x hx
    obtain ⟨a,q,hq,hnq,ha,_,he⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨q,hq,hqQ q hnq,a,ha,he⟩
  intro q hq hq' A ha hgeom
  obtain ⟨h,k,hh,hh',hk,hk',he⟩ := QuadEnergy.dir_approx N q H hq hH (by omega) hHN
  let c := fun (r t : ℕ) (u : ℤ) => ((((r+h*(t*H))*N/q:ℕ):ℤ)+u)
  let U := fun (r t : ℕ) (u : ℤ) => (QuadEnergy.V N k H (c r t u)).image
    (fun j : ℕ => (c r t u+(k:ℤ)*j).toNat)
  refine QuadEnergy.cover272 N q H h Q A hL hh' hq' hHQ U ?_ ?_
  · intro r t u
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show (U r t u).card ≤
      (QuadEnergy.V N k H (c r t u)).card from Finset.card_image_le))
      (show (0:ℝ) ≤ 200 * Real.log (N:ℝ) by positivity)).trans ?_
    exact (hb k hk hk' H (c r t u)).trans (by linarith only [hH'])
  · intro x hx
    obtain ⟨a,hax,heq⟩ := hgeom x hx
    obtain ⟨r,hr,t,ht,j,hj,u,hu,hxj⟩ := QuadEnergy.geo N q H h k a x hq hH hh he hax heq
    obtain ⟨hI,hp,hp'⟩ := Finset.mem_filter.mp (show x ∈ S from (Finset.mem_filter.mp (ha hx)).1)
    refine ⟨r,hr,t,ht,u,hu,Finset.mem_image.mpr ⟨j,?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,x,
        (Finset.mem_Icc.mp hI).2.trans (Nat.sub_le _ _),hp,hp',hxj⟩
    · change (c r t u+(k:ℤ)*j).toNat = x
      change (x:ℤ) = c r t u+(k:ℤ)*j at hxj
      rw [← hxj, Int.toNat_natCast]

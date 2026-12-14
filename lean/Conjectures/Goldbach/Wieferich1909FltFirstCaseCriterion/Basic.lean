import Mathlib

open Ideal NumberField NumberField.RingOfIntegers

namespace Wieferich1909

/-! ### Section 1: Elementary FLT First-Case Reduction and Cyclotomic Ideal Factorization -/

lemma exists_normalized_flt_triple {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hsol : ∃ x y z : ℤ, ¬ ((p : ℤ) ∣ x * y * z) ∧ x ^ p + y ^ p = z ^ p) :
    ∃ a b c : ℤ,
      a ^ p + b ^ p + c ^ p = 0 ∧
      ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ b) ∧ ¬ ((p : ℤ) ∣ c) ∧
      ¬ ((p : ℤ) ∣ a + b) ∧
      IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime a c ∧
      (2 : ℤ) ∣ a ∧ ¬ ((2 : ℤ) ∣ b) := by
  obtain ⟨x, y, z, hndvd, heq⟩ := hsol
  let g : ℕ := Int.gcd x (Int.gcd y z)
  let d : ℤ := (g : ℤ)
  have hx0 : x ≠ 0 := by
    intro h
    apply hndvd
    simp [h]
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left _ hx0
  have hd_ne : d ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hdx : d ∣ x := Int.gcd_dvd_left x (Int.gcd y z : ℤ)
  have hdyz : d ∣ (Int.gcd y z : ℤ) := Int.gcd_dvd_right x (Int.gcd y z : ℤ)
  have hdy : d ∣ y := hdyz.trans (Int.gcd_dvd_left y z)
  have hdz : d ∣ z := hdyz.trans (Int.gcd_dvd_right y z)
  obtain ⟨x', hx'⟩ := hdx
  obtain ⟨y', hy'⟩ := hdy
  obtain ⟨z', hz'⟩ := hdz
  have heq' : x' ^ p + y' ^ p + (-z') ^ p = 0 := by
    have h1 : d ^ p * (x' ^ p + y' ^ p - z' ^ p) = 0 := by
      have : (d * x') ^ p + (d * y') ^ p = (d * z') ^ p := by
        rw [← hx', ← hy', ← hz']; exact heq
      linear_combination this
    have h2 : x' ^ p + y' ^ p - z' ^ p = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero p hd_ne)
    rw [hp_odd.neg_pow]
    linarith
  have hndvd' : ¬ ((p : ℤ) ∣ x' * y' * (-z')) := by
    intro h
    apply hndvd
    rw [hx', hy', hz']
    have h' : (p : ℤ) ∣ x' * y' * z' := by simpa using h
    exact dvd_trans h' ⟨d ^ 3, by ring⟩
  have hcop_all : ∀ q : ℤ, Prime q → ¬ (q ∣ x' ∧ q ∣ y' ∧ q ∣ (-z')) := by
    intro q hq ⟨hqx, hqy, hqz⟩
    have hqz' : q ∣ z' := by simpa using hqz
    have hq_nat : q.natAbs ∣ Int.gcd x' (Int.gcd y' z') := by
      apply Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hqx)
      exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hqy) (Int.natAbs_dvd_natAbs.mpr hqz')
    have hgcd1 : Int.gcd x' (Int.gcd y' z') = 1 := by
      have h1 : Int.gcd y z = g * Int.gcd y' z' := by
        rw [hy', hz', Int.gcd_mul_left]
        simp [d]
      have h2 : g = g * Int.gcd x' (Int.gcd y' z') := by
        calc g = Int.gcd x (Int.gcd y z : ℤ) := rfl
          _ = Int.gcd (d * x') (d * (Int.gcd y' z' : ℤ)) := by
                rw [hx', h1]; push_cast; rfl
          _ = d.natAbs * Int.gcd x' (Int.gcd y' z' : ℤ) := Int.gcd_mul_left d x' _
          _ = g * Int.gcd x' (Int.gcd y' z') := by simp [d]
      have h3 : g * 1 = g * Int.gcd x' (Int.gcd y' z') := by simpa using h2
      exact (Nat.mul_left_cancel hg_pos h3).symm
    rw [hgcd1] at hq_nat
    exact hq.not_isUnit (Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hq_nat))
  have pairwise_coprime : ∀ u v w : ℤ, u ^ p + v ^ p + w ^ p = 0 →
      (∀ q : ℤ, Prime q → ¬ (q ∣ u ∧ q ∣ v ∧ q ∣ w)) → IsCoprime u v := by
    intro u v w hsum hno
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    have hqu : (q : ℤ) ∣ u := (Int.natCast_dvd_natCast.mpr hq_dvd).trans (Int.gcd_dvd_left u v)
    have hqv : (q : ℤ) ∣ v := (Int.natCast_dvd_natCast.mpr hq_dvd).trans (Int.gcd_dvd_right u v)
    have hqw_pow : (q : ℤ) ∣ w ^ p := by
      have : w ^ p = -(u ^ p + v ^ p) := by linarith
      rw [this]
      exact dvd_neg.mpr (dvd_add (dvd_pow hqu hp.ne_zero) (dvd_pow hqv hp.ne_zero))
    have hqw : (q : ℤ) ∣ w := hqZ.dvd_of_dvd_pow hqw_pow
    exact hno q hqZ ⟨hqu, hqv, hqw⟩
  have heven_one : (2 : ℤ) ∣ x' ∨ (2 : ℤ) ∣ y' ∨ (2 : ℤ) ∣ (-z') := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have hm : ∀ t : ℤ, ¬ ((2 : ℤ) ∣ t) → (t : ZMod 2) ^ p = 1 := by
      intro t ht
      have hmod : (2 : ℤ) ∣ t - 1 := by omega
      have ht1 : (t : ZMod 2) = 1 := by
        rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hmod
      rw [ht1, one_pow]
    have hsum0 : ((x' ^ p + y' ^ p + (-z') ^ p : ℤ) : ZMod 2) = 0 := by
      rw [heq']; simp
    rw [Int.cast_add, Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_pow] at hsum0
    rw [hm x' h1, hm y' h2, hm (-z') h3] at hsum0
    revert hsum0; decide
  have mk_triple : ∀ u v w : ℤ,
      u ^ p + v ^ p + w ^ p = 0 →
      ¬ ((p : ℤ) ∣ u * v * w) →
      (∀ q : ℤ, Prime q → ¬ (q ∣ u ∧ q ∣ v ∧ q ∣ w)) →
      (2 : ℤ) ∣ u →
      ∃ a b c : ℤ,
        a ^ p + b ^ p + c ^ p = 0 ∧
        ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ b) ∧ ¬ ((p : ℤ) ∣ c) ∧
        ¬ ((p : ℤ) ∣ a + b) ∧
        IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime a c ∧
        (2 : ℤ) ∣ a ∧ ¬ ((2 : ℤ) ∣ b) := by
    intro u v w hsum hnd hno h2u
    have hnd_u : ¬ ((p : ℤ) ∣ u) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h v) w)
    have hnd_v : ¬ ((p : ℤ) ∣ v) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h u) w)
    have hnd_w : ¬ ((p : ℤ) ∣ w) := fun h => hnd (dvd_mul_of_dvd_right h (u * v))
    have hcop_uv : IsCoprime u v := pairwise_coprime u v w hsum hno
    have hcop_vw : IsCoprime v w :=
      pairwise_coprime v w u (by linarith) (fun q hq ⟨a, b, c⟩ => hno q hq ⟨c, a, b⟩)
    have hcop_uw : IsCoprime u w :=
      pairwise_coprime u w v (by linarith) (fun q hq ⟨a, b, c⟩ => hno q hq ⟨a, c, b⟩)
    have hnd_2v : ¬ ((2 : ℤ) ∣ v) := by
      intro h2v
      have h1 : (2 : ℤ) ∣ 1 := (hcop_uv.isUnit_of_dvd' h2u h2v).dvd
      omega
    have hnd_uv : ¬ ((p : ℤ) ∣ u + v) := by
      intro huv
      have : Fact p.Prime := ⟨hp⟩
      have hmod : ((u + v + w : ℤ) : ZMod p) = 0 := by
        have h1 : ((u ^ p + v ^ p + w ^ p : ℤ) : ZMod p) = 0 := by rw [hsum]; simp
        push_cast at h1 ⊢
        rwa [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at h1
      have huv0 : ((u + v : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr huv
      have hw0 : (w : ZMod p) = 0 := by
        rw [Int.cast_add, huv0, zero_add] at hmod
        exact hmod
      exact hnd_w ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw0)
    exact ⟨u, v, w, hsum, hnd_u, hnd_v, hnd_w, hnd_uv, hcop_uv, hcop_vw, hcop_uw, h2u, hnd_2v⟩
  rcases heven_one with h2x | h2y | h2z
  · exact mk_triple x' y' (-z') heq' hndvd' hcop_all h2x
  · exact mk_triple y' x' (-z') (by linarith)
      (by intro h; apply hndvd'; convert h using 1; ring)
      (fun q hq ⟨a, b, c⟩ => hcop_all q hq ⟨b, a, c⟩) h2y
  · exact mk_triple (-z') x' y' (by linarith)
      (by intro h; apply hndvd'; convert h using 1; ring)
      (fun q hq ⟨a, b, c⟩ => hcop_all q hq ⟨b, c, a⟩) h2z

section CyclotomicSetup

variable {p : ℕ} [hp : Fact (Nat.Prime p)]
variable {K : Type*} [Field K] [NumberField K] [hK : IsCyclotomicExtension {p} ℚ K]

noncomputable abbrev zetaK (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : K :=
  IsCyclotomicExtension.zeta p ℚ K

lemma zetaK_spec (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    IsPrimitiveRoot (zetaK p K) p :=
  IsCyclotomicExtension.zeta_spec p ℚ K

noncomputable abbrev zetaO (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : 𝓞 K :=
  (zetaK_spec p K).toInteger

lemma zetaO_spec (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    IsPrimitiveRoot (zetaO p K) p :=
  (zetaK_spec p K).toInteger_isPrimitiveRoot

noncomputable abbrev lamO (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : 𝓞 K :=
  zetaO p K - 1

lemma coe_zetaO : (algebraMap (𝓞 K) K) (zetaO p K) = zetaK p K :=
  (zetaK_spec p K).coe_toInteger

lemma prod_add_zeta_pow_mul (hp_odd : Odd p) (a b : ℤ) :
    ∏ i ∈ Finset.range p, ((a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)) =
      ((a ^ p + b ^ p : ℤ) : 𝓞 K) := by
  have hpoly : Polynomial.X ^ p - (1 : Polynomial K) =
      ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (zetaK p K ^ i)) := by
    have hdeg : (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (zetaK p K ^ i))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      rw [Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_sub_C (zetaK p K ^ i))]
      simp
    have hmonic : (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (zetaK p K ^ i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hdvd : (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (zetaK p K ^ i))) ∣
        (Polynomial.X ^ p - (1 : Polynomial K)) := by
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
        intro heq
        exact hij ((zetaK_spec p K).pow_inj hi hj heq)
      · intro i _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
          pow_mul, (zetaK_spec p K).pow_eq_one, one_pow, sub_self]
    have hmonic2 : (Polynomial.X ^ p - (1 : Polynomial K)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero
    have hdeg2 : (Polynomial.X ^ p - (1 : Polynomial K)).natDegree = p := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : K))
    obtain ⟨q, hq⟩ := hdvd
    have hq_monic : q.Monic := hmonic.of_mul_monic_left (hq ▸ hmonic2)
    have hq_deg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hdeg2, Polynomial.natDegree_mul hmonic.ne_zero hq_monic.ne_zero, hdeg] at this
      omega
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq1, mul_one]
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_prod]
  simp only [map_add, map_mul, map_pow, map_intCast, coe_zetaO]
  by_cases hb : (b : K) = 0
  · simp [hb, zero_pow hp.out.ne_zero]
  · have heval := congrArg (Polynomial.eval (-(a : K) / (b : K))) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have h1 : (-(b : K)) ^ p * ((-(a : K) / (b : K)) ^ p - 1) =
        ∏ i ∈ Finset.range p, (-(b : K) * (-(a : K) / (b : K) - zetaK p K ^ i)) := by
      rw [heval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hlhs : (-(b : K)) ^ p * ((-(a : K) / (b : K)) ^ p - 1) = (a : K) ^ p + (b : K) ^ p := by
      rw [hp_odd.neg_pow, div_pow, hp_odd.neg_pow]
      field_simp [hb]
      ring
    have hrhs : ∏ i ∈ Finset.range p, (-(b : K) * (-(a : K) / (b : K) - zetaK p K ^ i)) =
        ∏ i ∈ Finset.range p, ((a : K) + zetaK p K ^ i * (b : K)) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp [hb]
      ring
    rw [← hrhs, ← h1, hlhs]
    push_cast
    rfl

lemma span_add_zeta_pow_pairwise_coprime {a b : ℤ}
    (hcop : IsCoprime a b) (hnd_ab : ¬ ((p : ℤ) ∣ a + b))
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsCoprime (span {(a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)})
      (span {(a : 𝓞 K) + zetaO p K ^ j * (b : 𝓞 K)}) := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPi : (a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K) ∈ P :=
    hle (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have hPj : (a : 𝓞 K) + zetaO p K ^ j * (b : 𝓞 K) ∈ P :=
    hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hdiff : zetaO p K ^ i * (zetaO p K ^ (j - i) - 1) * (b : 𝓞 K) ∈ P := by
    have : zetaO p K ^ i * (zetaO p K ^ (j - i) - 1) * (b : 𝓞 K) =
        ((a : 𝓞 K) + zetaO p K ^ j * (b : 𝓞 K)) -
        ((a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
      ring
    rw [this]
    exact P.sub_mem hPj hPi
  have hcop_ji : (j - i).Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hassoc := (zetaO_spec p K).associated_sub_one_pow_sub_one_of_coprime hcop_ji
  have hlam_b : lamO p K * (b : 𝓞 K) ∈ P := by
    have hu_i : IsUnit (zetaO p K ^ i) := ((zetaO_spec p K).isUnit hp.out.ne_zero).pow i
    have h1 : (zetaO p K ^ (j - i) - 1) * (b : 𝓞 K) ∈ P := by
      have : zetaO p K ^ i * ((zetaO p K ^ (j - i) - 1) * (b : 𝓞 K)) ∈ P := by
        simpa [mul_assoc] using hdiff
      exact (P.unit_mul_mem_iff_mem hu_i).mp this
    obtain ⟨u, hu⟩ := hassoc
    have : (u : 𝓞 K) * (lamO p K * (b : 𝓞 K)) ∈ P := by
      have h2 : (lamO p K * (u : 𝓞 K)) * (b : 𝓞 K) ∈ P := by
        rwa [hu]
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2
    exact (P.unit_mul_mem_iff_mem u.isUnit).mp this
  have hlam_not : lamO p K ∉ P := by
    intro hlamP
    have hζ_sub_i : zetaO p K ^ i - 1 ∈ P := by
      have : lamO p K ∣ zetaO p K ^ i - 1 := by
        simpa [lamO] using sub_one_dvd_pow_sub_one (zetaO p K) i
      obtain ⟨t, ht⟩ := this
      rw [ht]
      exact P.mul_mem_right t hlamP
    have habP : ((a + b : ℤ) : 𝓞 K) ∈ P := by
      have : ((a + b : ℤ) : 𝓞 K) =
          ((a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)) - (zetaO p K ^ i - 1) * (b : 𝓞 K) := by
        push_cast; ring
      rw [this]
      exact P.sub_mem hPi (P.mul_mem_right _ hζ_sub_i)
    have hPeq : P = span {lamO p K} := by
      have hmax_lam : (span {lamO p K}).IsMaximal := by
        simpa only [lamO, zetaO] using
          (IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p (zetaK_spec p K)).isMaximal
            (by
              rw [ne_eq, Ideal.span_singleton_eq_bot]
              exact Prime.ne_zero (zetaK_spec p K).zeta_sub_one_prime')
      exact (hmax_lam.eq_of_le hP_max.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hlamP)).symm
    rw [hPeq, Ideal.mem_span_singleton] at habP
    exact hnd_ab ((IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p (zetaK_spec p K)).mp
      (by simpa only [lamO, zetaO] using habP))
  have hbP : (b : 𝓞 K) ∈ P := (hP_max.isPrime.mem_or_mem hlam_b).resolve_left hlam_not
  have haP : (a : 𝓞 K) ∈ P := by
    have : (a : 𝓞 K) = ((a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)) - zetaO p K ^ i * (b : 𝓞 K) := by
      ring
    rw [this]
    exact P.sub_mem hPi (P.mul_mem_left _ hbP)
  obtain ⟨r, s, hrs⟩ := hcop
  have h1P : (1 : 𝓞 K) ∈ P := by
    have : (1 : 𝓞 K) = (r : 𝓞 K) * (a : 𝓞 K) + (s : 𝓞 K) * (b : 𝓞 K) := by
      exact_mod_cast hrs.symm
    rw [this]
    exact P.add_mem (P.mul_mem_left _ haP) (P.mul_mem_left _ hbP)
  exact hP_max.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)

omit hp hK in
lemma exists_ideal_eq_pow_of_coprime_mul_eq_pow {I J C : Ideal (𝓞 K)}
    (hcop : IsCoprime I J) (hC : C ≠ ⊥) (heq : I * J = C ^ p) :
    ∃ 𝔞 : Ideal (𝓞 K), I = 𝔞 ^ p := by
  have hI0 : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_mul] at heq
    exact (pow_ne_zero p hC) heq.symm
  have hJ0 : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.mul_bot] at heq
    exact (pow_ne_zero p hC) heq.symm
  classical
  -- Use UniqueFactorizationMonoid.normalizedFactors on Ideal (𝓞 K)
  have hprod_nf : ∀ A : Ideal (𝓞 K), A ≠ ⊥ →
      (UniqueFactorizationMonoid.normalizedFactors A).prod = A := fun A hA =>
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hA)
  have hnf_mul : UniqueFactorizationMonoid.normalizedFactors (I * J) =
      UniqueFactorizationMonoid.normalizedFactors I +
        UniqueFactorizationMonoid.normalizedFactors J :=
    UniqueFactorizationMonoid.normalizedFactors_mul hI0 hJ0
  have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (C ^ p) =
      p • UniqueFactorizationMonoid.normalizedFactors C :=
    UniqueFactorizationMonoid.normalizedFactors_pow p
  have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors I)
      (UniqueFactorizationMonoid.normalizedFactors J) := by
    rw [Multiset.disjoint_left]
    intro P hPI hPJ
    have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPI
    have hPI_dvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPI
    have hPJ_dvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPJ
    have hP_top : P = ⊤ := by
      have hle : I ⊔ J ≤ P := sup_le (Ideal.le_of_dvd hPI_dvd) (Ideal.le_of_dvd hPJ_dvd)
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hle
      exact top_le_iff.mp hle
    exact hP_prime.not_isUnit (Ideal.isUnit_iff.mpr hP_top)
  have hdvd_count : ∀ P : Ideal (𝓞 K),
      p ∣ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) := by
    intro P
    have hcount := congrArg (Multiset.count P) (hnf_mul.symm.trans (heq ▸ hnf_pow))
    rw [Multiset.count_add, Multiset.count_nsmul] at hcount
    by_cases hPI : P ∈ UniqueFactorizationMonoid.normalizedFactors I
    · have hPJ : P ∉ UniqueFactorizationMonoid.normalizedFactors J :=
        Multiset.disjoint_left.mp hdisj hPI
      rw [Multiset.count_eq_zero_of_notMem hPJ, add_zero] at hcount
      exact ⟨Multiset.count P (UniqueFactorizationMonoid.normalizedFactors C), hcount⟩
    · rw [Multiset.count_eq_zero_of_notMem hPI]
      exact dvd_zero p
  let 𝔞 : Ideal (𝓞 K) :=
    ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
      P ^ (Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) / p)
  refine ⟨𝔞, ?_⟩
  rw [← hprod_nf I hI0]
  simp only [𝔞, ← Finset.prod_pow, ← pow_mul]
  have h1 : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
      P ^ (Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) / p * p) =
        P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) := by
    intro P _
    rw [Nat.div_mul_cancel (hdvd_count P)]
  rw [Finset.prod_congr rfl h1]
  exact Finset.prod_multiset_count _

lemma exists_primary_alpha (hp5 : 5 ≤ p) (hp_odd : Odd p) {a b c : ℤ}
    (hsum : a ^ p + b ^ p + c ^ p = 0)
    (hnd_a : ¬ ((p : ℤ) ∣ a)) (hnd_c : ¬ ((p : ℤ) ∣ c)) (hnd_ab : ¬ ((p : ℤ) ∣ a + b))
    (hcop_ab : IsCoprime a b) (h2a : (2 : ℤ) ∣ a) (h2b : ¬ ((2 : ℤ) ∣ b)) :
    ∃ (α : 𝓞 K) (𝔞 : Ideal (𝓞 K)) (k : ℕ),
      span {α} = 𝔞 ^ p ∧
      𝔞 ≠ ⊥ ∧
      lamO p K ^ 2 ∣ α - ((a + b : ℤ) : 𝓞 K) ∧
      (2 : 𝓞 K) ∣ α - zetaO p K ^ (k + 1) * (b : 𝓞 K) ∧
      ¬ (p ∣ (k + 1)) ∧
      IsCoprime (span {α}) (span {(p : 𝓞 K)}) ∧
      IsCoprime (span {α}) (span {(2 : 𝓞 K)}) := by
  have hprod : ∏ i ∈ Finset.range p, span {(a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)} =
      span {(c : 𝓞 K)} ^ p := by
    rw [Ideal.prod_span_singleton, prod_add_zeta_pow_mul hp_odd a b, Ideal.span_singleton_pow]
    have hcab : a ^ p + b ^ p = (-c) ^ p := by
      rw [hp_odd.neg_pow]; linarith
    rw [hcab, Int.cast_pow, Int.cast_neg, hp_odd.neg_pow]
    exact Ideal.span_singleton_neg _
  have hcop_all : Set.Pairwise (Finset.range p : Set ℕ) (fun i j =>
      IsCoprime (span {(a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)})
        (span {(a : 𝓞 K) + zetaO p K ^ j * (b : 𝓞 K)})) := by
    intro i hi j hj hij
    exact span_add_zeta_pow_pairwise_coprime hcop_ab hnd_ab
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have h1_mem : (1 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.mul_prod_erase (Finset.range p)
    (fun i => span {(a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)}) h1_mem
  rw [hprod] at hsplit
  have hcop_rest : IsCoprime (span {(a : 𝓞 K) + zetaO p K ^ 1 * (b : 𝓞 K)})
      (∏ i ∈ (Finset.range p).erase 1, span {(a : 𝓞 K) + zetaO p K ^ i * (b : 𝓞 K)}) :=
    IsCoprime.prod_right fun j hj =>
      hcop_all h1_mem (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hc0 : (c : 𝓞 K) ≠ 0 := by
    intro h
    have : c = 0 := Int.cast_eq_zero.mp h
    exact hnd_c (by simp [this])
  have hc_span0 : span {(c : 𝓞 K)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨𝔞, h𝔞⟩ := exists_ideal_eq_pow_of_coprime_mul_eq_pow hcop_rest hc_span0 hsplit
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_pow hp.out.ne_zero] at h𝔞
    rw [h𝔞, Ideal.bot_mul] at hsplit
    exact (pow_ne_zero p hc_span0) hsplit.symm
  have hab_u : ((a + b : ℤ) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnd_ab
  let kz : ZMod p := (-(b : ZMod p)) * ((a + b : ℤ) : ZMod p)⁻¹
  let k : ℕ := kz.val
  have hk_congr : (p : ℤ) ∣ (k : ℤ) * (a + b) + b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hk_eq : (k : ZMod p) = kz := ZMod.natCast_zmod_val kz
    rw [hk_eq]
    simp only [kz]
    rw [mul_assoc, ← Int.cast_add, inv_mul_cancel₀ hab_u, mul_one, neg_add_cancel]
  have hk1_ndvd : ¬ (p ∣ (k + 1)) := by
    intro hdiv
    apply hnd_a
    have h1 : (p : ℤ) ∣ ((k + 1 : ℕ) : ℤ) * (a + b) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdiv) _
    have h2 : a = ((k + 1 : ℕ) : ℤ) * (a + b) - ((k : ℤ) * (a + b) + b) := by
      push_cast; ring
    rw [h2]
    exact dvd_sub h1 hk_congr
  let α : 𝓞 K := zetaO p K ^ k * ((a : 𝓞 K) + zetaO p K * (b : 𝓞 K))
  have hspan_α : span {α} = 𝔞 ^ p := by
    have hu : IsUnit (zetaO p K ^ k) := ((zetaO_spec p K).isUnit hp.out.ne_zero).pow k
    calc span {α} = span {(a : 𝓞 K) + zetaO p K * (b : 𝓞 K)} :=
          Ideal.span_singleton_mul_left_unit hu _
      _ = span {(a : 𝓞 K) + zetaO p K ^ 1 * (b : 𝓞 K)} := by rw [pow_one]
      _ = 𝔞 ^ p := h𝔞
  have hzeta_pow_mod : ∀ m : ℕ, lamO p K ^ 2 ∣ zetaO p K ^ m - (1 + (m : 𝓞 K) * lamO p K) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : zetaO p K ^ (m + 1) - (1 + ((m + 1 : ℕ) : 𝓞 K) * lamO p K) =
          zetaO p K * (zetaO p K ^ m - (1 + (m : 𝓞 K) * lamO p K)) +
            (m : 𝓞 K) * lamO p K ^ 2 := by
        push_cast [lamO]
        ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)
  have hlam2_p : lamO p K ^ 2 ∣ (p : 𝓞 K) := by
    have hass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (zetaK_spec p K)
    exact dvd_trans (pow_dvd_pow (lamO p K) (by omega : 2 ≤ p - 1))
      (by simpa only [lamO, zetaO] using hass.dvd)
  have hlam_p : lamO p K ∣ (p : 𝓞 K) := dvd_trans (dvd_pow_self _ (by norm_num)) hlam2_p
  have hprim : lamO p K ^ 2 ∣ α - ((a + b : ℤ) : 𝓞 K) := by
    have hdecomp : α - ((a + b : ℤ) : 𝓞 K) =
        (zetaO p K ^ k - (1 + (k : 𝓞 K) * lamO p K)) * (a : 𝓞 K) +
        (zetaO p K ^ (k + 1) - (1 + ((k + 1 : ℕ) : 𝓞 K) * lamO p K)) * (b : 𝓞 K) +
        (((k : ℤ) * (a + b) + b : ℤ) : 𝓞 K) * lamO p K := by
      simp only [α]
      push_cast
      ring
    rw [hdecomp]
    refine dvd_add (dvd_add (dvd_mul_of_dvd_left (hzeta_pow_mod k) _)
      (dvd_mul_of_dvd_left (hzeta_pow_mod (k + 1)) _)) ?_
    obtain ⟨t, ht⟩ := hk_congr
    rw [ht, Int.cast_mul, Int.cast_natCast, pow_two]
    have hmul : (p : 𝓞 K) * (t : 𝓞 K) * lamO p K = ((p : 𝓞 K) * lamO p K) * (t : 𝓞 K) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_right hlam_p (lamO p K)) (t : 𝓞 K)
  have hmod2 : (2 : 𝓞 K) ∣ α - zetaO p K ^ (k + 1) * (b : 𝓞 K) := by
    have : α - zetaO p K ^ (k + 1) * (b : 𝓞 K) = zetaO p K ^ k * (a : 𝓞 K) := by
      simp only [α, pow_succ]
      ring
    rw [this]
    obtain ⟨t, ht⟩ := h2a
    exact ⟨zetaO p K ^ k * (t : 𝓞 K), by rw [ht]; push_cast; ring⟩
  have hcop_p : IsCoprime (span {α}) (span {(p : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff, isCoprime_comm]
    apply IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd p (zetaK_spec p K)
    intro hdvd
    have hdvd' : lamO p K ∣ α := by simpa only [lamO, zetaO] using hdvd
    have hdvd2 : lamO p K ∣ α - ((a + b : ℤ) : 𝓞 K) :=
      dvd_trans (dvd_pow_self _ (by norm_num)) hprim
    have hdvd_ab : lamO p K ∣ ((a + b : ℤ) : 𝓞 K) := by
      have : ((a + b : ℤ) : 𝓞 K) = α - (α - ((a + b : ℤ) : 𝓞 K)) := by ring
      rw [this]
      exact dvd_sub hdvd' hdvd2
    exact hnd_ab ((IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p (zetaK_spec p K)).mp
      (by simpa only [lamO, zetaO] using hdvd_ab))
  have hcop_2 : IsCoprime (span {α}) (span {(2 : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have hcop2b : IsCoprime (b : ℤ) 2 :=
      (Int.prime_two.coprime_iff_not_dvd.mpr h2b).symm
    obtain ⟨r, s, hrs⟩ := hcop2b
    obtain ⟨t, ht⟩ := hmod2
    have hu : IsUnit (zetaO p K ^ (k + 1)) := ((zetaO_spec p K).isUnit hp.out.ne_zero).pow (k + 1)
    obtain ⟨u, hu'⟩ := hu
    refine ⟨(u⁻¹ : (𝓞 K)ˣ) * (r : 𝓞 K),
      (s : 𝓞 K) - (u⁻¹ : (𝓞 K)ˣ) * (r : 𝓞 K) * t, ?_⟩
    have hα_eq : α = (u : 𝓞 K) * (b : 𝓞 K) + 2 * t := by
      rw [hu']; linear_combination ht
    have hrsO : (r : 𝓞 K) * (b : 𝓞 K) + (s : 𝓞 K) * 2 = 1 := by
      exact_mod_cast hrs
    calc ((u⁻¹ : (𝓞 K)ˣ) * (r : 𝓞 K)) * α +
          ((s : 𝓞 K) - (u⁻¹ : (𝓞 K)ˣ) * (r : 𝓞 K) * t) * 2
        = ((u⁻¹ : (𝓞 K)ˣ) * (u : 𝓞 K)) * ((r : 𝓞 K) * (b : 𝓞 K)) +
            (s : 𝓞 K) * 2 := by rw [hα_eq]; ring
      _ = 1 * ((r : 𝓞 K) * (b : 𝓞 K)) + (s : 𝓞 K) * 2 := by
            rw [Units.inv_mul]
      _ = 1 := by rw [one_mul]; exact hrsO
  exact ⟨α, 𝔞, k, hspan_α, h𝔞0, hprim, hmod2, hk1_ndvd, hcop_p, hcop_2⟩

/-! ### Section 2: The p-th Power Residue Symbol -/

lemma card_quot_eq_absNorm {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) :
    Nat.card (𝓞 K ⧸ P) = Ideal.absNorm P := by
  rw [Ideal.absNorm_of_ne_bot hP0, Submodule.cardQuot_apply]

omit hp [NumberField K] hK in
lemma ringChar_quot_ne_p {P : Ideal (𝓞 K)} [P.IsMaximal] (hPp : (p : 𝓞 K) ∉ P) :
    ringChar (𝓞 K ⧸ P) ≠ p := by
  intro heq
  apply hPp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← heq]
  exact ringChar.Nat.cast_ringChar

lemma isPrimitiveRoot_mk_zeta {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    IsPrimitiveRoot (Ideal.Quotient.mk P (zetaO p K)) p := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  obtain ⟨f, hq_prime, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) (ringChar (𝓞 K ⧸ P))
  have hne : ringChar (𝓞 K ⧸ P) ≠ p := ringChar_quot_ne_p hPp
  have hcop : (Ideal.absNorm P).Coprime p := by
    rw [← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card, hcard]
    exact ((hq_prime.coprime_iff_not_dvd.mpr
      (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hq_prime hp.out).mp hdvd))).pow_left f)
  exact (zetaO_spec p K).idealQuotient_mk (by simpa using hP.ne_top) hcop

lemma dvd_absNorm_sub_one {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    p ∣ Ideal.absNorm P - 1 := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  let : DecidableEq (𝓞 K ⧸ P) := Classical.decEq _
  have hprim := isPrimitiveRoot_mk_zeta hP hP0 hPp
  have hne0 : Ideal.Quotient.mk P (zetaO p K) ≠ 0 := hprim.ne_zero hp.out.ne_zero
  let u : (𝓞 K ⧸ P)ˣ := Units.mk0 _ hne0
  have hu_ord : orderOf u = p := by
    rw [← orderOf_units, Units.val_mk0]
    exact hprim.eq_orderOf.symm
  have hdvd : orderOf u ∣ Fintype.card (𝓞 K ⧸ P)ˣ := orderOf_dvd_card
  rw [hu_ord, Fintype.card_units, ← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0] at hdvd
  exact hdvd

lemma exists_unique_zeta_pow_congr {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ : 𝓞 K} (hγ : γ ∉ P) :
    ∃! r : Fin p, Ideal.Quotient.mk P (zetaO p K ^ r.val) =
      (Ideal.Quotient.mk P γ) ^ ((Ideal.absNorm P - 1) / p) := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hprim := isPrimitiveRoot_mk_zeta hP hP0 hPp
  have hdvd := dvd_absNorm_sub_one hP hP0 hPp
  set y : 𝓞 K ⧸ P := (Ideal.Quotient.mk P γ) ^ ((Ideal.absNorm P - 1) / p)
  have hγ_ne : Ideal.Quotient.mk P γ ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hy_pow : y ^ p = 1 := by
    simp only [y, ← pow_mul]
    rw [Nat.div_mul_cancel hdvd, ← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ hγ_ne
  -- Roots of X^p - 1 in field 𝓞 K ⧸ P are exactly {(mk P ζ)^r | r < p}
  have hex : ∃ r : Fin p, Ideal.Quotient.mk P (zetaO p K ^ r.val) = y := by
    have hpoly : Polynomial.X ^ p - (1 : Polynomial (𝓞 K ⧸ P)) =
        ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk P (zetaO p K) ^ i)) := by
      have hdeg : (∏ i ∈ Finset.range p,
          (Polynomial.X - Polynomial.C (Ideal.Quotient.mk P (zetaO p K) ^ i))).natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        rw [Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_sub_C _)]
        simp
      have hmonic : (∏ i ∈ Finset.range p,
          (Polynomial.X - Polynomial.C (Ideal.Quotient.mk P (zetaO p K) ^ i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
      have hdvd_poly : (∏ i ∈ Finset.range p,
          (Polynomial.X - Polynomial.C (Ideal.Quotient.mk P (zetaO p K) ^ i))) ∣
          (Polynomial.X ^ p - (1 : Polynomial (𝓞 K ⧸ P))) := by
        apply Finset.prod_dvd_of_coprime
        · intro i hi j hj hij
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
          intro heq
          exact hij (hprim.pow_inj hi hj heq)
        · intro i _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hprim.pow_eq_one, one_pow, sub_self]
      have hmonic2 : (Polynomial.X ^ p - (1 : Polynomial (𝓞 K ⧸ P))).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero
      have hdeg2 : (Polynomial.X ^ p - (1 : Polynomial (𝓞 K ⧸ P))).natDegree = p := by
        simpa using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : 𝓞 K ⧸ P))
      obtain ⟨q, hq⟩ := hdvd_poly
      have hq_monic : q.Monic := hmonic.of_mul_monic_left (hq ▸ hmonic2)
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hdeg2, Polynomial.natDegree_mul hmonic.ne_zero hq_monic.ne_zero, hdeg] at this
        omega
      rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]
    have heval := congrArg (Polynomial.eval y) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      hy_pow, sub_self, Polynomial.eval_prod, Polynomial.eval_C] at heval
    obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp heval.symm
    refine ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩
    rw [map_pow]
    exact (sub_eq_zero.mp hzi).symm
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' => ?_⟩
  apply Fin.ext
  have heq : Ideal.Quotient.mk P (zetaO p K) ^ r'.val = Ideal.Quotient.mk P (zetaO p K) ^ r.val := by
    rw [← map_pow, ← map_pow, hr', hr]
  exact hprim.pow_inj r'.isLt r.isLt heq

open Classical in
/-- The p-th power residue symbol at a prime ideal `P` coprime to `p`. -/
noncomputable def powerResPrime (P : Ideal (𝓞 K)) (γ : 𝓞 K) : 𝓞 K :=
  if h : P.IsPrime ∧ P ≠ ⊥ ∧ (p : 𝓞 K) ∉ P ∧ γ ∉ P then
    zetaO p K ^ (exists_unique_zeta_pow_congr h.1 h.2.1 h.2.2.1 h.2.2.2).choose.val
  else 1

lemma powerResPrime_exists_pow (P : Ideal (𝓞 K)) (γ : 𝓞 K) :
    ∃ r : Fin p, powerResPrime (p := p) P γ = zetaO p K ^ r.val := by
  unfold powerResPrime
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨⟨0, hp.out.pos⟩, by simp⟩

lemma powerResPrime_pow_p (P : Ideal (𝓞 K)) (γ : 𝓞 K) :
    powerResPrime (p := p) P γ ^ p = 1 := by
  obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P γ
  rw [hr, ← pow_mul, mul_comm, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow]

lemma powerResPrime_mk {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ : 𝓞 K} (hγ : γ ∉ P) :
    Ideal.Quotient.mk P (powerResPrime (p := p) P γ) =
      (Ideal.Quotient.mk P γ) ^ ((Ideal.absNorm P - 1) / p) := by
  unfold powerResPrime
  split_ifs with h
  · exact (exists_unique_zeta_pow_congr hP hP0 hPp hγ).choose_spec.1
  · exact absurd ⟨hP, hP0, hPp, hγ⟩ h

lemma powerResPrime_eq_of_mk {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ μ : 𝓞 K} (hγ : γ ∉ P)
    (hμ_root : ∃ r : Fin p, μ = zetaO p K ^ r.val)
    (hmk : Ideal.Quotient.mk P μ = (Ideal.Quotient.mk P γ) ^ ((Ideal.absNorm P - 1) / p)) :
    powerResPrime (p := p) P γ = μ := by
  obtain ⟨r, rfl⟩ := hμ_root
  unfold powerResPrime
  split_ifs with h
  · have hu := (exists_unique_zeta_pow_congr hP hP0 hPp hγ).choose_spec.2 r hmk
    rw [hu]
  · exact absurd ⟨hP, hP0, hPp, hγ⟩ h

lemma powerResPrime_mul {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ₁ γ₂ : 𝓞 K} (hγ₁ : γ₁ ∉ P) (hγ₂ : γ₂ ∉ P) :
    powerResPrime (p := p) P (γ₁ * γ₂) =
      powerResPrime (p := p) P γ₁ * powerResPrime (p := p) P γ₂ := by
  have hγ12 : γ₁ * γ₂ ∉ P := fun h => (hP.mem_or_mem h).elim hγ₁ hγ₂
  obtain ⟨r₁, hr₁⟩ := powerResPrime_exists_pow (p := p) P γ₁
  obtain ⟨r₂, hr₂⟩ := powerResPrime_exists_pow (p := p) P γ₂
  apply powerResPrime_eq_of_mk hP hP0 hPp hγ12
  · refine ⟨⟨(r₁.val + r₂.val) % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
    rw [hr₁, hr₂, ← pow_add]
    have hmod := Nat.div_add_mod (r₁.val + r₂.val) p
    conv_lhs => rw [← hmod, pow_add, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow, one_mul]
  · rw [map_mul, map_mul, mul_pow, powerResPrime_mk hP hP0 hPp hγ₁, powerResPrime_mk hP hP0 hPp hγ₂]

lemma powerResPrime_congr {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ₁ γ₂ : 𝓞 K} (hγ₁ : γ₁ ∉ P) (hsub : γ₁ - γ₂ ∈ P) :
    powerResPrime (p := p) P γ₁ = powerResPrime (p := p) P γ₂ := by
  have hmk : Ideal.Quotient.mk P γ₁ = Ideal.Quotient.mk P γ₂ := Ideal.Quotient.eq.mpr hsub
  have hγ₂ : γ₂ ∉ P := by
    intro h
    apply hγ₁
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  apply powerResPrime_eq_of_mk hP hP0 hPp hγ₁ (powerResPrime_exists_pow (p := p) P γ₂)
  rw [powerResPrime_mk hP hP0 hPp hγ₂, hmk]

lemma powerResPrime_one {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    powerResPrime (p := p) P 1 = 1 := by
  apply powerResPrime_eq_of_mk hP hP0 hPp (fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one))
  · exact ⟨⟨0, hp.out.pos⟩, by simp⟩
  · simp

lemma powerResPrime_neg_one (hp_odd : Odd p) {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    powerResPrime (p := p) P (-1) = 1 := by
  have hne : (-1 : 𝓞 K) ∉ P := fun h =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem P (P.neg_mem h |> fun h' => by simpa using h') isUnit_one)
  set u := powerResPrime (p := p) P (-1)
  have hsq : u ^ 2 = 1 := by
    simp only [u, pow_two, ← powerResPrime_mul hP hP0 hPp hne hne]
    simpa using powerResPrime_one hP hP0 hPp
  have hp_pow : u ^ p = 1 := powerResPrime_pow_p (p := p) P (-1)
  obtain ⟨k, hk⟩ := hp_odd
  rw [hk, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one] at hp_pow
  exact hp_pow

lemma powerResPrime_zeta {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    powerResPrime (p := p) P (zetaO p K) = zetaO p K ^ ((Ideal.absNorm P - 1) / p) := by
  have hζ_not : zetaO p K ∉ P := fun h =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem P h ((zetaO_spec p K).isUnit hp.out.ne_zero))
  apply powerResPrime_eq_of_mk hP hP0 hPp hζ_not
  · refine ⟨⟨((Ideal.absNorm P - 1) / p) % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
    have hmod := Nat.div_add_mod ((Ideal.absNorm P - 1) / p) p
    conv_lhs => rw [← hmod, pow_add, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow, one_mul]
  · rw [map_pow]

lemma powerResPrime_gal {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ : 𝓞 K} (hγ : γ ∉ P) (σ : Gal(K/ℚ)) :
    (galRestrict ℤ ℚ K (𝓞 K) σ) (powerResPrime (p := p) P γ) =
      powerResPrime (p := p) (Ideal.map (galRestrict ℤ ℚ K (𝓞 K) σ) P)
        ((galRestrict ℤ ℚ K (𝓞 K) σ) γ) := by
  set e := galRestrict ℤ ℚ K (𝓞 K) σ
  have hP'_prime : (Ideal.map e P).IsPrime :=
    Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hP'_ne0 : Ideal.map e P ≠ ⊥ := by
    intro hbot
    apply hP0
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply e.injective
    rw [map_zero]
    exact (Submodule.eq_bot_iff _).mp hbot (e x) (Ideal.mem_map_of_mem e hx)
  have hmem_iff : ∀ x : 𝓞 K, e x ∈ Ideal.map e P ↔ x ∈ P := by
    intro x
    exact Ideal.mem_map_iff_of_surjective e e.surjective |> fun h => by
      rw [h]
      exact ⟨fun ⟨y, hy, hyx⟩ => (e.injective hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hP'p : (p : 𝓞 K) ∉ Ideal.map e P := by
    have : (p : 𝓞 K) = e (p : 𝓞 K) := (map_natCast e p).symm
    rw [this, hmem_iff]
    exact hPp
  have hγ' : e γ ∉ Ideal.map e P := by
    rwa [hmem_iff]
  have hnorm_eq : Ideal.absNorm (Ideal.map e P) = Ideal.absNorm P := by
    rw [← card_quot_eq_absNorm hP'_ne0, ← card_quot_eq_absNorm hP0]
    exact Nat.card_congr (Ideal.quotientEquiv P (Ideal.map e P) e.toRingEquiv rfl).toEquiv.symm
  obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P γ
  have hroot : ∃ r' : Fin p, e (powerResPrime (p := p) P γ) = zetaO p K ^ r'.val := by
    have hsmul : e (zetaO p K) = zetaO p K ^ (IsCyclotomicExtension.Rat.galEquivZMod p K σ).val.val := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [algebraMap_galRestrict_apply, map_pow, coe_zetaO]
      exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K σ (zetaK_spec p K).pow_eq_one
    rw [hr, map_pow, hsmul, ← pow_mul]
    refine ⟨⟨((IsCyclotomicExtension.Rat.galEquivZMod p K σ).val.val * r.val) % p,
      Nat.mod_lt _ hp.out.pos⟩, ?_⟩
    have hmod := Nat.div_add_mod ((IsCyclotomicExtension.Rat.galEquivZMod p K σ).val.val * r.val) p
    conv_lhs => rw [← hmod, pow_add, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow, one_mul]
  symm
  apply powerResPrime_eq_of_mk hP'_prime hP'_ne0 hP'p hγ' hroot
  rw [hnorm_eq]
  have hq : Ideal.Quotient.mk (Ideal.map e P) (e (powerResPrime (p := p) P γ)) =
      Ideal.quotientEquiv P (Ideal.map e P) e.toRingEquiv rfl
        (Ideal.Quotient.mk P (powerResPrime (p := p) P γ)) := rfl
  have hqγ : Ideal.Quotient.mk (Ideal.map e P) (e γ) =
      Ideal.quotientEquiv P (Ideal.map e P) e.toRingEquiv rfl
        (Ideal.Quotient.mk P γ) := rfl
  rw [hq, hqγ, powerResPrime_mk hP hP0 hPp hγ, map_pow]

/-- The p-th power residue symbol extended multiplicatively to nonzero ideals coprime to `p`. -/
noncomputable def powerRes (I : Ideal (𝓞 K)) (γ : 𝓞 K) : 𝓞 K :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => powerResPrime (p := p) P γ)).prod

lemma powerRes_exists_pow (I : Ideal (𝓞 K)) (γ : 𝓞 K) :
    ∃ r : Fin p, powerRes (p := p) I γ = zetaO p K ^ r.val := by
  unfold powerRes
  induction (UniqueFactorizationMonoid.normalizedFactors I) using Multiset.induction_on with
  | empty => exact ⟨⟨0, hp.out.pos⟩, by simp⟩
  | cons P s ih =>
    obtain ⟨r₁, hr₁⟩ := powerResPrime_exists_pow (p := p) P γ
    obtain ⟨r₂, hr₂⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, hr₁, hr₂, ← pow_add]
    refine ⟨⟨(r₁.val + r₂.val) % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
    have hmod := Nat.div_add_mod (r₁.val + r₂.val) p
    conv_lhs => rw [← hmod, pow_add, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow, one_mul]

lemma powerRes_pow_p (I : Ideal (𝓞 K)) (γ : 𝓞 K) :
    powerRes (p := p) I γ ^ p = 1 := by
  obtain ⟨r, hr⟩ := powerRes_exists_pow (p := p) I γ
  rw [hr, ← pow_mul, mul_comm, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow]

lemma powerRes_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    powerRes (p := p) P = powerResPrime (p := p) P := by
  ext γ
  unfold powerRes
  have hirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hP).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq]
  simp

lemma powerRes_mul_ideal {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (γ : 𝓞 K) :
    powerRes (p := p) (I * J) γ = powerRes (p := p) I γ * powerRes (p := p) J γ := by
  unfold powerRes
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

lemma powerRes_pow_ideal (I : Ideal (𝓞 K)) (n : ℕ) (γ : 𝓞 K) :
    powerRes (p := p) (I ^ n) γ = powerRes (p := p) I γ ^ n := by
  unfold powerRes
  rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.map_nsmul, Multiset.prod_nsmul]

lemma powerRes_pow_p_ideal (I : Ideal (𝓞 K)) (γ : 𝓞 K) :
    powerRes (p := p) (I ^ p) γ = 1 := by
  rw [powerRes_pow_ideal, powerRes_pow_p]

omit hp hK in
lemma mem_nf_props {I : Ideal (𝓞 K)} (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    {P : Ideal (𝓞 K)} (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    P.IsPrime ∧ P ≠ ⊥ ∧ (p : 𝓞 K) ∉ P := by
  have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hP0 : P ≠ ⊥ := hP_prime.ne_zero
  have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
  have hPI : I ≤ P := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  have hPp : (p : 𝓞 K) ∉ P := by
    intro hpP
    have hle : I ⊔ span {(p : 𝓞 K)} ≤ P := sup_le hPI ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
    rw [Ideal.isCoprime_iff_sup_eq.mp hIp] at hle
    exact hP_isPrime.ne_top (top_le_iff.mp hle)
  exact ⟨hP_isPrime, hP0, hPp⟩

lemma notMem_of_coprime_mem_nf {I : Ideal (𝓞 K)} {γ : 𝓞 K}
    (hIγ : IsCoprime I (span {γ}))
    {P : Ideal (𝓞 K)} (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    γ ∉ P := by
  have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
  have hPI : I ≤ P := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  intro hγP
  have hle : I ⊔ span {γ} ≤ P := sup_le hPI ((Ideal.span_singleton_le_iff_mem P).mpr hγP)
  rw [Ideal.isCoprime_iff_sup_eq.mp hIγ] at hle
  exact hP_isPrime.ne_top (top_le_iff.mp hle)

lemma powerRes_mul_arg {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    {γ₁ γ₂ : 𝓞 K} (hγ₁ : IsCoprime I (span {γ₁})) (hγ₂ : IsCoprime I (span {γ₂})) :
    powerRes (p := p) I (γ₁ * γ₂) = powerRes (p := p) I γ₁ * powerRes (p := p) I γ₂ := by
  unfold powerRes
  rw [← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
  exact powerResPrime_mul hP_pr hP0 hPp
    (notMem_of_coprime_mem_nf hγ₁ hP) (notMem_of_coprime_mem_nf hγ₂ hP)

lemma powerRes_prod_arg {ι : Type*} (s : Finset ι) {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)})) (f : ι → 𝓞 K)
    (hf : ∀ i ∈ s, IsCoprime I (span {f i})) :
    powerRes (p := p) I (∏ i ∈ s, f i) = ∏ i ∈ s, powerRes (p := p) I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    unfold powerRes
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
    exact powerResPrime_one hP_pr hP0 hPp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a : IsCoprime I (span {f a}) := hf a (Finset.mem_insert_self a s)
    have hf_s : IsCoprime I (span {∏ i ∈ s, f i}) := by
      rw [← Ideal.prod_span_singleton]
      exact IsCoprime.prod_right fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [powerRes_mul_arg hIp hf_a hf_s, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma powerRes_pow_arg {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    {γ : 𝓞 K} (hγ : IsCoprime I (span {γ})) (n : ℕ) :
    powerRes (p := p) I (γ ^ n) = powerRes (p := p) I γ ^ n := by
  simpa using powerRes_prod_arg (Finset.range n) hIp (fun _ => γ) (fun _ _ => hγ)

lemma powerRes_neg_one (hp_odd : Odd p) {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)})) :
    powerRes (p := p) I (-1) = 1 := by
  unfold powerRes
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
  exact powerResPrime_neg_one hp_odd hP_pr hP0 hPp

lemma powerRes_congr {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    {γ₁ γ₂ : 𝓞 K} (hγ₁ : IsCoprime I (span {γ₁})) (hsub : γ₁ - γ₂ ∈ I) :
    powerRes (p := p) I γ₁ = powerRes (p := p) I γ₂ := by
  unfold powerRes
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
  have hPI : I ≤ P := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact powerResPrime_congr hP_pr hP0 hPp (notMem_of_coprime_mem_nf hγ₁ hP) (hPI hsub)

lemma powerRes_gal {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥)
    (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    {γ : 𝓞 K} (hγ : IsCoprime I (span {γ})) (σ : Gal(K/ℚ)) :
    (galRestrict ℤ ℚ K (𝓞 K) σ) (powerRes (p := p) I γ) =
      powerRes (p := p) (Ideal.map (galRestrict ℤ ℚ K (𝓞 K) σ) I)
        ((galRestrict ℤ ℚ K (𝓞 K) σ) γ) := by
  set e := galRestrict ℤ ℚ K (𝓞 K) σ
  have hmap_nf : UniqueFactorizationMonoid.normalizedFactors (Ideal.map e I) =
      (UniqueFactorizationMonoid.normalizedFactors I).map (Ideal.map e) := by
    have hprod : ((UniqueFactorizationMonoid.normalizedFactors I).map (Ideal.map e)).prod =
        Ideal.map e I := by
      have h1 := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
      conv_rhs => rw [← h1]
      clear h1 hI0 hIp hγ
      induction (UniqueFactorizationMonoid.normalizedFactors I) using Multiset.induction_on with
      | empty => simp [Ideal.map_top]
      | cons P s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Ideal.map_mul, ih]
    have hprime : ∀ Q ∈ (UniqueFactorizationMonoid.normalizedFactors I).map (Ideal.map e), Prime Q := by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hQ
      have hP_pr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_pr
      have hQ_isPrime : (Ideal.map e P).IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
      have hQ0 : Ideal.map e P ≠ ⊥ := by
        intro hbot
        apply hP_pr.ne_zero
        rw [Ideal.zero_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        apply e.injective
        rw [map_zero]
        exact (Submodule.eq_bot_iff _).mp hbot (e x) (Ideal.mem_map_of_mem e hx)
      exact Ideal.prime_of_isPrime hQ0 hQ_isPrime
    have hrel := UniqueFactorizationMonoid.factors_unique
      (fun Q hQ => UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ)
      (fun Q hQ => (hprime Q hQ).irreducible)
      (by
        have hI'_ne0 : Ideal.map e I ≠ ⊥ := by
          intro hbot
          apply hI0
          rw [Submodule.eq_bot_iff]
          intro x hx
          apply e.injective
          rw [map_zero]
          exact (Submodule.eq_bot_iff _).mp hbot (e x) (Ideal.mem_map_of_mem e hx)
        rw [hprod]
        exact UniqueFactorizationMonoid.prod_normalizedFactors hI'_ne0)
    have hrel_eq : ∀ s t : Multiset (Ideal (𝓞 K)), Multiset.Rel Associated s t → s = t := by
      intro s t h
      induction h with
      | zero => rfl
      | cons hab _ ih => rw [associated_iff_eq.mp hab, ih]
    exact hrel_eq _ _ hrel
  unfold powerRes
  rw [hmap_nf, Multiset.map_map, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
  exact powerResPrime_gal hP_pr hP0 hPp (notMem_of_coprime_mem_nf hγ hP) σ

omit hp hK in
lemma isCoprime_span_two_span_p (hp_odd : Odd p) :
    IsCoprime (span {(2 : 𝓞 K)}) (span {(p : 𝓞 K)}) := by
  rw [Ideal.isCoprime_span_singleton_iff]
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    rw [Int.prime_two.coprime_iff_not_dvd]
    intro h
    obtain ⟨k, hk⟩ := hp_odd
    have : (2 : ℤ) ∣ 2 * (k : ℤ) + 1 := by exact_mod_cast hk ▸ h
    omega
  obtain ⟨r, s, hrs⟩ := hcop
  exact ⟨r, s, by exact_mod_cast hrs⟩

lemma powerRes_two_int (hp_odd : Odd p) {y : ℤ} (hy : ¬ ((2 : ℤ) ∣ y)) :
    powerRes (p := p) (span {(2 : 𝓞 K)}) (y : 𝓞 K) = 1 := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let τ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm (-1)
  set e := galRestrict ℤ ℚ K (𝓞 K) τ
  have h2_ne0 : span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  have hcop_2p := isCoprime_span_two_span_p (K := K) hp_odd
  have hcop_2y : IsCoprime (span {(2 : 𝓞 K)}) (span {(y : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    obtain ⟨r, s, hrs⟩ := Int.prime_two.coprime_iff_not_dvd.mpr hy
    exact ⟨r, s, by exact_mod_cast hrs⟩
  have hgal : e (powerRes (p := p) (span {(2 : 𝓞 K)}) (y : 𝓞 K)) =
      powerRes (p := p) (Ideal.map e (span {(2 : 𝓞 K)})) (e (y : 𝓞 K)) :=
    powerRes_gal h2_ne0 hcop_2p hcop_2y τ
  have hmap2 : Ideal.map e (span {(2 : 𝓞 K)}) = span {(2 : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hmapy : e (y : 𝓞 K) = (y : 𝓞 K) := map_intCast e y
  rw [hmap2, hmapy] at hgal
  obtain ⟨r, hr⟩ := powerRes_exists_pow (p := p) (span {(2 : 𝓞 K)}) (y : 𝓞 K)
  have heζ : e (zetaO p K) = zetaO p K ^ (p - 1) := by
    have h1 : e (zetaO p K) = zetaO p K ^ (IsCyclotomicExtension.Rat.galEquivZMod p K τ).val.val := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [algebraMap_galRestrict_apply, map_pow, coe_zetaO]
      exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K τ (zetaK_spec p K).pow_eq_one
    have h2 : (IsCyclotomicExtension.Rat.galEquivZMod p K τ).val.val = p - 1 := by
      simp only [τ, MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
      have hp1 : 0 < p := hp.out.pos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
      simp [ZMod.val_neg_one]
    rwa [h2] at h1
  set u := powerRes (p := p) (span {(2 : 𝓞 K)}) (y : 𝓞 K)
  have hinv : e u * u = 1 := by
    rw [hr, map_pow, heζ, ← pow_mul, ← pow_add]
    have hsum : (p - 1) * r.val + r.val = p * r.val := by
      have hp1 : 1 ≤ p := hp.out.one_le
      zify [hp1]; ring
    rw [hsum, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow]
  rw [hgal, ← pow_two] at hinv
  have hp_pow : u ^ p = 1 := powerRes_pow_p (p := p) (span {(2 : 𝓞 K)}) (y : 𝓞 K)
  obtain ⟨k, hk⟩ := hp_odd
  rw [hk, pow_add, pow_mul, hinv, one_pow, one_mul, pow_one] at hp_pow
  exact hp_pow

lemma powerRes_two_zeta (hp_odd : Odd p) :
    powerRes (p := p) (span {(2 : 𝓞 K)}) (zetaO p K) =
      zetaO p K ^ ((2 ^ (p - 1) - 1) / p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_ndvd : ¬ 2 ∣ p := by
    intro h
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have h2_ne0 : span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  have hcop_2p := isCoprime_span_two_span_p (K := K) hp_odd
  set nf := UniqueFactorizationMonoid.normalizedFactors (span {(2 : 𝓞 K)})
  set f : ℕ := orderOf (2 : ZMod p)
  have hf_dvd : p ∣ 2 ^ f - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hpow : (2 : ZMod p) ^ f = 1 := pow_orderOf_eq_one (2 : ZMod p)
    have h1le : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by norm_num)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  have hP_norm : ∀ P ∈ nf, Ideal.absNorm P = 2 ^ f := by
    intro P hP
    obtain ⟨hP_pr, hP0, -⟩ := mem_nf_props hcop_2p hP
    have hP_le : span {(2 : 𝓞 K)} ≤ P :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have : P.IsPrime := hP_pr
    have hP_over : P.LiesOver (span {(2 : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime 2)
        (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_ofNat]
      exact hP_le (Ideal.subset_span rfl)
    have : P.LiesOver (span {(2 : ℤ)}) := hP_over
    have : P.IsMaximal := hP_pr.isMaximal hP0
    have hdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 2 K P h2_ndvd
    rw [← Ideal.pow_inertiaDeg 2 P, hdeg]
    norm_num [f]
  have hcard_mul : f * nf.card = p - 1 := by
    have hnorm_prod : Ideal.absNorm (span {(2 : 𝓞 K)}) = (nf.map Ideal.absNorm).prod := by
      have h1 := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h2_ne0)
      conv_lhs => rw [← h1]
      exact map_multiset_prod Ideal.absNorm nf
    have hnorm2 : Ideal.absNorm (span {(2 : 𝓞 K)}) = 2 ^ (p - 1) := by
      rw [Ideal.absNorm_span_singleton]
      have hfin : Module.finrank ℚ K = p - 1 := by
        rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
      have hnormZ : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ (p - 1) := by
        have h1 : (Algebra.norm ℤ (2 : 𝓞 K) : ℚ) = Algebra.norm ℚ (algebraMap ℚ K 2) := by
          convert Algebra.coe_norm_int (K := K) (2 : 𝓞 K)
          simp [map_ofNat]
        rw [Algebra.norm_algebraMap (R := ℚ) (S := K) (2 : ℚ), hfin] at h1
        exact_mod_cast h1
      rw [hnormZ]
      simp
    have hmap_const : nf.map Ideal.absNorm = Multiset.replicate nf.card (2 ^ f) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
      exact hP_norm P hP
    rw [hnorm2, hmap_const, Multiset.prod_replicate, ← pow_mul] at hnorm_prod
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnorm_prod).symm
  have hval : powerRes (p := p) (span {(2 : 𝓞 K)}) (zetaO p K) =
      zetaO p K ^ (nf.card * ((2 ^ f - 1) / p)) := by
    unfold powerRes
    have hmap : nf.map (fun P => powerResPrime (p := p) P (zetaO p K)) =
        Multiset.replicate nf.card (zetaO p K ^ ((2 ^ f - 1) / p)) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hcop_2p hP
      rw [powerResPrime_zeta hP_pr hP0 hPp, hP_norm P hP]
    rw [hmap, Multiset.prod_replicate, ← pow_mul, mul_comm]
  rw [hval]
  set m : ℕ := (2 ^ f - 1) / p
  have h2f_eq : 2 ^ f = 1 + p * m := by
    have h1le : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by norm_num)
    have hm : p * m = 2 ^ f - 1 := Nat.mul_div_cancel' hf_dvd
    omega
  have hbinom : ∀ n : ℕ, (1 + p * m) ^ n ≡ 1 + n * (p * m) [MOD p ^ 2] := by
    intro n
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      have h1 : (1 + p * m) ^ (n + 1) = (1 + p * m) ^ n * (1 + p * m) := pow_succ _ _
      rw [h1]
      refine (ih.mul_right (1 + p * m)).trans ?_
      change ((1 + n * (p * m)) * (1 + p * m)) % p ^ 2 = (1 + (n + 1) * (p * m)) % p ^ 2
      have hexp : (1 + n * (p * m)) * (1 + p * m) =
          (1 + (n + 1) * (p * m)) + p ^ 2 * (n * m * m) := by ring
      rw [hexp, Nat.add_mul_mod_self_left]
  have h2p1_eq : 2 ^ (p - 1) = (1 + p * m) ^ nf.card := by
    rw [← h2f_eq, ← pow_mul, hcard_mul]
  have hmod_p2 : 2 ^ (p - 1) ≡ 1 + nf.card * (p * m) [MOD p ^ 2] := by
    rw [h2p1_eq]; exact hbinom nf.card
  have h2p1_dvd : p ∣ 2 ^ (p - 1) - 1 := by
    have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hmod_p : 2 ^ (p - 1) ≡ 1 + nf.card * (p * m) [MOD p] :=
      hmod_p2.of_dvd (dvd_pow_self p (by norm_num : 2 ≠ 0))
    have hmod1 : 2 ^ (p - 1) % p = 1 % p := by
      have : (1 + nf.card * (p * m)) % p = 1 % p := by
        rw [show 1 + nf.card * (p * m) = 1 + p * (nf.card * m) by ring, Nat.add_mul_mod_self_left]
      exact hmod_p.trans this
    have hp1 : 1 < p := hp.out.one_lt
    rw [Nat.mod_eq_of_lt hp1] at hmod1
    exact ⟨2 ^ (p - 1) / p, by
      have hdiv := Nat.div_add_mod (2 ^ (p - 1)) p
      omega⟩
  have hmod_div : nf.card * m ≡ (2 ^ (p - 1) - 1) / p [MOD p] := by
    have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h2 : 1 + p * ((2 ^ (p - 1) - 1) / p) = 2 ^ (p - 1) := by
      have := Nat.mul_div_cancel' h2p1_dvd
      omega
    have h4 : 1 + p * ((2 ^ (p - 1) - 1) / p) ≡ 1 + p * (nf.card * m) [MOD p ^ 2] := by
      rw [h2, show p * (nf.card * m) = nf.card * (p * m) by ring]
      exact hmod_p2
    have h3 : p * ((2 ^ (p - 1) - 1) / p) ≡ p * (nf.card * m) [MOD p * p] := by
      simpa [pow_two] using Nat.ModEq.add_left_cancel' 1 h4
    exact ((Nat.ModEq.mul_left_cancel_iff' hp.out.ne_zero).mp h3).symm
  have hord := (zetaO_spec p K).eq_orderOf
  rw [((zetaO_spec p K).isOfFinOrder hp.out.ne_zero).pow_eq_pow_iff_modEq]
  rwa [← hord]

/-! ### Section 3A: Jacobi-Sum Product PhiPrime, Congruence mod λ², Norm, and Frobenius mod 2 -/

open Classical in
/-- The p-th power residue character on `𝓞 K ⧸ P` with values in `𝓞 K`. -/
noncomputable def charPrime (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    MulChar (𝓞 K ⧸ P) (𝓞 K) :=
  letI : P.IsMaximal := hP.isMaximal hP0
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  { toFun := fun x => if x = 0 then 0 else powerResPrime (p := p) P (Quotient.out x)
    map_one' := by
      have h10 : (1 : 𝓞 K ⧸ P) ≠ 0 := one_ne_zero
      simp only [h10, ↓reduceIte]
      have hsub : Quotient.out (1 : 𝓞 K ⧸ P) - 1 ∈ P := by
        rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, map_one]
      have h1not : (1 : 𝓞 K) ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
      have hout : Quotient.out (1 : 𝓞 K ⧸ P) ∉ P := by
        intro h
        apply h1not
        have : (1 : 𝓞 K) = Quotient.out (1 : 𝓞 K ⧸ P) - (Quotient.out (1 : 𝓞 K ⧸ P) - 1) := by ring
        rw [this]; exact P.sub_mem h hsub
      rw [powerResPrime_congr hP hP0 hPp hout hsub, powerResPrime_one hP hP0 hPp]
    map_mul' := fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
          simp only [hxy, hx, hy, ↓reduceIte]
          have hx_out : Quotient.out x ∉ P := by
            intro h; apply hx
            rw [← Ideal.Quotient.mk_out x, Ideal.Quotient.eq_zero_iff_mem]; exact h
          have hy_out : Quotient.out y ∉ P := by
            intro h; apply hy
            rw [← Ideal.Quotient.mk_out y, Ideal.Quotient.eq_zero_iff_mem]; exact h
          have hxy_out : Quotient.out (x * y) ∉ P := by
            intro h; apply hxy
            rw [← Ideal.Quotient.mk_out (x * y), Ideal.Quotient.eq_zero_iff_mem]; exact h
          have hsub : Quotient.out (x * y) - Quotient.out x * Quotient.out y ∈ P := by
            rw [← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out,
              Ideal.Quotient.mk_out]
          rw [powerResPrime_congr hP hP0 hPp hxy_out hsub,
            powerResPrime_mul hP hP0 hPp hx_out hy_out]
    map_nonunit' := fun x hx => by
      have hx0 : x = 0 := by
        by_contra hne
        exact hx (isUnit_iff_ne_zero.mpr hne)
      simp [hx0] }

lemma charPrime_apply_mk {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) {γ : 𝓞 K} (hγ : γ ∉ P) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    charPrime (p := p) P hP hP0 hPp (Ideal.Quotient.mk P γ) = powerResPrime (p := p) P γ := by
  classical
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hne : Ideal.Quotient.mk P γ ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  change (if Ideal.Quotient.mk P γ = 0 then 0
    else powerResPrime (p := p) P (Quotient.out (Ideal.Quotient.mk P γ))) = _
  simp only [hne, ↓reduceIte]
  have hsub : Quotient.out (Ideal.Quotient.mk P γ) - γ ∈ P := by
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  have hout : Quotient.out (Ideal.Quotient.mk P γ) ∉ P := by
    intro h; apply hne
    rw [← Ideal.Quotient.mk_out (Ideal.Quotient.mk P γ), Ideal.Quotient.eq_zero_iff_mem]; exact h
  exact powerResPrime_congr hP hP0 hPp hout hsub

lemma charPrime_pow_p {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    charPrime (p := p) P hP hP0 hPp ^ p = 1 := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  ext x
  rw [MulChar.pow_apply' _ hp.out.ne_zero, MulChar.one_apply x.isUnit]
  obtain ⟨γ, hγ_eq⟩ := Ideal.Quotient.mk_surjective (x : 𝓞 K ⧸ P)
  have hγ : γ ∉ P := by
    intro h
    exact x.ne_zero (hγ_eq ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr h)
  rw [← hγ_eq, charPrime_apply_mk hP hP0 hPp hγ, powerResPrime_pow_p]

lemma charPrime_neg_one (hp_odd : Odd p) {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    charPrime (p := p) P hP hP0 hPp (-1) = 1 := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hne : (-1 : 𝓞 K) ∉ P := fun h =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem P (P.neg_mem h |> fun h' => by simpa using h') isUnit_one)
  have heq : (-1 : 𝓞 K ⧸ P) = Ideal.Quotient.mk P (-1) := by simp
  rw [heq, charPrime_apply_mk hP hP0 hPp hne, powerResPrime_neg_one hp_odd hP hP0 hPp]

lemma charPrime_exists_pow_ne_one {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    ∃ x : 𝓞 K ⧸ P, x ≠ 0 ∧ charPrime (p := p) P hP hP0 hPp x ≠ 1 ∧
      ∃ r : Fin p, r.val ≠ 0 ∧ charPrime (p := p) P hP hP0 hPp x = zetaO p K ^ r.val := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  let : DecidableEq (𝓞 K ⧸ P) := Classical.decEq _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 K ⧸ P)ˣ)
  have hord : orderOf g = Ideal.absNorm P - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0]
  have hdvd := dvd_absNorm_sub_one hP hP0 hPp
  have hpos : 0 < Ideal.absNorm P - 1 := by
    have : 1 < Ideal.absNorm P := by
      rw [← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega
  have hlt : (Ideal.absNorm P - 1) / p < orderOf g := by
    rw [hord]
    exact Nat.div_lt_self hpos hp.out.one_lt
  have hdiv_pos : 0 < (Ideal.absNorm P - 1) / p :=
    Nat.div_pos (Nat.le_of_dvd hpos hdvd) hp.out.pos
  have hgpow_ne1 : (g : 𝓞 K ⧸ P) ^ ((Ideal.absNorm P - 1) / p) ≠ 1 := by
    intro h
    have hgu : g ^ ((Ideal.absNorm P - 1) / p) = 1 := Units.ext (by simpa using h)
    exact Nat.not_lt.mpr (Nat.le_of_dvd hdiv_pos (orderOf_dvd_of_pow_eq_one hgu)) hlt
  obtain ⟨γ, hγ_eq⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 K ⧸ P)
  have hγ : γ ∉ P := by
    intro h
    have : (g : 𝓞 K ⧸ P) = 0 := by rw [← hγ_eq, Ideal.Quotient.eq_zero_iff_mem]; exact h
    exact g.ne_zero this
  refine ⟨(g : 𝓞 K ⧸ P), g.ne_zero, ?_, ?_⟩
  · intro h1
    rw [← hγ_eq, charPrime_apply_mk hP hP0 hPp hγ] at h1
    have hmk := powerResPrime_mk hP hP0 hPp hγ
    rw [h1, map_one, hγ_eq] at hmk
    exact hgpow_ne1 hmk.symm
  · obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P γ
    refine ⟨r, ?_, by rw [← hγ_eq, charPrime_apply_mk hP hP0 hPp hγ, hr]⟩
    intro hr0
    have hmk := powerResPrime_mk hP hP0 hPp hγ
    rw [hr, hr0, pow_zero, map_one, hγ_eq] at hmk
    exact hgpow_ne1 hmk.symm

lemma charPrime_comp_pow_ne_one {E : Type*} [CommRing E] [IsDomain E]
    (f : 𝓞 K →+* E) (hfζ : f (zetaO p K) ≠ 1)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hPp : (p : 𝓞 K) ∉ P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    ((charPrime (p := p) P hP hP0 hPp).ringHomComp f) ^ k ≠ 1 := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  obtain ⟨x, hx0, -, r, hr0, hrx⟩ := charPrime_exists_pow_ne_one hP hP0 hPp
  intro h1
  have hx1 := congrArg (fun χ => χ x) h1
  rw [MulChar.pow_apply' _ (by omega), MulChar.ringHomComp_apply, hrx, map_pow, ← pow_mul,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)] at hx1
  have hf_prim : IsPrimitiveRoot (f (zetaO p K)) p := by
    have hpow : f (zetaO p K) ^ p = 1 := by rw [← map_pow, (zetaO_spec p K).pow_eq_one, map_one]
    rw [IsPrimitiveRoot.iff_orderOf]
    exact ((Nat.Prime.dvd_iff_eq hp.out (orderOf_eq_one_iff.not.mpr hfζ)).mp
      (orderOf_dvd_of_pow_eq_one hpow)).symm
  have hdvd : p ∣ r.val * k := hf_prim.dvd_of_pow_eq_one _ hx1
  rcases hp.out.dvd_mul.mp hdvd with hpr | hpk
  · exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) r.isLt hpr
  · exact Nat.not_dvd_of_pos_of_lt (by omega) hkp hpk

open Classical in
/-- The Stickelberger element `Φ(P) = N(P) * ∏_{k=1}^{p-2} J(χ_P, χ_P^k) ∈ 𝓞 K`. -/
noncomputable def PhiPrime (P : Ideal (𝓞 K)) : 𝓞 K :=
  if h : P.IsPrime ∧ P ≠ ⊥ ∧ (p : 𝓞 K) ∉ P ∧ (2 : 𝓞 K) ∉ P then
    letI : P.IsMaximal := h.1.isMaximal h.2.1
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    haveI : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient h.2.1
    letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
    let χ := charPrime (p := p) P h.1 h.2.1 h.2.2.1
    (Ideal.absNorm P : 𝓞 K) * ∏ k ∈ Finset.Ico 1 (p - 1), jacobiSum χ (χ ^ k)
  else 1

lemma PhiPrime_eq {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P)
    [Fintype (𝓞 K ⧸ P)] :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    PhiPrime (p := p) P =
      (Ideal.absNorm P : 𝓞 K) *
        ∏ k ∈ Finset.Ico 1 (p - 1),
          jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k) := by
  unfold PhiPrime
  split_ifs with h
  · dsimp only
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    simp only [jacobiSum]
    congr 1
    ext x
    simp
  · exact absurd ⟨hP, hP0, hPp, hP2⟩ h

lemma gaussSum_pow_p_eq_PhiPrime (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P)
    [Fintype (𝓞 K ⧸ P)]
    {E : Type*} [CommRing E] [IsDomain E]
    (f : 𝓞 K →+* E) (hfζ : f (zetaO p K) ≠ 1)
    (ψ : AddChar (𝓞 K ⧸ P) E) (hψ : ψ.IsPrimitive) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    f (PhiPrime (p := p) P) =
      gaussSum ((charPrime (p := p) P hP hP0 hPp).ringHomComp f) ψ ^ p := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  set χ := charPrime (p := p) P hP hP0 hPp
  set χ' := χ.ringHomComp f
  have hχ'_pow_p : χ' ^ p = 1 := by
    ext x
    rw [MulChar.pow_apply' _ hp.out.ne_zero, MulChar.one_apply x.isUnit]
    change f (χ x) ^ p = 1
    rw [← map_pow, ← MulChar.pow_apply' χ hp.out.ne_zero, charPrime_pow_p hP hP0 hPp,
      MulChar.one_apply x.isUnit, map_one]
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hp_odd
    have := hp.out.two_le
    omega
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ p - 1 →
      gaussSum χ' ψ ^ m = (∏ k ∈ Finset.Ico 1 m, jacobiSum χ' (χ' ^ k)) * gaussSum (χ' ^ m) ψ := by
    intro m hm1 hmp
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1' : 1 ≤ m := by omega
        have hmp' : m ≤ p - 1 := by omega
        have hne1 : χ' ^ m * χ' ≠ 1 := by
          rw [← pow_succ]
          exact charPrime_comp_pow_ne_one f hfζ hP hP0 hPp (by omega) (by omega)
        have hstep := jacobiSum_mul_nontrivial hne1 ψ
        rw [← pow_succ] at hstep
        rw [pow_succ, ih hm1' hmp', mul_assoc, ← hstep, Finset.prod_Ico_succ_top hm1',
          jacobiSum_comm (χ' ^ m) χ']
        ring
  have hpm1 := hind (p - 1) (by omega) le_rfl
  have hinv : χ' ^ (p - 1) = χ'⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hχ'_pow_p]
  have hχ'1 : χ' ≠ 1 := by
    simpa using charPrime_comp_pow_ne_one f hfζ hP hP0 hPp le_rfl hp.out.one_lt
  have hprod_last : gaussSum (χ' ^ (p - 1)) ψ * gaussSum χ' ψ = (Ideal.absNorm P : E) := by
    rw [hinv, mul_comm, ← mul_gaussSum_inv_eq_gaussSum χ'⁻¹, mul_left_comm,
      gaussSum_mul_gaussSum_eq_card hχ'1 hψ, MulChar.inv_apply', inv_neg_one]
    have hneg1 : χ' (-1) = 1 := by
      rw [MulChar.ringHomComp_apply, charPrime_neg_one hp_odd hP hP0 hPp, map_one]
    rw [hneg1, one_mul, ← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0]
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  conv_rhs => rw [hp_eq, pow_succ]
  rw [hpm1, mul_assoc, hprod_last, mul_comm]
  rw [PhiPrime_eq hP hP0 hPp hP2, map_mul, map_natCast, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have hpow_comp : (χ ^ k).ringHomComp f = χ' ^ k := by
    ext x
    by_cases hk0 : k = 0
    · subst hk0; simp [χ']
    · simp [χ', MulChar.pow_apply' _ hk0]
  rw [← jacobiSum_ringHomComp, hpow_comp]

lemma lamO_sq_dvd_PhiPrime_add_one (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P) :
    lamO p K ^ 2 ∣ PhiPrime (p := p) P + 1 := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  rw [PhiPrime_eq hP hP0 hPp hP2]
  have hlam2_p : lamO p K ^ 2 ∣ (p : 𝓞 K) := by
    have hass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (zetaK_spec p K)
    exact dvd_trans (pow_dvd_pow (lamO p K) (by omega : 2 ≤ p - 1))
      (by simpa only [lamO, zetaO] using hass.dvd)
  have hnorm_mod : lamO p K ^ 2 ∣ (Ideal.absNorm P : 𝓞 K) - 1 := by
    have hdvd := dvd_absNorm_sub_one hP hP0 hPp
    obtain ⟨m, hm⟩ := hdvd
    have h1le : 1 ≤ Ideal.absNorm P := by
      rw [← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card]; exact Fintype.card_pos
    have heq : (Ideal.absNorm P : 𝓞 K) - 1 = (p : 𝓞 K) * (m : 𝓞 K) := by
      have : Ideal.absNorm P = 1 + p * m := by omega
      rw [this]; push_cast; ring
    rw [heq]
    exact dvd_mul_of_dvd_left hlam2_p _
  have hJ_mod : ∀ k ∈ Finset.Ico 1 (p - 1),
      lamO p K ^ 2 ∣
        jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k) - (-1) := by
    intro k _
    have hχp := charPrime_pow_p hP hP0 hPp
    have hχkp : (charPrime (p := p) P hP hP0 hPp ^ k) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hχp, one_pow]
    have hcard_dvd : p ∣ Fintype.card (𝓞 K ⧸ P) - 1 := by
      rw [← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0]
      exact dvd_absNorm_sub_one hP hP0 hPp
    obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (by omega : 2 < p)
      hχp hχkp hcard_dvd (zetaO_spec p K)
    refine ⟨z, ?_⟩
    rw [hz]
    simp only [lamO]
    ring
  -- Product of elements ≡ -1 mod lamO^2 over Finset.Ico 1 (p - 1) is ≡ (-1)^(p-2) = -1
  have hprod_mod : ∀ s : Finset ℕ, (∀ k ∈ s, lamO p K ^ 2 ∣
      jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k) - (-1)) →
      lamO p K ^ 2 ∣
        (∏ k ∈ s, jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k)) -
          (-1 : 𝓞 K) ^ s.card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ' (-1 : 𝓞 K) s.card]
      have ha' := hs a (Finset.mem_insert_self a s)
      have hs' := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
      set A := jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ a)
      set B := ∏ k ∈ s, jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k)
      have hdecomp : A * B - (-1) * (-1 : 𝓞 K) ^ s.card =
          (A - (-1)) * B + (-1) * (B - (-1 : 𝓞 K) ^ s.card) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ha' B) (dvd_mul_of_dvd_right hs' (-1))
  have hpm := hprod_mod (Finset.Ico 1 (p - 1)) hJ_mod
  have hcard_ico : (Finset.Ico 1 (p - 1)).card = p - 2 := by
    rw [Nat.card_Ico]; omega
  have hodd_p2 : Odd (p - 2) := by
    obtain ⟨m, hm⟩ := hp_odd
    exact ⟨m - 1, by omega⟩
  rw [hcard_ico, hodd_p2.neg_one_pow] at hpm
  set B := ∏ k ∈ Finset.Ico 1 (p - 1),
    jacobiSum (charPrime (p := p) P hP hP0 hPp) (charPrime (p := p) P hP hP0 hPp ^ k)
  have hdecomp : (Ideal.absNorm P : 𝓞 K) * B + 1 =
      ((Ideal.absNorm P : 𝓞 K) - 1) * B + (B - (-1)) := by ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_left hnorm_mod B) hpm

lemma norm_embed_PhiPrime_sq (hp5 : 5 ≤ p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P) (φ : K →+* ℂ) :
    ‖φ (algebraMap (𝓞 K) K (PhiPrime (p := p) P))‖ ^ 2 = (Ideal.absNorm P : ℝ) ^ p := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  set f : 𝓞 K →+* ℂ := φ.comp (algebraMap (𝓞 K) K)
  have hf_inj : Function.Injective f :=
    φ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hfζ : f (zetaO p K) ≠ 1 := by
    intro h
    have h1 : zetaO p K = 1 := hf_inj (by simpa using h)
    exact (zetaO_spec p K).ne_one hp.out.one_lt h1
  set χ := charPrime (p := p) P hP hP0 hPp
  set χℂ := χ.ringHomComp f
  have hchar_ne : ringChar ℂ ≠ ringChar (𝓞 K ⧸ P) := by
    rw [ringChar.eq_zero]
    obtain ⟨_, hq_pr, _⟩ := FiniteField.card (𝓞 K ⧸ P) (ringChar (𝓞 K ⧸ P))
    exact hq_pr.ne_zero.symm
  have hJ_norm : ∀ k ∈ Finset.Ico 1 (p - 1),
      ‖f (jacobiSum χ (χ ^ k))‖ ^ 2 = (Ideal.absNorm P : ℝ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hχ1 : χℂ ≠ 1 := by
      simpa using charPrime_comp_pow_ne_one f hfζ hP hP0 hPp le_rfl hp.out.one_lt
    have hχk1 : χℂ ^ k ≠ 1 :=
      charPrime_comp_pow_ne_one f hfζ hP hP0 hPp hk.1 (by omega)
    have hχk1' : χℂ * χℂ ^ k ≠ 1 := by
      rw [← pow_succ']
      exact charPrime_comp_pow_ne_one f hfζ hP hP0 hPp (by omega) (by omega)
    have hmul := jacobiSum_mul_jacobiSum_inv hchar_ne hχ1 hχk1 hχk1'
    have hstar_apply : ∀ (ψ : MulChar (𝓞 K ⧸ P) ℂ) (x : 𝓞 K ⧸ P),
        star (ψ x) = ψ⁻¹ x := fun ψ x => MulChar.star_apply' ψ x
    have hstarJ : star (jacobiSum χℂ (χℂ ^ k)) = jacobiSum χℂ⁻¹ (χℂ ^ k)⁻¹ := by
      simp only [jacobiSum, star_sum, star_mul, hstar_apply]
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _
    have hJ_eq : f (jacobiSum χ (χ ^ k)) = jacobiSum χℂ (χℂ ^ k) := by
      have hpow_comp : (χ ^ k).ringHomComp f = χℂ ^ k := by
        ext x
        simp [χℂ, MulChar.pow_apply' _ (by omega : k ≠ 0)]
      rw [← jacobiSum_ringHomComp, hpow_comp]
    rw [hJ_eq]
    have hsq : (‖jacobiSum χℂ (χℂ ^ k)‖ ^ 2 : ℂ) =
        jacobiSum χℂ (χℂ ^ k) * star (jacobiSum χℂ (χℂ ^ k)) := by
      rw [RCLike.star_def, Complex.mul_conj']
    rw [hstarJ, hmul, ← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0] at hsq
    exact_mod_cast hsq
  have hPhi : φ (algebraMap (𝓞 K) K (PhiPrime (p := p) P)) = f (PhiPrime (p := p) P) := rfl
  rw [hPhi, PhiPrime_eq hP hP0 hPp hP2, map_mul, map_natCast, map_prod, norm_mul, mul_pow,
    Complex.norm_natCast, norm_prod, ← Finset.prod_pow]
  rw [Finset.prod_congr rfl hJ_norm, Finset.prod_const, Nat.card_Ico]
  rw [← pow_add]
  congr 1
  omega

lemma PhiPrime_notMem_and_powerRes_two (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P) :
    IsCoprime (span {PhiPrime (p := p) P}) (span {(2 : 𝓞 K)}) ∧
      powerRes (p := p) (span {(2 : 𝓞 K)}) (PhiPrime (p := p) P) =
        powerResPrime (p := p) P 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_ndvd : ¬ 2 ∣ p := by
    intro h; obtain ⟨k, hk⟩ := hp_odd; omega
  have h2_ne0 : span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  have hcop_2p := isCoprime_span_two_span_p (K := K) hp_odd
  set nf := UniqueFactorizationMonoid.normalizedFactors (span {(2 : 𝓞 K)})
  set d : ℕ := orderOf (2 : ZMod p)
  have hd_dvd : p ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hpow : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  have hQ_norm : ∀ Q ∈ nf, Ideal.absNorm Q = 2 ^ d := by
    intro Q hQ
    obtain ⟨hQ_pr, hQ0, -⟩ := mem_nf_props hcop_2p hQ
    have hQ_le : span {(2 : 𝓞 K)} ≤ Q :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
    have : Q.IsPrime := hQ_pr
    have hQ_over : Q.LiesOver (span {(2 : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime 2)
        (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_ofNat]
      exact hQ_le (Ideal.subset_span rfl)
    have : Q.LiesOver (span {(2 : ℤ)}) := hQ_over
    have : Q.IsMaximal := hQ_pr.isMaximal hQ0
    have hdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 2 K Q h2_ndvd
    rw [← Ideal.pow_inertiaDeg 2 Q, hdeg]
    norm_num [d]
  have hcard_mul : d * nf.card = p - 1 := by
    have hnorm_prod : Ideal.absNorm (span {(2 : 𝓞 K)}) = (nf.map Ideal.absNorm).prod := by
      have h1 := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h2_ne0)
      conv_lhs => rw [← h1]
      exact map_multiset_prod Ideal.absNorm nf
    have hnorm2 : Ideal.absNorm (span {(2 : 𝓞 K)}) = 2 ^ (p - 1) := by
      rw [Ideal.absNorm_span_singleton]
      have hfin : Module.finrank ℚ K = p - 1 := by
        rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
      have hnormZ : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ (p - 1) := by
        have h1 : (Algebra.norm ℤ (2 : 𝓞 K) : ℚ) = Algebra.norm ℚ (algebraMap ℚ K 2) := by
          convert Algebra.coe_norm_int (K := K) (2 : 𝓞 K)
          simp [map_ofNat]
        rw [Algebra.norm_algebraMap (R := ℚ) (S := K) (2 : ℚ), hfin] at h1
        exact_mod_cast h1
      rw [hnormZ]; simp
    have hmap_const : nf.map Ideal.absNorm = Multiset.replicate nf.card (2 ^ d) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
      exact hQ_norm Q hQ
    rw [hnorm2, hmap_const, Multiset.prod_replicate, ← pow_mul] at hnorm_prod
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnorm_prod).symm
  -- Core Frobenius computation at each prime Q dividing 2
  have hQ_step : ∀ Q ∈ nf,
      PhiPrime (p := p) P ∉ Q ∧
        powerResPrime (p := p) Q (PhiPrime (p := p) P) =
          powerResPrime (p := p) P 2 ^ ((p - 1) * d) := by
    intro Q hQ
    obtain ⟨hQ_pr, hQ0, hQp⟩ := mem_nf_props hcop_2p hQ
    have : P.IsMaximal := hP.isMaximal hP0
    let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
    have : Q.IsMaximal := hQ_pr.isMaximal hQ0
    let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
    have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
    let : Fintype (𝓞 K ⧸ Q) := Fintype.ofFinite (𝓞 K ⧸ Q)
    have hQ2 : (2 : 𝓞 K) ∈ Q :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
        (Ideal.subset_span rfl)
    have hcharQ : ringChar (𝓞 K ⧸ Q) = 2 := by
      have h2zero : ((2 : ℕ) : 𝓞 K ⧸ Q) = 0 := by
        rw [Nat.cast_ofNat]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hQ2
      exact CharP.ringChar_of_prime_eq_zero Nat.prime_two h2zero
    have hcharP_ne2 : ringChar (𝓞 K ⧸ P) ≠ 2 := by
      intro h
      apply hP2
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
      have hcast := ringChar.Nat.cast_ringChar (R := 𝓞 K ⧸ P)
      rw [h, Nat.cast_ofNat] at hcast
      exact hcast
    have hch : ringChar (𝓞 K ⧸ Q) ≠ ringChar (𝓞 K ⧸ P) := by
      rw [hcharQ]; exact hcharP_ne2.symm
    let ψ := AddChar.FiniteField.primitiveChar (𝓞 K ⧸ P) (𝓞 K ⧸ Q) hch
    let EE := CyclotomicField ψ.n (𝓞 K ⧸ Q)
    have hcharEE : ringChar EE = 2 := by
      rw [← Algebra.ringChar_eq (𝓞 K ⧸ Q) EE, hcharQ]
    have : CharP EE 2 := ringChar.of_eq hcharEE
    set f : 𝓞 K →+* EE := (algebraMap (𝓞 K ⧸ Q) EE).comp (Ideal.Quotient.mk Q)
    have hfζ : f (zetaO p K) ≠ 1 := by
      intro h
      have h1 : Ideal.Quotient.mk Q (zetaO p K) = 1 :=
        (algebraMap (𝓞 K ⧸ Q) EE).injective (by simpa [f] using h)
      exact (isPrimitiveRoot_mk_zeta hQ_pr hQ0 hQp).ne_one hp.out.one_lt h1
    set χ := charPrime (p := p) P hP hP0 hPp
    set χ' := χ.ringHomComp f
    have hPhi_eq : f (PhiPrime (p := p) P) = gaussSum χ' ψ.char ^ p :=
      gaussSum_pow_p_eq_PhiPrime hp_odd hP hP0 hPp hP2 f hfζ ψ.char ψ.prim
    have hcard_ne0 : (Fintype.card (𝓞 K ⧸ P) : EE) ≠ 0 := by
      obtain ⟨e, hq_pr, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) (ringChar (𝓞 K ⧸ P))
      intro h
      rw [hcard, Nat.cast_pow, pow_eq_zero_iff (by positivity)] at h
      have h2q : 2 ∣ ringChar (𝓞 K ⧸ P) := (CharP.cast_eq_zero_iff EE 2 _).mp h
      exact hcharP_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp h2q).symm
    have hχ'1 : χ' ≠ 1 := by
      simpa using charPrime_comp_pow_ne_one f hfζ hP hP0 hPp le_rfl hp.out.one_lt
    have hg_ne0 : gaussSum χ' ψ.char ≠ 0 :=
      gaussSum_ne_zero_of_nontrivial hcard_ne0 hχ'1 ψ.prim
    have hPhi_notMem : PhiPrime (p := p) P ∉ Q := by
      intro hmem
      have h0 : f (PhiPrime (p := p) P) = 0 := by
        simp [f, (Ideal.Quotient.eq_zero_iff_mem).mpr hmem]
      rw [hPhi_eq] at h0
      exact hg_ne0 (eq_zero_of_pow_eq_zero h0)
    -- Iterate Frobenius of char 2 d times
    have hfrob_iter : ∀ n : ℕ, gaussSum χ' ψ.char ^ (2 ^ n) =
        gaussSum (χ' ^ (2 ^ n)) (ψ.char ^ (2 ^ n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, ih, gaussSum_frob 2, ← pow_mul, ← pow_mul]
    have hχ'_pow_p : χ' ^ p = 1 := by
      ext x
      rw [MulChar.pow_apply' _ hp.out.ne_zero, MulChar.one_apply x.isUnit]
      change f (χ x) ^ p = 1
      rw [← map_pow, ← MulChar.pow_apply' χ hp.out.ne_zero, charPrime_pow_p hP hP0 hPp,
        MulChar.one_apply x.isUnit, map_one]
    have hχ'_2d : χ' ^ (2 ^ d) = χ' := by
      have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      obtain ⟨m, hm⟩ := hd_dvd
      have heq : 2 ^ d = p * m + 1 := by omega
      rw [heq, pow_succ, pow_mul, hχ'_pow_p, one_pow, one_mul]
    have h2u : IsUnit ((2 : 𝓞 K ⧸ P) ^ d) := by
      refine (isUnit_iff_ne_zero.mpr ?_).pow d
      intro h
      exact hP2 ((Ideal.Quotient.eq_zero_iff_mem).mp h)
    have hfrob_d : gaussSum χ' ψ.char ^ (2 ^ d) =
        χ'⁻¹ ((2 : 𝓞 K ⧸ P) ^ d) * gaussSum χ' ψ.char := by
      rw [hfrob_iter d, hχ'_2d, AddChar.pow_mulShift]
      have hcast : ((2 ^ d : ℕ) : 𝓞 K ⧸ P) = (h2u.unit : 𝓞 K ⧸ P) := by
        simp
      rw [hcast, gaussSum_mulShift_eq]
      simp
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hg_pow_sub1 : gaussSum χ' ψ.char ^ (2 ^ d - 1) = χ'⁻¹ ((2 : 𝓞 K ⧸ P) ^ d) := by
      apply mul_right_cancel₀ hg_ne0
      rw [← pow_succ, Nat.sub_add_cancel h1le, hfrob_d]
    have h2_inv : χ'⁻¹ ((2 : 𝓞 K ⧸ P) ^ d) = f (powerResPrime (p := p) P 2 ^ ((p - 1) * d)) := by
      have h2mk : (2 : 𝓞 K ⧸ P) = Ideal.Quotient.mk P 2 := (map_ofNat (Ideal.Quotient.mk P) 2).symm
      rw [map_pow, MulChar.inv_apply, map_pow, pow_mul]
      congr 1
      have hval2 : χ' (2 : 𝓞 K ⧸ P) = f (powerResPrime (p := p) P 2) := by
        rw [h2mk, MulChar.ringHomComp_apply, charPrime_apply_mk hP hP0 hPp hP2]
      have hpp : f (powerResPrime (p := p) P 2) ^ p = 1 := by
        rw [← map_pow, powerResPrime_pow_p, map_one]
      have hne0 : f (powerResPrime (p := p) P 2) ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.out.ne_zero] at hpp
        exact zero_ne_one hpp
      have h2_ne0_P : (2 : 𝓞 K ⧸ P) ≠ 0 := fun h => hP2 ((Ideal.Quotient.eq_zero_iff_mem).mp h)
      apply mul_left_cancel₀ hne0
      rw [← hval2, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr h2_ne0_P),
        map_one, hval2, ← map_pow, ← map_mul, ← pow_succ', Nat.sub_add_cancel hp.out.one_le,
        powerResPrime_pow_p, map_one]
    have hmk_eq : Ideal.Quotient.mk Q (powerResPrime (p := p) P 2 ^ ((p - 1) * d)) =
        Ideal.Quotient.mk Q (PhiPrime (p := p) P) ^ ((Ideal.absNorm Q - 1) / p) := by
      apply (algebraMap (𝓞 K ⧸ Q) EE).injective
      rw [map_pow (algebraMap (𝓞 K ⧸ Q) EE), hQ_norm Q hQ]
      change f (powerResPrime (p := p) P 2 ^ ((p - 1) * d)) =
        f (PhiPrime (p := p) P) ^ ((2 ^ d - 1) / p)
      rw [hPhi_eq, ← pow_mul, Nat.mul_div_cancel' hd_dvd, hg_pow_sub1, h2_inv]
    refine ⟨hPhi_notMem, ?_⟩
    apply powerResPrime_eq_of_mk hQ_pr hQ0 hQp hPhi_notMem
    · obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P 2
      refine ⟨⟨(r.val * ((p - 1) * d)) % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
      rw [hr, ← pow_mul]
      have hmod := Nat.div_add_mod (r.val * ((p - 1) * d)) p
      conv_lhs => rw [← hmod, pow_add, pow_mul, (zetaO_spec p K).pow_eq_one, one_pow, one_mul]
    · exact hmk_eq
  refine ⟨?_, ?_⟩
  · -- IsCoprime (span {PhiPrime P}) (span {2})
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hPhiM : PhiPrime (p := p) P ∈ M := hle (Ideal.mem_sup_left (Ideal.subset_span rfl))
    have h2M : (2 : 𝓞 K) ∈ M := hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hM_dvd : M ∣ span {(2 : 𝓞 K)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem M).mpr h2M)
    have hM0 : M ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at h2M
      norm_num at h2M
    have hM_pr : Prime M := Ideal.prime_of_isPrime hM0 hM_max.isPrime
    obtain ⟨Q, hQ_nf, hQ_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h2_ne0 hM_pr.irreducible hM_dvd
    have hQM : Q = M := (associated_iff_eq.mp hQ_ass).symm
    exact (hQ_step Q hQ_nf).1 (hQM ▸ hPhiM)
  · -- powerRes (span {2}) (PhiPrime P) = powerResPrime P 2
    unfold powerRes
    have hmap : nf.map (fun Q => powerResPrime (p := p) Q (PhiPrime (p := p) P)) =
        Multiset.replicate nf.card (powerResPrime (p := p) P 2 ^ ((p - 1) * d)) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
      exact (hQ_step Q hQ).2
    rw [hmap, Multiset.prod_replicate, ← pow_mul, mul_assoc, hcard_mul]
    set u := powerResPrime (p := p) P 2
    have hup : u ^ p = 1 := powerResPrime_pow_p (p := p) P 2
    have hexp : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have hp2 : 2 ≤ p := hp.out.two_le
      zify [hp.out.one_le, hp2]; ring
    rw [hexp, pow_succ, pow_mul, hup, one_pow, one_mul]

end CyclotomicSetup

end Wieferich1909

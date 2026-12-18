import Mathlib
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Defs

/-!
Discrete Fourier identities on Z/HZ, Ramanujan sum evaluation and Parseval bound for
q in {3, 5, 7, 15}, and exact periodic averages gD for D = {2^i}.
-/

noncomputable section
namespace RefuteLa5

open Finset Real Complex

/-! #### Basic properties of eC -/

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eC_neg (t : ℝ) : eC (-t) = starRingEnd ℂ (eC t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eC_norm (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_pow (t : ℝ) (n : ℕ) : (eC t) ^ n = eC (n * t) := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma fc_eq_eC (Hval : ℕ) (A : Finset ℕ) (k : ℕ) :
    fc Hval A k = (∑ x ∈ A, eC (-((k : ℝ) * x / Hval))) / (A.card : ℂ) := by
  unfold fc eC
  apply congrArg (· / (A.card : ℂ))
  refine Finset.sum_congr rfl fun x _ => ?_
  apply congrArg Complex.exp
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

lemma geom_eC_orthog {Hval x y : ℕ} (hH : 0 < Hval) (hx : x < Hval) (hy : y < Hval) :
    (∑ k ∈ Finset.range Hval, eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) =
      if x = y then (Hval : ℂ) else 0 := by
  split_ifs with hxy
  · subst hxy
    simp [eC]
  · let z : ℂ := eC (((y : ℝ) - x) / Hval)
    have hsum : (∑ k ∈ Finset.range Hval, eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) =
        ∑ k ∈ Finset.range Hval, z ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change eC ((k : ℝ) * ((y : ℝ) - x) / Hval) = (eC (((y : ℝ) - x) / Hval)) ^ k
      rw [eC_pow]
      congr 1; ring
    rw [hsum]
    have hz1 : z ≠ 1 := by
      intro hz
      change Complex.exp (2 * Real.pi * Complex.I * ((((y : ℝ) - x) / Hval : ℝ) : ℂ)) = 1 at hz
      rw [Complex.exp_eq_one_iff] at hz
      obtain ⟨n, hn⟩ := hz
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
      have hmul : ((((y : ℝ) - x) / Hval : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hn]; ring
      have hreal : ((y : ℝ) - x) / Hval = (n : ℝ) := by exact_mod_cast hmul
      have hH_pos : (0 : ℝ) < Hval := by exact_mod_cast hH
      have h1 : |((y : ℝ) - x) / Hval| < 1 := by
        rw [abs_div, abs_of_pos hH_pos, div_lt_one hH_pos, abs_lt]
        have hx' : (x : ℝ) < Hval := by exact_mod_cast hx
        have hy' : (y : ℝ) < Hval := by exact_mod_cast hy
        constructor <;> linarith
      rw [hreal] at h1
      have hlt1 : -(1 : ℝ) < (n : ℝ) := (abs_lt.mp h1).1
      have hlt2 : (n : ℝ) < 1 := (abs_lt.mp h1).2
      have hZ1 : (-1 : ℤ) < n := by exact_mod_cast hlt1
      have hZ2 : n < (1 : ℤ) := by exact_mod_cast hlt2
      have hn0 : n = 0 := by omega
      rw [hn0, Int.cast_zero] at hreal
      have hsub0 : (y : ℝ) - (x : ℝ) = 0 := (div_eq_zero_iff.mp hreal).resolve_right hH_pos.ne'
      have hxy' : y = x := by exact_mod_cast sub_eq_zero.mp hsub0
      exact hxy hxy'.symm
    have hpow : z ^ Hval = 1 := by
      change (eC (((y : ℝ) - x) / Hval)) ^ Hval = 1
      rw [eC_pow]
      have hHne : (Hval : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      have h1 : (Hval : ℝ) * (((y : ℝ) - x) / Hval) = (((y : ℤ) - (x : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hHne]
      rw [h1, eC_int]
    have hgeom := geom_sum_mul z Hval
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)

lemma dft_pairing {Hval : ℕ} (hH : 0 < Hval) {A : Finset ℕ} (hA : A ⊆ Finset.range Hval)
    (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range Hval, dft Hval f k * fc Hval A k) =
      (∑ x ∈ A, f x) / (A.card : ℂ) := by
  have hHne : (Hval : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  simp only [dft, fc_eq_eC]
  calc ∑ k ∈ Finset.range Hval,
        ((∑ y ∈ Finset.range Hval, f y * eC ((k : ℝ) * y / Hval)) / (Hval : ℂ)) *
        ((∑ x ∈ A, eC (-((k : ℝ) * x / Hval))) / (A.card : ℂ))
      = (∑ k ∈ Finset.range Hval, ∑ y ∈ Finset.range Hval, ∑ x ∈ A,
          f y * eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) / ((Hval : ℂ) * (A.card : ℂ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_mul_div_comm, Finset.sum_mul]
        apply congrArg (· / ((Hval : ℂ) * (A.card : ℂ)))
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, ← eC_add]
        congr 2; ring
    _ = (∑ x ∈ A, ∑ y ∈ Finset.range Hval,
          f y * (∑ k ∈ Finset.range Hval, eC ((k : ℝ) * ((y : ℝ) - x) / Hval))) /
          ((Hval : ℂ) * (A.card : ℂ)) := by
        congr 1
        rw [Finset.sum_comm]
        trans ∑ y ∈ Finset.range Hval, ∑ x ∈ A, ∑ k ∈ Finset.range Hval,
            f y * eC ((k : ℝ) * ((y : ℝ) - x) / Hval)
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [Finset.mul_sum]
    _ = (∑ x ∈ A, f x * (Hval : ℂ)) / ((Hval : ℂ) * (A.card : ℂ)) := by
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < Hval := Finset.mem_range.mp (hA hx)
        have hinner : ∑ y ∈ Finset.range Hval,
            f y * (∑ k ∈ Finset.range Hval, eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) =
            ∑ y ∈ Finset.range Hval, if x = y then f y * (Hval : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [geom_eC_orthog hH hx' (Finset.mem_range.mp hy)]
          split_ifs <;> simp
        rw [hinner, Finset.sum_ite_eq, if_pos (hA hx)]
    _ = (∑ x ∈ A, f x) / (A.card : ℂ) := by
        rw [← Finset.sum_mul, mul_comm (∑ x ∈ A, f x) (Hval : ℂ), mul_div_mul_left _ _ hHne]

lemma dft_parseval {Hval : ℕ} (hH : 0 < Hval) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range Hval, ‖dft Hval f k‖ ^ 2) =
      (∑ x ∈ Finset.range Hval, ‖f x‖ ^ 2) / (Hval : ℝ) := by
  have hHne : (Hval : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z; rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC : ((∑ k ∈ Finset.range Hval, ‖dft Hval f k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x ∈ Finset.range Hval, ‖f x‖ ^ 2 : ℝ) / (Hval : ℝ) : ℂ) := by
    push_cast
    simp only [hnorm]
    have hconj_dft : ∀ k : ℕ, starRingEnd ℂ (dft Hval f k) =
        (∑ x ∈ Finset.range Hval, starRingEnd ℂ (f x) * eC (-((k : ℝ) * x / Hval))) / (Hval : ℂ) := by
      intro k
      unfold dft
      rw [map_div₀, map_sum, map_natCast]
      apply congrArg (· / (Hval : ℂ))
      refine Finset.sum_congr rfl fun x _ => by rw [map_mul, ← eC_neg]
    have hstep1 : (∑ k ∈ Finset.range Hval, dft Hval f k * starRingEnd ℂ (dft Hval f k)) =
        (∑ k ∈ Finset.range Hval, ∑ y ∈ Finset.range Hval, ∑ x ∈ Finset.range Hval,
          f y * starRingEnd ℂ (f x) * eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) /
          ((Hval : ℂ) * (Hval : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hconj_dft k]
      unfold dft
      rw [div_mul_div_comm, Finset.sum_mul]
      apply congrArg (· / ((Hval : ℂ) * (Hval : ℂ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show f y * eC ((k : ℝ) * y / Hval) * (starRingEnd ℂ (f x) * eC (-((k : ℝ) * x / Hval))) =
        f y * starRingEnd ℂ (f x) * (eC ((k : ℝ) * y / Hval) * eC (-((k : ℝ) * x / Hval))) by ring]
      rw [← eC_add]; congr 2; ring
    rw [hstep1]
    have hstep2 : (∑ k ∈ Finset.range Hval, ∑ y ∈ Finset.range Hval, ∑ x ∈ Finset.range Hval,
          f y * starRingEnd ℂ (f x) * eC ((k : ℝ) * ((y : ℝ) - x) / Hval)) =
        ∑ x ∈ Finset.range Hval, f x * starRingEnd ℂ (f x) * (Hval : ℂ) := by
      rw [Finset.sum_comm]
      trans ∑ y ∈ Finset.range Hval, ∑ x ∈ Finset.range Hval, ∑ k ∈ Finset.range Hval,
          f y * starRingEnd ℂ (f x) * eC ((k : ℝ) * ((y : ℝ) - x) / Hval)
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hinner : ∑ y ∈ Finset.range Hval, ∑ k ∈ Finset.range Hval,
            f y * starRingEnd ℂ (f x) * eC ((k : ℝ) * ((y : ℝ) - x) / Hval) =
            ∑ y ∈ Finset.range Hval, if x = y then f y * starRingEnd ℂ (f x) * (Hval : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [← Finset.mul_sum, geom_eC_orthog hH (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)]
          split_ifs <;> simp
        rw [hinner, Finset.sum_ite_eq, if_pos hx]
    rw [hstep2, ← Finset.sum_mul, mul_div_mul_right _ _ hHne]
  exact_mod_cast hC

lemma fc_parseval {Hval : ℕ} (hH : 0 < Hval) {A : Finset ℕ} (hA : A ⊆ Finset.range Hval)
    (hAne : 0 < A.card) :
    (∑ k ∈ Finset.range Hval, ‖fc Hval A k‖ ^ 2) = (Hval : ℝ) / (A.card : ℝ) := by
  let f : ℕ → ℂ := fun x => if x ∈ A then ((Hval : ℂ) / (A.card : ℂ)) else 0
  have hnorm_eq : ∀ k : ℕ, ‖fc Hval A k‖ = ‖dft Hval f k‖ := by
    intro k
    have hconj : starRingEnd ℂ (fc Hval A k) = dft Hval f k := by
      rw [fc_eq_eC, dft]
      rw [map_div₀, map_sum, map_natCast]
      have hHne : (Hval : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      have hsum : (∑ x ∈ Finset.range Hval,
          f x * eC ((k : ℝ) * x / Hval)) =
          (Hval : ℂ) / (A.card : ℂ) * (∑ x ∈ A, eC ((k : ℝ) * x / Hval)) := by
        have hfilt : (Finset.range Hval).filter (fun x => x ∈ A) = A := by
          ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx => hA hx
        rw [Finset.mul_sum]
        calc ∑ x ∈ Finset.range Hval, f x * eC ((k : ℝ) * x / Hval)
            = ∑ x ∈ Finset.range Hval,
                if x ∈ A then (Hval : ℂ) / (A.card : ℂ) * eC ((k : ℝ) * x / Hval) else 0 := by
              refine Finset.sum_congr rfl fun x _ => by dsimp only [f]; split_ifs <;> simp
          _ = ∑ x ∈ (Finset.range Hval).filter (fun x => x ∈ A),
                (Hval : ℂ) / (A.card : ℂ) * eC ((k : ℝ) * x / Hval) := (Finset.sum_filter _ _).symm
          _ = ∑ x ∈ A, (Hval : ℂ) / (A.card : ℂ) * eC ((k : ℝ) * x / Hval) := by
              refine Finset.sum_congr hfilt fun _ _ => rfl
      rw [hsum]
      have harg : (∑ x ∈ A, starRingEnd ℂ (eC (-((k : ℝ) * x / Hval)))) =
          ∑ x ∈ A, eC ((k : ℝ) * x / Hval) := by
        refine Finset.sum_congr rfl fun x _ => by rw [← eC_neg, neg_neg]
      rw [harg]
      field_simp [hHne]
    rw [← hconj, Complex.norm_conj]
  calc ∑ k ∈ Finset.range Hval, ‖fc Hval A k‖ ^ 2
      = ∑ k ∈ Finset.range Hval, ‖dft Hval f k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [hnorm_eq k]
    _ = (∑ x ∈ Finset.range Hval, ‖f x‖ ^ 2) / (Hval : ℝ) := dft_parseval hH f
    _ = (∑ x ∈ A, ((Hval : ℝ) / (A.card : ℝ)) ^ 2) / (Hval : ℝ) := by
        apply congrArg (· / (Hval : ℝ))
        have hfilt : (Finset.range Hval).filter (fun x => x ∈ A) = A := by
          ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx => hA hx
        calc ∑ x ∈ Finset.range Hval, ‖f x‖ ^ 2
            = ∑ x ∈ Finset.range Hval, if x ∈ A then ((Hval : ℝ) / (A.card : ℝ)) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [f]
              split_ifs
              · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
              · simp
          _ = ∑ x ∈ (Finset.range Hval).filter (fun x => x ∈ A), ((Hval : ℝ) / (A.card : ℝ)) ^ 2 :=
              (Finset.sum_filter _ _).symm
          _ = ∑ x ∈ A, ((Hval : ℝ) / (A.card : ℝ)) ^ 2 :=
              Finset.sum_congr hfilt fun _ _ => rfl
    _ = (Hval : ℝ) / (A.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hHne : (Hval : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
        have hAne' : (A.card : ℝ) ≠ 0 := by exact_mod_cast hAne.ne'
        field_simp [hHne, hAne']

/-! #### Ramanujan sums for q in {3, 5, 7, 15} -/

def ramQ (q Hval x : ℕ) : ℂ :=
  ∑ c ∈ unitsQ q, eC (-((c : ℝ) * (2 * Hval + 2 * x + 1) / q))

def omegaQ (q Hval a : ℕ) : ℂ :=
  eC (-((((a * ((q + 1) / 2)) % q : ℕ) : ℝ) * (2 * Hval + 1) / q))

lemma omegaQ_norm (q Hval a : ℕ) : ‖omegaQ q Hval a‖ = 1 := eC_norm _

lemma eC_mod_eq {q a b : ℕ} (hq : 0 < q) (h : a % q = b % q) :
    eC (-((a : ℝ) / q)) = eC (-((b : ℝ) / q)) := by
  have hmodZ : (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) := by exact_mod_cast h
  have hdiff : ((b : ℤ) - (a : ℤ)) % (q : ℤ) = 0 := by
    rw [Int.sub_emod, hmodZ, sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdiff
  have heq : -((a : ℝ) / q) = -((b : ℝ) / q) + (k : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hk' : (b : ℝ) - (a : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hq']
    linarith
  rw [heq, eC_add, eC_int, mul_one]

lemma coprime_mod_left {x q : ℕ} (h : Nat.Coprime x q) : Nat.Coprime (x % q) q := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact h.symm.gcd_eq_one

lemma ramQ_eq_units_sum {q : ℕ} (hq : Odd q) (Hval x : ℕ) :
    ramQ q Hval x = ∑ a ∈ unitsQ q, omegaQ q Hval a * eC (-((a : ℝ) * x / q)) := by
  have hq_pos : 0 < q := by obtain ⟨k, rfl⟩ := hq; omega
  let f : ℕ → ℕ := fun a => (a * ((q + 1) / 2)) % q
  have h2inv : (2 * ((q + 1) / 2)) % q = 1 % q := by
    obtain ⟨k, rfl⟩ := hq
    have h1 : 2 * ((2 * k + 1 + 1) / 2) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have hcop_inv2 : Nat.Coprime ((q + 1) / 2) q := by
    have h1 : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨k, rfl⟩ := hq; omega
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd ((q + 1) / 2) q ∣ 1 := by
      have h2 : Nat.gcd ((q + 1) / 2) q ∣ 2 * ((q + 1) / 2) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      rw [h1] at h2
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp h2
    exact Nat.eq_one_of_dvd_one hd
  have hf_bij : ∀ a ∈ unitsQ q, f a ∈ unitsQ q := by
    intro a ha
    simp only [unitsQ, mem_filter, mem_range] at ha ⊢
    exact ⟨Nat.mod_lt _ hq_pos, coprime_mod_left (ha.2.mul_left hcop_inv2)⟩
  have hf_inv : ∀ a ∈ unitsQ q, (2 * f a) % q = a := by
    intro a ha
    have halt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    dsimp only [f]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * (a * ((q + 1) / 2)) = a * (2 * ((q + 1) / 2)) by ring,
      Nat.mul_mod, h2inv, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt halt]
  have hbij : ∑ c ∈ unitsQ q, eC (-((c : ℝ) * (2 * Hval + 2 * x + 1) / q)) =
      ∑ a ∈ unitsQ q, eC (-(((f a : ℕ) : ℝ) * (2 * Hval + 2 * x + 1) / q)) := by
    symm
    apply Finset.sum_bij (fun a _ => f a)
    · exact hf_bij
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← hf_inv a₁ ha₁, ← hf_inv a₂ ha₂, heq]
    · intro c hc
      have hclt : c < q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
      have hccop : Nat.Coprime c q := (Finset.mem_filter.mp hc).2
      have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
      refine ⟨(2 * c) % q, ?_, ?_⟩
      · simp only [unitsQ, mem_filter, mem_range]
        exact ⟨Nat.mod_lt _ hq_pos, coprime_mod_left (hcop2.mul_left hccop)⟩
      · dsimp only [f]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show 2 * c * ((q + 1) / 2) = c * (2 * ((q + 1) / 2)) by ring,
          Nat.mul_mod, h2inv, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hclt]
    · intro a _; rfl
  unfold ramQ
  rw [hbij]
  refine Finset.sum_congr rfl fun a ha => ?_
  unfold omegaQ
  have hsplit : -(((f a : ℕ) : ℝ) * (2 * Hval + 2 * x + 1) / q) =
      -(((f a : ℕ) : ℝ) * (2 * Hval + 1) / q) + -(((2 * f a * x : ℕ) : ℝ) / q) := by
    push_cast; ring
  rw [hsplit, eC_add]
  congr 1
  have hmod : (2 * f a * x) % q = (a * x) % q := by
    have h1 : 2 * f a ≡ a [MOD q] := by
      rw [Nat.ModEq, hf_inv a ha, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)]
    exact h1.mul_right x
  have h1 := eC_mod_eq hq_pos hmod
  convert h1 using 2 <;> push_cast <;> ring

lemma geom_root_sum_zero {q a : ℕ} (hq : 0 < q) (hnd : ¬ q ∣ a) :
    (∑ j ∈ Finset.range q, (eC (-((a : ℝ) / q))) ^ j) = 0 := by
  let z : ℂ := eC (-((a : ℝ) / q))
  have hz1 : z ≠ 1 := by
    intro hz
    change Complex.exp (2 * Real.pi * Complex.I * ((-((a : ℝ) / q) : ℝ) : ℂ)) = 1 at hz
    rw [Complex.exp_eq_one_iff] at hz
    obtain ⟨n, hn⟩ := hz
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
    have hmul : ((-((a : ℝ) / q) : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    have hreal : -((a : ℝ) / q) = (n : ℝ) := by exact_mod_cast hmul
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hreal2 : -(a : ℝ) = (n : ℝ) * (q : ℝ) := by
      have h1 := congrArg (· * (q : ℝ)) hreal
      field_simp [hq_ne] at h1
      linarith
    have hint : -(a : ℤ) = (n : ℤ) * (q : ℤ) := by exact_mod_cast hreal2
    have hdvd : (q : ℤ) ∣ (a : ℤ) := ⟨-n, by linarith⟩
    exact hnd (Int.natCast_dvd_natCast.mp hdvd)
  have hpow : z ^ q = 1 := by
    change (eC (-((a : ℝ) / q))) ^ q = 1
    rw [eC_pow]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have h1 : (q : ℝ) * (-((a : ℝ) / q)) = ((-(a : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hq_ne]
    rw [h1, eC_int]
  have hg := geom_sum_mul z q
  rw [hpow, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz1)

lemma ram_prime_eq_neg_one {q m : ℕ} (hq : q.Prime) (hm : Nat.Coprime m q) :
    (∑ c ∈ unitsQ q, eC (-((c : ℝ) * m / q))) = -1 := by
  have hq_pos : 0 < q := hq.pos
  haveI : NeZero q := ⟨hq_pos.ne'⟩
  have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm
  obtain ⟨um, hum⟩ := hm_unit
  have hbij : (∑ c ∈ unitsQ q, eC (-((c : ℝ) * m / q))) =
      ∑ c ∈ unitsQ q, eC (-((c : ℝ) / q)) := by
    apply Finset.sum_bij (fun c _ => (c * m) % q)
    · intro c hc
      have hccop : Nat.Coprime c q := (Finset.mem_filter.mp hc).2
      simp only [unitsQ, mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ hq_pos, coprime_mod_left (hccop.mul_left hm)⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1lt : c₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
      have h2lt : c₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
      have hmod : c₁ * m ≡ c₂ * m [MOD q] := heq
      have hcancel : c₁ ≡ c₂ [MOD q] := Nat.ModEq.cancel_right_of_coprime hm.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hcancel
      exact hcancel
    · intro d hd
      have hdlt : d < q := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      have hdcop : Nat.Coprime d q := (Finset.mem_filter.mp hd).2
      obtain ⟨ud, hud⟩ := (ZMod.isUnit_iff_coprime d q).mpr hdcop
      let u : (ZMod q)ˣ := ud * um⁻¹
      refine ⟨(u : ZMod q).val, ?_, ?_⟩
      · simp only [unitsQ, mem_filter, mem_range]
        refine ⟨(u : ZMod q).val_lt, ?_⟩
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact u.isUnit
      · have hcast : ((((u : ZMod q).val * m : ℕ) : ZMod q)) = (d : ZMod q) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ← hum, ← hud]
          simp [u]
        have hmod : (u : ZMod q).val * m ≡ d [MOD q] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        rw [Nat.ModEq, Nat.mod_eq_of_lt hdlt] at hmod
        exact hmod
    · intro c _
      have hmod : (c * m) % q = ((c * m) % q) % q := (Nat.mod_mod _ _).symm
      have h1 := eC_mod_eq hq_pos hmod
      convert h1 using 2 <;> push_cast <;> ring
  rw [hbij]
  have hunits : unitsQ q = (Finset.range q).erase 0 := by
    ext a
    simp only [unitsQ, mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      intro h0; subst h0
      rw [Nat.coprime_zero_left] at hcop
      exact hq.ne_one hcop
    · rintro ⟨hne0, hlt⟩
      refine ⟨hlt, ?_⟩
      rw [Nat.coprime_comm]
      exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne0) hlt)
  rw [hunits]
  have hzero := geom_root_sum_zero hq_pos (a := 1) (by
    intro hd; exact hq.ne_one (Nat.eq_one_of_dvd_one hd))
  have hpow : ∀ j : ℕ, (eC (-(((1 : ℕ) : ℝ) / q))) ^ j = eC (-((j : ℝ) / q)) := by
    intro j; rw [eC_pow]; congr 1; push_cast; ring
  simp only [hpow] at hzero
  have hsplit : (∑ j ∈ Finset.range q, eC (-((j : ℝ) / q))) =
      eC (-((0 : ℝ) / q)) + ∑ j ∈ (Finset.range q).erase 0, eC (-((j : ℝ) / q)) := by
    simpa using (Finset.add_sum_erase (Finset.range q) (fun j : ℕ => eC (-((j : ℝ) / q)))
      (Finset.mem_range.mpr hq_pos)).symm
  rw [hsplit] at hzero
  have h0 : eC (-((0 : ℝ) / q)) = 1 := by
    have : -((0 : ℝ) / (q : ℝ)) = 0 := by ring
    rw [this]; unfold eC; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [h0] at hzero
  linear_combination hzero

lemma ram_fifteen_eq_one {m : ℕ} (hm : Nat.Coprime m 15) :
    (∑ c ∈ unitsQ 15, eC (-((c : ℝ) * m / 15))) = 1 := by
  have hm3 : Nat.Coprime m 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 15) hm
  have hm5 : Nat.Coprime m 5 := Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 15) hm
  have h3 : (∑ a ∈ unitsQ 3, eC (-((a : ℝ) * m / 3))) = -1 := by
    simpa using ram_prime_eq_neg_one (by decide : Nat.Prime 3) hm3
  have h5 : (∑ b ∈ unitsQ 5, eC (-((b : ℝ) * m / 5))) = -1 := by
    simpa using ram_prime_eq_neg_one (by decide : Nat.Prime 5) hm5
  have hprod : (∑ a ∈ unitsQ 3, eC (-((a : ℝ) * m / 3))) *
      (∑ b ∈ unitsQ 5, eC (-((b : ℝ) * m / 5))) = 1 := by
    rw [h3, h5]; norm_num
  rw [← hprod, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun ab _ => (5 * ab.1 + 3 * ab.2) % 15)
  · intro ab hab
    rcases ab with ⟨a, b⟩
    have ha := Finset.mem_filter.mp (Finset.mem_product.mp hab).1
    have hb := Finset.mem_filter.mp (Finset.mem_product.mp hab).2
    have ha_lt := Finset.mem_range.mp ha.1
    have hb_lt := Finset.mem_range.mp hb.1
    have ha_c := ha.2
    have hb_c := hb.2
    interval_cases a <;> interval_cases b <;> first | exact absurd ha_c (by decide) | exact absurd hb_c (by decide) | decide
  · intro ab₁ h₁ ab₂ h₂ heq
    rcases ab₁ with ⟨a₁, b₁⟩
    rcases ab₂ with ⟨a₂, b₂⟩
    have ha₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).1
    have hb₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
    have ha₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1
    have hb₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
    have hres : a₁ = a₂ ∧ b₁ = b₂ := by omega
    exact Prod.ext hres.1 hres.2
  · intro c hc
    have hclt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hccop := (Finset.mem_filter.mp hc).2
    interval_cases c <;> first
      | exact absurd hccop (by decide)
      | exact ⟨(2, 2), by decide, by decide⟩
      | exact ⟨(1, 4), by decide, by decide⟩
      | exact ⟨(2, 3), by decide, by decide⟩
      | exact ⟨(1, 2), by decide, by decide⟩
      | exact ⟨(2, 1), by decide, by decide⟩
      | exact ⟨(1, 3), by decide, by decide⟩
      | exact ⟨(2, 4), by decide, by decide⟩
      | exact ⟨(1, 1), by decide, by decide⟩
  · intro ab _
    rw [← eC_add]
    have hsum : -((ab.1 : ℝ) * m / 3) + -((ab.2 : ℝ) * m / 5) =
        -((((5 * ab.1 + 3 * ab.2) * m : ℕ) : ℝ) / 15) := by
      push_cast; ring
    rw [hsum]
    have hmod : ((5 * ab.1 + 3 * ab.2) * m) % 15 = ((5 * ab.1 + 3 * ab.2) % 15 * m) % 15 := by
      have h1 : (5 * ab.1 + 3 * ab.2) ≡ (5 * ab.1 + 3 * ab.2) % 15 [MOD 15] :=
        (Nat.mod_modEq _ _).symm
      exact h1.mul_right m
    have h1 := eC_mod_eq (by decide : 0 < 15) hmod
    convert h1 using 2 <;> push_cast <;> ring

lemma ramQ_period_norm_sq {q : ℕ} (hq : Odd q) (Hval : ℕ) :
    (∑ x ∈ Finset.range q, ‖ramQ q Hval x‖ ^ 2) = (q : ℝ) * (q.totient : ℝ) := by
  have hq_pos : 0 < q := by obtain ⟨k, rfl⟩ := hq; omega
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z; rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC : ((∑ x ∈ Finset.range q, ‖ramQ q Hval x‖ ^ 2 : ℝ) : ℂ) =
      ((q : ℝ) * (q.totient : ℝ) : ℂ) := by
    push_cast
    simp only [hnorm]
    have hconj_r : ∀ x : ℕ, starRingEnd ℂ (ramQ q Hval x) =
        ∑ b ∈ unitsQ q, starRingEnd ℂ (omegaQ q Hval b) * eC ((b : ℝ) * x / q) := by
      intro x
      rw [ramQ_eq_units_sum hq, map_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [map_mul, ← eC_neg, neg_neg]
    have hstep1 : (∑ x ∈ Finset.range q, ramQ q Hval x * starRingEnd ℂ (ramQ q Hval x)) =
        ∑ a ∈ unitsQ q, ∑ b ∈ unitsQ q,
          omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) *
            (∑ x ∈ Finset.range q, eC ((x : ℝ) * ((b : ℝ) - a) / q)) := by
      trans ∑ x ∈ Finset.range q, ∑ a ∈ unitsQ q, ∑ b ∈ unitsQ q,
          omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) *
            eC ((x : ℝ) * ((b : ℝ) - a) / q)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hconj_r x, ramQ_eq_units_sum hq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show omegaQ q Hval a * eC (-((a : ℝ) * x / q)) *
            (starRingEnd ℂ (omegaQ q Hval b) * eC ((b : ℝ) * x / q)) =
            omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) *
              (eC (-((a : ℝ) * x / q)) * eC ((b : ℝ) * x / q)) by ring]
        rw [← eC_add]; congr 2; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hstep1]
    have hstep2 : (∑ a ∈ unitsQ q, ∑ b ∈ unitsQ q,
          omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) *
            (∑ x ∈ Finset.range q, eC ((x : ℝ) * ((b : ℝ) - a) / q))) =
        ∑ a ∈ unitsQ q, (q : ℂ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hinner : ∑ b ∈ unitsQ q,
          omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) *
            (∑ x ∈ Finset.range q, eC ((x : ℝ) * ((b : ℝ) - a) / q)) =
          ∑ b ∈ unitsQ q, if a = b then
            omegaQ q Hval a * starRingEnd ℂ (omegaQ q Hval b) * (q : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [geom_eC_orthog hq_pos ha_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)]
        split_ifs <;> simp
      rw [hinner, Finset.sum_ite_eq, if_pos ha, ← hnorm, omegaQ_norm]
      simp
    rw [hstep2, Finset.sum_const, nsmul_eq_mul, card_unitsQ, mul_comm]
  exact_mod_cast hC

lemma ramQ_periodic {q : ℕ} (hq : 0 < q) (Hval x : ℕ) :
    ramQ q Hval (x + q) = ramQ q Hval x := by
  unfold ramQ
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : -((c : ℝ) * (2 * Hval + 2 * ((x + q : ℕ) : ℝ) + 1) / q) =
      -((c : ℝ) * (2 * Hval + 2 * x + 1) / q) + ((-((2 * c : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast; field_simp [hq']; ring
  rw [h1, eC_add, eC_int, mul_one]

lemma ramQ_norm_le (q Hval x : ℕ) : ‖ramQ q Hval x‖ ≤ (q.totient : ℝ) := by
  unfold ramQ
  calc ‖∑ c ∈ unitsQ q, eC (-((c : ℝ) * (2 * Hval + 2 * x + 1) / q))‖
      ≤ ∑ c ∈ unitsQ q, ‖eC (-((c : ℝ) * (2 * Hval + 2 * x + 1) / q))‖ := norm_sum_le _ _
    _ = (q.totient : ℝ) := by simp [eC_norm, card_unitsQ]

lemma ramQ_parseval_bound {q : ℕ} (hq : Odd q) {Hval : ℕ} (hH : 0 < Hval) :
    (∑ k ∈ Finset.range Hval, ‖dft Hval (ramQ q Hval) k‖ ^ 2) ≤
      (q.totient : ℝ) + (q : ℝ) * (q.totient : ℝ) ^ 2 / (Hval : ℝ) := by
  have hq_pos : 0 < q := by obtain ⟨k, rfl⟩ := hq; omega
  rw [dft_parseval hH]
  set m := Hval / q
  set r := Hval % q
  have hdiv : Hval = m * q + r := by rw [mul_comm]; exact (Nat.div_add_mod Hval q).symm
  have hsplit : (∑ x ∈ Finset.range Hval, ‖ramQ q Hval x‖ ^ 2) =
      (∑ x ∈ Finset.range (m * q), ‖ramQ q Hval x‖ ^ 2) +
      (∑ j ∈ Finset.range r, ‖ramQ q Hval (m * q + j)‖ ^ 2) := by
    conv_lhs => rw [show Finset.range Hval = Finset.range (m * q + r) by rw [hdiv]]
    rw [Finset.sum_range_add]
  have hshift : ∀ k j : ℕ, ramQ q Hval (k * q + j) = ramQ q Hval j := by
    intro k j
    induction k with
    | zero => simp
    | succ k' ihk =>
      rw [Nat.succ_mul, show k' * q + q + j = (k' * q + j) + q by omega,
        ramQ_periodic hq_pos, ihk]
  have hblocks : (∑ x ∈ Finset.range (m * q), ‖ramQ q Hval x‖ ^ 2) =
      (m : ℝ) * ((q : ℝ) * (q.totient : ℝ)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp only [hshift, ramQ_period_norm_sq hq Hval]
      push_cast; ring
  have hrem : (∑ j ∈ Finset.range r, ‖ramQ q Hval (m * q + j)‖ ^ 2) ≤
      (q : ℝ) * (q.totient : ℝ) ^ 2 := by
    have h1 : (∑ j ∈ Finset.range r, ‖ramQ q Hval (m * q + j)‖ ^ 2) ≤
        ∑ j ∈ Finset.range r, (q.totient : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := ramQ_norm_le q Hval (m * q + j)
      nlinarith [norm_nonneg (ramQ q Hval (m * q + j))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hr_lt : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt Hval hq_pos).le
    have hsq_nn : 0 ≤ (q.totient : ℝ) ^ 2 := sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_right hr_lt hsq_nn)
  have hH_pos : (0 : ℝ) < Hval := by exact_mod_cast hH
  rw [hsplit, hblocks, div_le_iff₀ hH_pos]
  have hmq_le : (m : ℝ) * (q : ℝ) ≤ (Hval : ℝ) := by
    exact_mod_cast (show m * q ≤ Hval by omega)
  have htot_nn : 0 ≤ (q.totient : ℝ) := by positivity
  have hmul_le : (m : ℝ) * ((q : ℝ) * (q.totient : ℝ)) ≤ (Hval : ℝ) * (q.totient : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmq_le htot_nn
  calc (m : ℝ) * ((q : ℝ) * (q.totient : ℝ)) +
        ∑ j ∈ Finset.range r, ‖ramQ q Hval (m * q + j)‖ ^ 2
      ≤ (Hval : ℝ) * (q.totient : ℝ) + (q : ℝ) * (q.totient : ℝ) ^ 2 := add_le_add hmul_le hrem
    _ = ((q.totient : ℝ) + (q : ℝ) * (q.totient : ℝ) ^ 2 / (Hval : ℝ)) * (Hval : ℝ) := by
        field_simp [hH_pos.ne']

/-! #### Exact periodic averages gD for q in {3, 5, 7, 15} -/

def ord2Q (q : ℕ) : ℕ :=
  if q = 3 then 2 else if q = 5 then 4 else if q = 7 then 3 else 4

def gD (q a : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (ord2Q q), eC (-((a : ℝ) * (2 ^ j : ℕ) / q))) / (ord2Q q : ℂ)

def gDNormSq (q : ℕ) : ℝ :=
  if q = 3 then 1 / 4 else if q = 5 then 1 / 16 else if q = 7 then 2 / 9 else 1 / 4

lemma gD_norm_sq_exact {q a : ℕ} (hq : q ∈ ({3, 5, 7, 15} : Finset ℕ)) (ha : a ∈ unitsQ q) :
    ‖gD q a‖ ^ 2 = gDNormSq q := by
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · -- q = 3
    let ζ : ℂ := eC (-((a : ℝ) / 3))
    have hnd : ¬ 3 ∣ a := by
      intro hd; have := Nat.Coprime.eq_one_of_dvd ha_cop.symm hd; omega
    have hsum0 : 1 + ζ + ζ ^ 2 = 0 := by
      have := geom_root_sum_zero (by decide : 0 < 3) hnd
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.cast_ofNat] at this
      linear_combination this
    have hp : ∀ k : ℕ, eC (-((a : ℝ) * (k : ℕ) / ((3 : ℕ) : ℝ))) = ζ ^ k := by
      intro k; change eC (-((a : ℝ) * (k : ℕ) / ((3 : ℕ) : ℝ))) = (eC (-((a : ℝ) / 3))) ^ k
      rw [eC_pow]; congr 1; push_cast; ring
    have hg : gD 3 a = -1 / 2 := by
      unfold gD ord2Q
      simp only [ite_true, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show (2 ^ 0 : ℕ) = 1 by decide, show (2 ^ 1 : ℕ) = 2 by decide, hp 1, hp 2, pow_one]
      have : ζ + ζ ^ 2 = -1 := by linear_combination hsum0
      rw [this]; norm_num
    rw [hg, gDNormSq]; norm_num
  · -- q = 5
    let ζ : ℂ := eC (-((a : ℝ) / 5))
    have hnd : ¬ 5 ∣ a := by
      intro hd; have := Nat.Coprime.eq_one_of_dvd ha_cop.symm hd; omega
    have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      have := geom_root_sum_zero (by decide : 0 < 5) hnd
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.cast_ofNat] at this
      linear_combination this
    have hz5 : ζ ^ 5 = 1 := by
      change (eC (-((a : ℝ) / 5))) ^ 5 = 1
      rw [eC_pow]
      have h1 : ((5 : ℕ) : ℝ) * (-((a : ℝ) / 5)) = ((-(a : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h1, eC_int]
    have hp : ∀ k : ℕ, eC (-((a : ℝ) * (k : ℕ) / ((5 : ℕ) : ℝ))) = ζ ^ k := by
      intro k; change eC (-((a : ℝ) * (k : ℕ) / ((5 : ℕ) : ℝ))) = (eC (-((a : ℝ) / 5))) ^ k
      rw [eC_pow]; congr 1; push_cast; ring
    have hg : gD 5 a = -1 / 4 := by
      unfold gD ord2Q
      simp only [show (5 : ℕ) ≠ 3 by decide, ite_false, ite_true,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show (2 ^ 0 : ℕ) = 1 by decide, show (2 ^ 1 : ℕ) = 2 by decide,
        show (2 ^ 2 : ℕ) = 4 by decide, show (2 ^ 3 : ℕ) = 8 by decide,
        hp 1, hp 2, hp 4, hp 8, pow_one]
      have h8 : ζ ^ 8 = ζ ^ 3 := by
        rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, hz5, one_mul]
      rw [h8]
      have : ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 3 = -1 := by linear_combination hsum0
      rw [this]; norm_num
    rw [hg, gDNormSq]; norm_num
  · -- q = 7
    let ζ : ℂ := eC (-((a : ℝ) / 7))
    have hnd : ¬ 7 ∣ a := by
      intro hd; have := Nat.Coprime.eq_one_of_dvd ha_cop.symm hd; omega
    have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
      have := geom_root_sum_zero (by decide : 0 < 7) hnd
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.cast_ofNat] at this
      linear_combination this
    have hz7 : ζ ^ 7 = 1 := by
      change (eC (-((a : ℝ) / 7))) ^ 7 = 1
      rw [eC_pow]
      have h1 : ((7 : ℕ) : ℝ) * (-((a : ℝ) / 7)) = ((-(a : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h1, eC_int]
    have hconj_z : starRingEnd ℂ ζ = ζ ^ 6 := by
      change starRingEnd ℂ (eC (-((a : ℝ) / 7))) = (eC (-((a : ℝ) / 7))) ^ 6
      rw [← eC_neg, eC_pow]
      have h1 : ((6 : ℕ) : ℝ) * (-((a : ℝ) / 7)) = -(-((a : ℝ) / 7)) + ((-(a : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, eC_add, eC_int, mul_one]
    have hp : ∀ k : ℕ, eC (-((a : ℝ) * (k : ℕ) / ((7 : ℕ) : ℝ))) = ζ ^ k := by
      intro k; change eC (-((a : ℝ) * (k : ℕ) / ((7 : ℕ) : ℝ))) = (eC (-((a : ℝ) / 7))) ^ k
      rw [eC_pow]; congr 1; push_cast; ring
    have hS : gD 7 a = (ζ + ζ ^ 2 + ζ ^ 4) / 3 := by
      unfold gD ord2Q
      simp only [show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 5 by decide, ite_false, ite_true,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show (2 ^ 0 : ℕ) = 1 by decide, show (2 ^ 1 : ℕ) = 2 by decide,
        show (2 ^ 2 : ℕ) = 4 by decide, hp 1, hp 2, hp 4, pow_one]
      norm_num
    have hC : ((‖gD 7 a‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) / 9 : ℂ) := by
      rw [hnorm, hS, map_div₀, map_add, map_add, map_pow, map_pow, hconj_z, map_ofNat]
      have h12 : (ζ ^ 6) ^ 2 = ζ ^ 5 := by
        rw [← pow_mul, show (6 * 2 : ℕ) = 7 + 5 by decide, pow_add, hz7, one_mul]
      have h24 : (ζ ^ 6) ^ 4 = ζ ^ 3 := by
        rw [← pow_mul, show (6 * 4 : ℕ) = 7 + 7 + 7 + 3 by decide,
          pow_add, pow_add, pow_add, hz7, one_mul, one_mul, one_mul]
      rw [h12, h24]
      have hprod : (ζ + ζ ^ 2 + ζ ^ 4) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 3) = 2 := by
        linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 3) * hz7 + hsum0
      rw [div_mul_div_comm, hprod]; norm_num
    have hR : ‖gD 7 a‖ ^ 2 = 2 / 9 := by exact_mod_cast hC
    rw [hR, gDNormSq]; norm_num
  · -- q = 15
    let ζ : ℂ := eC (-((a : ℝ) / 15))
    have hnd15 : ¬ 15 ∣ a := by
      intro hd; have := Nat.Coprime.eq_one_of_dvd ha_cop.symm hd; omega
    have hnd3 : ¬ 3 ∣ a := by
      intro hd
      have hcop3 : Nat.Coprime a 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 15) ha_cop
      have := Nat.Coprime.eq_one_of_dvd hcop3.symm hd; omega
    have hz15 : ζ ^ 15 = 1 := by
      change (eC (-((a : ℝ) / 15))) ^ 15 = 1
      rw [eC_pow]
      have h1 : ((15 : ℕ) : ℝ) * (-((a : ℝ) / 15)) = ((-(a : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h1, eC_int]
    have hsum15 : (∑ j ∈ Finset.range 15, ζ ^ j) = 0 := by
      simpa only [Nat.cast_ofNat] using geom_root_sum_zero (by decide : 0 < 15) hnd15
    have hsum3 : 1 + ζ ^ 5 + ζ ^ 10 = 0 := by
      have h0 := geom_root_sum_zero (by decide : 0 < 3) hnd3
      have h5 : ζ ^ 5 = eC (-((a : ℝ) / ((3 : ℕ) : ℝ))) := by
        change (eC (-((a : ℝ) / 15))) ^ 5 = eC (-((a : ℝ) / ((3 : ℕ) : ℝ)))
        rw [eC_pow]; congr 1; push_cast; ring
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one] at h0
      rw [show ζ ^ 10 = (ζ ^ 5) ^ 2 by ring, h5]
      linear_combination h0
    have hconj_z : starRingEnd ℂ ζ = ζ ^ 14 := by
      change starRingEnd ℂ (eC (-((a : ℝ) / 15))) = (eC (-((a : ℝ) / 15))) ^ 14
      rw [← eC_neg, eC_pow]
      have h1 : ((14 : ℕ) : ℝ) * (-((a : ℝ) / 15)) = -(-((a : ℝ) / 15)) + ((-(a : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, eC_add, eC_int, mul_one]
    have hp : ∀ k : ℕ, eC (-((a : ℝ) * (k : ℕ) / ((15 : ℕ) : ℝ))) = ζ ^ k := by
      intro k; change eC (-((a : ℝ) * (k : ℕ) / ((15 : ℕ) : ℝ))) = (eC (-((a : ℝ) / 15))) ^ k
      rw [eC_pow]; congr 1; push_cast; ring
    have hS : gD 15 a = (ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8) / 4 := by
      unfold gD ord2Q
      simp only [show (15 : ℕ) ≠ 3 by decide, show (15 : ℕ) ≠ 5 by decide,
        show (15 : ℕ) ≠ 7 by decide, ite_false,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show (2 ^ 0 : ℕ) = 1 by decide, show (2 ^ 1 : ℕ) = 2 by decide,
        show (2 ^ 2 : ℕ) = 4 by decide, show (2 ^ 3 : ℕ) = 8 by decide,
        hp 1, hp 2, hp 4, hp 8, pow_one]
      norm_num
    have hC : ((‖gD 15 a‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) / 4 : ℂ) := by
      rw [hnorm, hS, map_div₀, map_add, map_add, map_add, map_pow, map_pow, map_pow, hconj_z, map_ofNat]
      have hred : ∀ k : ℕ, ζ ^ (15 + k) = ζ ^ k := fun k => by rw [pow_add, hz15, one_mul]
      have h28 : (ζ ^ 14) ^ 2 = ζ ^ 13 := by
        rw [← pow_mul, show (14 * 2 : ℕ) = 15 + 13 by decide, hred]
      have h56 : (ζ ^ 14) ^ 4 = ζ ^ 11 := by
        rw [← pow_mul, show (14 * 4 : ℕ) = 15 + (15 + (15 + 11)) by decide, hred, hred, hred]
      have h112 : (ζ ^ 14) ^ 8 = ζ ^ 7 := by
        rw [← pow_mul, show (14 * 8 : ℕ) = 15 + (15 + (15 + (15 + (15 + (15 + (15 + 7)))))) by decide,
          hred, hred, hred, hred, hred, hred, hred]
      rw [h28, h56, h112]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one] at hsum15
      have hprod : (ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8) * (ζ ^ 14 + ζ ^ 13 + ζ ^ 11 + ζ ^ 7) = 4 := by
        linear_combination (ζ ^ 7 + ζ ^ 6 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 4) * hz15 + hsum15 - hsum3
      rw [div_mul_div_comm, hprod]; norm_num
    have hR : ‖gD 15 a‖ ^ 2 = 1 / 4 := by exact_mod_cast hC
    rw [hR, gDNormSq]; norm_num

lemma gD_periodic_avg {q a M : ℕ} (hq : q ∈ ({3, 5, 7, 15} : Finset ℕ)) (h12 : 12 ∣ M) (hM : 0 < M) :
    (∑ j ∈ Finset.range M, eC (-((a : ℝ) * (2 ^ j : ℕ) / q))) / (M : ℂ) = gD q a := by
  have hord_dvd : ord2Q q ∣ M := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> unfold ord2Q <;> simp <;> omega
  have hord_pos : 0 < ord2Q q := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> unfold ord2Q <;> simp
  have hpow2 : (2 ^ ord2Q q) % q = 1 := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> unfold ord2Q <;> decide
  have hq_pos : 0 < q := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨t, ht⟩ := hord_dvd
  have hper : ∀ j : ℕ, eC (-((a : ℝ) * (2 ^ (j + ord2Q q) : ℕ) / q)) =
      eC (-((a : ℝ) * (2 ^ j : ℕ) / q)) := by
    intro j
    have hmod : (a * 2 ^ (j + ord2Q q)) % q = (a * 2 ^ j) % q := by
      rw [pow_add, ← mul_assoc, Nat.mul_mod, hpow2, mul_one, Nat.mod_mod]
    have h1 := eC_mod_eq hq_pos hmod
    convert h1 using 2 <;> push_cast <;> ring
  have hshift : ∀ k r : ℕ,
      eC (-((a : ℝ) * (2 ^ (ord2Q q * k + r) : ℕ) / q)) =
      eC (-((a : ℝ) * (2 ^ r : ℕ) / q)) := by
    intro k r
    induction k with
    | zero => simp
    | succ k' ihk =>
      rw [Nat.mul_succ, show ord2Q q * k' + ord2Q q + r = (ord2Q q * k' + r) + ord2Q q by omega,
        hper, ihk]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (ord2Q q * n), eC (-((a : ℝ) * (2 ^ j : ℕ) / q))) =
      (n : ℂ) * ∑ j ∈ Finset.range (ord2Q q), eC (-((a : ℝ) * (2 ^ j : ℕ) / q)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [hshift]
      push_cast; ring
  have ht_pos : 0 < t := by
    by_contra ht0; push Not at ht0
    have : t = 0 := by omega
    subst this; simp at ht; omega
  rw [ht, hsum t]
  unfold gD
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hone : (ord2Q q : ℂ) ≠ 0 := by exact_mod_cast hord_pos.ne'
  push_cast
  field_simp [htne, hone]

end RefuteLa5
end

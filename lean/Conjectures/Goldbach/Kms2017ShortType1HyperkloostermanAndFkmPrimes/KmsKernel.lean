import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.Residues
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DeligneProof
import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.KloostermanBounds

/- The constrained integer tuples, the multiplicative group and the finite field
give equivalent phases off zero. The empty fibre at zero is kept separate.
The last estimate reduces the coefficient weights to a fourth moment of rows. -/

open Finset
noncomputable section
namespace KmsFkm

def tuples (k q : ℕ) (u : ℤ) : Finset (Fin k → Fin q) :=
  univ.filter (fun x : Fin k → Fin q =>
    (∀ i : Fin k, 1 ≤ (x i).val) ∧
    ((q : ℤ) ∣ ((∏ i, ((x i).val : ℤ)) - u)))

def rawKl (k q : ℕ) (u : ℤ) : ℂ :=
  ∑ x ∈ tuples k q u,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((∑ i : Fin k, (x i).val : ℕ) : ℂ) / (q : ℂ)))

def hyperKl (k q : ℕ) (u : ℤ) : ℂ :=
  (((-1 : ℂ) ^ (k - 1)) /
    ((((q : ℝ) ^ (((k : ℝ) - 1) / 2)) : ℝ) : ℂ)) * rawKl k q u

variable {q k : ℕ} [Fact q.Prime]

lemma mem_tuples {x : Fin k → Fin q} {u : ℤ} :
    x ∈ tuples k q u ↔ (∀ i, 1 ≤ (x i).val) ∧
      (∏ i, ((x i).val : ZMod q)) = (u : ZMod q) := by
  simp only [tuples, mem_filter, mem_univ, true_and, prod_cast_iff]

lemma tuple_unit {x : Fin k → Fin q} (h : ∀ i, 1 ≤ (x i).val) (i : Fin k) :
    ((x i).val : ZMod q) ≠ 0 :=
  cast_ne_of_mem (mem_Icc.mpr ⟨h i, Nat.le_sub_one_of_lt (x i).isLt⟩)

lemma hyperKl_zero {u : ℤ} (hu : (u : ZMod q) = 0) :
    hyperKl k q u = 0 := by
  have hempty : tuples k q u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx, h⟩ := mem_tuples.mp hx
    exact (prod_ne_zero_iff.mpr fun i _ => tuple_unit hx i) (h.trans hu)
  rw [hyperKl, rawKl, hempty, sum_empty, mul_zero]

lemma hyperKl_congr {u v : ℤ} (h : (u : ZMod q) = (v : ZMod q)) :
    hyperKl k q u = hyperKl k q v := by
  have e : tuples k q u = tuples k q v := by
    ext x
    rw [mem_tuples, mem_tuples, h]
  rw [hyperKl, hyperKl, rawKl, rawKl, e]

def tupleOfUnits (v : Fin k → (ZMod q)ˣ) : Fin k → Fin q :=
  fun i => ⟨(v i : ZMod q).val, ZMod.val_lt _⟩

lemma cast_tupleOfUnits (v : Fin k → (ZMod q)ˣ) (i : Fin k) :
    ((tupleOfUnits v i).val : ZMod q) = (v i : ZMod q) :=
  ZMod.natCast_zmod_val _

lemma rawKl_eq_hyper {u : ℤ} (hu : (u : ZMod q) ≠ 0) :
    rawKl k q u =
      AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := q)) k (Units.mk0 _ hu) := by
  classical
  rw [rawKl, AddChar.hyperKloostermanSum_def]
  symm
  refine sum_bij (fun v _ => tupleOfUnits v) ?_ ?_ ?_ ?_
  · intro v hv
    apply mem_tuples.mpr
    refine ⟨fun i => (mem_Icc.mp (val_mem (v i).ne_zero)).1, ?_⟩
    simp only [cast_tupleOfUnits, ← Units.coe_prod, Units.mem_hyperbolaFinset.mp hv,
      Units.val_mk0]
  · intro v _ w _ h
    funext i
    apply Units.ext
    rw [← cast_tupleOfUnits v i, ← cast_tupleOfUnits w i, h]
  · intro x hx
    obtain ⟨hx, h⟩ := mem_tuples.mp hx
    let v : Fin k → (ZMod q)ˣ := fun i => Units.mk0 _ (tuple_unit hx i)
    have hv : ∀ i, (v i : ZMod q) = ((x i).val : ZMod q) := fun _ => rfl
    refine ⟨v, Units.mem_hyperbolaFinset.mpr ?_, ?_⟩
    · apply Units.ext
      rw [Units.coe_prod, Units.val_mk0]
      simpa only [hv] using h
    · funext i
      apply Fin.ext
      change (v i : ZMod q).val = (x i).val
      rw [hv, ZMod.val_natCast_of_lt (x i).isLt]
  · intro v _
    rw [phase_tuple]
    simp only [cast_tupleOfUnits]

lemma hyperKl_mod (k : ℕ) (u : ℤ) :
    hyperKl k q u = hyperKl k q ((u : ZMod q).val : ℤ) := by
  apply hyperKl_congr
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

def traceKl (k q : ℕ) (x : ZMod q) : ℂ := hyperKl k q (x.val : ℤ)

lemma traceKl_int (k : ℕ) (u : ℤ) :
    traceKl k q (u : ZMod q) = hyperKl k q u := (hyperKl_mod k u).symm

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

def mass (M : ℕ) (α : ℕ → ℂ) := ∑ m ∈ Icc 1 M, ‖α m‖
def energy (M : ℕ) (α : ℕ → ℂ) := ∑ m ∈ Icc 1 M, ‖α m‖ ^ 2
def profile (M : ℕ) (α : ℕ → ℂ) :=
  (mass M α) ^ ((1 : ℝ) / 2) * (energy M α) ^ ((1 : ℝ) / 4)

def gain (q M N : ℕ) :=
  ((((M : ℝ) ^ 2 * (N : ℝ) ^ 5) / (q : ℝ) ^ 3) ^ (-((1 : ℝ) / 12)))

def bilinear (M N n₀ : ℕ) (α : ℕ → ℂ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 M, α m * ∑ n ∈ Icc n₀ (n₀ + N - 1), F m n

lemma profile_nonneg (M : ℕ) (α : ℕ → ℂ) : 0 ≤ profile M α := by
  unfold profile mass energy
  positivity

lemma root_four (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

variable {k q : ℕ} [Fact q.Prime]

lemma std_nontrivial (q : ℕ) [Fact q.Prime] :
    (ZMod.stdAddChar (N := q)) ≠ 1 := by
  intro h
  have he : ZMod.stdAddChar (0 : ZMod q) = ZMod.stdAddChar (1 : ZMod q) := by
    rw [h]
    rfl
  exact zero_ne_one (ZMod.injective_stdAddChar he)

lemma rawKl_bound (hk : 1 ≤ k) {u : ℤ} (hu : (u : ZMod q) ≠ 0) :
    ‖rawKl k q u‖ ≤ (k : ℝ) * (q : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [rawKl_eq_hyper hu]
  simpa only [ZMod.card] using
    Dwork.deligne_hyperKloosterman_bound_proof (std_nontrivial q) hk (Units.mk0 _ hu)

lemma hyperKl_bound (hk : 1 ≤ k) (q : ℕ) [Fact q.Prime] (u : ℤ) :
    ‖hyperKl k q u‖ ≤ (k : ℝ) := by
  by_cases hu : (u : ZMod q) = 0
  · rw [hyperKl_zero hu, norm_zero]
    positivity
  have hp : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hb : 0 < (q : ℝ) ^ (((k : ℝ) - 1) / 2) := by positivity
  rw [hyperKl, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, one_div, inv_mul_le_iff₀ hb,
    mul_comm _ (k : ℝ)]
  exact rawKl_bound hk hu

lemma traceKl_bound (hk : 1 ≤ k) (x : ZMod q) :
    ‖traceKl k q x‖ ≤ (k : ℝ) := hyperKl_bound hk q _

def kmsSum (k q M N n₀ : ℕ) (c : ℤ) (α : ℕ → ℂ) : ℂ :=
  bilinear M N n₀ α (fun m n => hyperKl k q (c * (m : ℤ) * (n : ℤ)))

def kmsBound (C ε : ℝ) (q M N : ℕ) (α : ℕ → ℂ) : ℝ :=
  C * (q : ℝ) ^ ε * (mass M α) ^ ((1 : ℝ) / 2) *
    (energy M α) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) * N * gain q M N

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

variable {k q : ℕ} [Fact q.Prime]

def klFactor (k q : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (k - 1)) / (((q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

lemma klFactor_succ (hk : 1 ≤ k) (q : ℕ) [Fact q.Prime] :
    klFactor (k + 1) q = -((Real.sqrt (q : ℝ) : ℂ)⁻¹) * klFactor k q := by
  have h : (k + 1 - 1 : ℕ) = (k - 1) + 1 := by omega
  have he : (((k + 1 : ℕ) : ℝ) - 1) / 2 = ((k : ℝ) - 1) / 2 + 1 / 2 := by push_cast; ring
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  rw [klFactor, klFactor, h, pow_succ, he, Real.rpow_add hq, ← Real.sqrt_eq_rpow,
    Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma trace_unit (k : ℕ) (u : (ZMod q)ˣ) :
    traceKl k q u = klFactor k q * AddChar.hyperKloostermanSum ZMod.stdAddChar k u := by
  have h : ((((u : ZMod q).val : ℕ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact u.ne_zero
  rw [traceKl, hyperKl, rawKl_eq_hyper h]
  have hu : Units.mk0 _ h = u := by
    ext
    rw [Units.val_mk0, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hu]
  rfl

lemma units_sum_of_zero (f : ZMod q → ℂ) (hf : f 0 = 0) :
    (∑ t : (ZMod q)ˣ, f t) = ∑ t : ZMod q, f t := by
  have he : (∑ t ∈ (univ : Finset (ZMod q)).filter (· ≠ 0), f t) =
      ∑ t : ZMod q, f t := by
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : t = 0 <;> simp [h, hf]
  refine Eq.trans ?_ he
  refine sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _, u.ne_zero⟩
  · exact fun _ _ _ _ h => Units.ext h
  · exact fun t ht => ⟨Units.mk0 t (mem_filter.mp ht).2, mem_univ _, rfl⟩
  · exact fun _ _ => rfl

end KmsFkm

end

open Finset Fkm2014Kl KcSqrtLogInterval KcSqrtLogCutoff
noncomputable section
namespace KmsFkm

variable {k q : ℕ} [Fact q.Prime]

def additiveSum (f : ZMod q → ℂ) (h : ZMod q) :=
  ∑ y : ZMod q, f y * ZMod.stdAddChar (h * y)

end KmsFkm

end

open Finset Fkm2014Kl KcSqrtLogInterval KcSqrtLogCutoff
noncomputable section
namespace KmsFkm

variable {k q : ℕ} [Fact q.Prime]

lemma completed_interval (A B : ℕ) (hB : B ≤ q) (f : ZMod q → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ h, ‖additiveSum f h‖ ≤ D) :
    ‖∑ n ∈ Ico A B, f (n : ZMod q)‖ ≤ D * (3 + 2 * Real.log (q : ℝ)) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  rw [interval_sum_eq_fourier A B hB f, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h : ZMod q, D * kernelCap q (-h).val := by
      refine sum_le_sum fun h _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hb h) (intervalFourier_norm_le_cap q A (B - A) (by omega) (-h))
        (norm_nonneg _) hD
    _ ≤ _ := by
      have hneg : ∑ h : ZMod q, kernelCap q (-h).val = ∑ h : ZMod q, kernelCap q h.val :=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun h : ZMod q => kernelCap q h.val)
      rw [← mul_sum, hneg, mul_left_comm (q : ℝ)]
      exact mul_le_mul_of_nonneg_left cap_total hD

def row (k q : ℕ) (I : Finset ℕ) (x : ZMod q) :=
  ∑ n ∈ I, traceKl k q (x * (n : ZMod q))

lemma kms_rows (k q M N n₀ : ℕ) [Fact q.Prime] (c : ℤ) (α : ℕ → ℂ) :
    kmsSum k q M N n₀ c α =
      ∑ m ∈ Icc 1 M, α m * row k q (Icc n₀ (n₀ + N - 1)) ((c : ZMod q) * m) := by
  unfold kmsSum bilinear row
  refine sum_congr rfl fun m _ => ?_
  refine congrArg (α m * ·) (sum_congr rfl fun n _ => ?_)
  dsimp only
  rw [← traceKl_int (q := q)]
  push_cast
  rfl

end KmsFkm

end

open Finset Fkm2014Kl
open scoped ComplexConjugate
noncomputable section
namespace KmsFkm

variable {q : ℕ} [Fact q.Prime]

lemma cast_injective (I : Finset ℕ) (hI : ∀ n ∈ I, n < q) :
    Set.InjOn (fun n : ℕ => (n : ZMod q)) ↑I := by
  intro m hm n hn h
  have he := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (hI _ hm), ZMod.val_natCast_of_lt (hI _ hn)] at he

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

variable {k q M N n₀ : ℕ} [Fact q.Prime]

def rowsFourth (k q M N n₀ : ℕ) (c : ℤ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖row k q (Icc n₀ (n₀ + N - 1)) ((c : ZMod q) * m)‖ ^ 4

def kmsScale (q M N : ℕ) := (M : ℝ) ^ ((1 : ℝ) / 4) * N * gain q M N

lemma scale_nonneg (q M N : ℕ) : 0 ≤ kmsScale q M N := by
  unfold kmsScale gain
  positivity

omit [Fact q.Prime] in
lemma scale_pow (hq : 1 ≤ q) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    kmsScale q M N ^ 12 = (q : ℝ) ^ 3 * M * (N : ℝ) ^ 7 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hN0 : (0 : ℝ) < N := by positivity
  rw [kmsScale, gain, mul_pow, mul_pow, ← Real.rpow_mul_natCast hM0.le,
    ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 * (N : ℝ) ^ 5 / (q : ℝ) ^ 3)]
  norm_num only [Nat.cast_ofNat, show (1 / 4 : ℝ) * 12 = 3 by norm_num,
    show -(1 / 12 : ℝ) * 12 = -1 by norm_num, Real.rpow_neg_one]
  rw [show (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 3 by norm_num]
  field_simp

lemma weighted_fourth (M : ℕ) (α f : ℕ → ℂ) :
    ‖∑ m ∈ Icc 1 M, α m * f m‖ ≤ profile M α *
      (∑ m ∈ Icc 1 M, ‖f m‖ ^ 4) ^ ((1 : ℝ) / 4) := by
  let s := Icc 1 M
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun m => Real.sqrt ‖α m‖)
    (fun m => Real.sqrt ‖α m‖ * ‖f m‖)
  simp only [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), mul_pow,
    Real.sq_sqrt (norm_nonneg _)] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun m => ‖α m‖) (fun m => ‖f m‖ ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by decide] at h2
  have ht := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity)] at ht
  have hv := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), root_four _ (by positivity),
    root_four _ (by positivity), Real.sqrt_eq_rpow, ← mul_assoc] at hv
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact hv

lemma kms_of_fourth {C ε : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {c : ℤ} (α : ℕ → ℂ)
    (h : rowsFourth k q M N n₀ c ^ 3 ≤
      (C * (q : ℝ) ^ ε) ^ 12 * ((q : ℝ) ^ 3 * M * (N : ℝ) ^ 7)) :
    ‖kmsSum k q M N n₀ c α‖ ≤ kmsBound C ε q M N α := by
  have hr : 0 ≤ rowsFourth k q M N n₀ c := by unfold rowsFourth; positivity
  have hs := scale_nonneg q M N
  have hh : rowsFourth k q M N n₀ c ^ ((1 : ℝ) / 4) ≤
      C * (q : ℝ) ^ ε * kmsScale q M N := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity)
    rw [mul_pow, scale_pow hq hM hN, ← Real.rpow_mul_natCast hr]
    rw [show (1 : ℝ) / 4 * ↑(12 : ℕ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h
  rw [kms_rows]
  refine (weighted_fourth M α _).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (profile_nonneg M α)).trans_eq ?_
  unfold kmsScale profile kmsBound
  ring

lemma m_lt_q (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ N ^ 2)
    (hb : (M : ℝ) * N < (q : ℝ) ^ (3 / 2 : ℝ)) : M < q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have h := pow_lt_pow_left₀ hb (by positivity) (by norm_num : 2 ≠ 0)
  rw [mul_pow, ← Real.rpow_mul_natCast hq.le,
    show (3 / 2 : ℝ) * ↑(2 : ℕ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hnat : M ^ 2 * N ^ 2 < q ^ 3 := by exact_mod_cast h
  by_contra! h'
  have hle := Nat.mul_le_mul_left (M ^ 2) hMN
  rw [← pow_succ] at hle
  exact hnat.not_ge ((Nat.pow_le_pow_left h' 3).trans hle)

end KmsFkm

end

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Conjectures.Goldbach.Anon16Fermat5p19.StripFubini
import Mathlib.Analysis.Complex.ExponentialBounds

section
namespace Fermat519.Euler
open NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors Topology Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
abbrev NIdeal (K : Type*) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰
abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def primeIdeal (P : Place K) : NIdeal K :=
  ⟨P.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩

theorem prime_norm (P : Place K) : 2 ≤ Ideal.absNorm P.asIdeal := by
  have hp : 0 < Ideal.absNorm P.asIdeal := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal P)
  have hn : Ideal.absNorm P.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp P.isPrime.ne_top
  omega

theorem all_ideals_countable (K : Type*) [Field K] [NumberField K] :
    Countable (Ideal (𝓞 K)) := by
  have h : (Set.univ : Set (Ideal (𝓞 K))) = ⋃ n : ℕ, {I | Ideal.absNorm I = n} := by
    ext I; simp
  exact Set.countable_univ_iff.mp (h ▸ Set.countable_iUnion fun n =>
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable)

theorem places_countable (K : Type*) [Field K] [NumberField K] :
    Countable (Place K) := by
  let : Countable (Ideal (𝓞 K)) := all_ideals_countable K
  exact Function.Injective.countable (f := fun P : Place K => P.asIdeal)
    (fun _ _ h => HeightOneSpectrum.ext h)

private theorem point_ne {P Q : Place K} (h : P ≠ Q) : ¬ P.asIdeal ∣ Q.asIdeal :=
  fun hd => P.prime.not_isUnit ((P.isCoprime_of_ne Q h).isUnit_of_dvd hd)

private def allow (S : Finset (Place K)) (I : NIdeal K) : Prop :=
  ∀ P ∈ S, ¬ P.asIdeal ∣ I.val

private def sift (f : NIdeal K → ℂ) (S : Finset (Place K)) (I : NIdeal K) :=
  if allow S I then f I else 0

private def multiples (f : NIdeal K → ℂ) (S : Finset (Place K)) (P : Place K) (I : NIdeal K) :=
  if P.asIdeal ∣ I.val then sift f S I else 0

private theorem sift_norm (f : NIdeal K → ℂ) (S : Finset (Place K)) (I : NIdeal K) :
    ‖sift f S I‖ ≤ ‖f I‖ := by
  unfold sift; split; exact le_rfl; simp

private theorem multiples_norm (f : NIdeal K → ℂ) (S : Finset (Place K)) (P : Place K)
    (I : NIdeal K) : ‖multiples f S P I‖ ≤ ‖f I‖ := by
  unfold multiples; split; exact sift_norm _ _ _; simp

private theorem allow_mul {P : Place K} {S : Finset (Place K)} (hp : P ∉ S)
    (I : NIdeal K) : allow S (primeIdeal P * I) ↔ allow S I := by
  constructor
  · exact fun ha Q hQ hd => ha Q hQ (dvd_mul_of_dvd_right hd _)
  · intro ha Q hQ hd
    rcases Q.prime.dvd_or_dvd hd with h|h
    · exact point_ne (show Q ≠ P by rintro rfl;contradiction) h
    · exact ha Q hQ h

private theorem sift_insert (f : NIdeal K → ℂ) (S : Finset (Place K)) (P : Place K)
    (I : NIdeal K) :
    sift f (insert P S) I = sift f S I - multiples f S P I := by
  have h : allow (insert P S) I ↔ ¬P.asIdeal ∣ I.val ∧ allow S I := by
    simp only [allow,Finset.forall_mem_insert]
  by_cases hd : P.asIdeal ∣ I.val <;> simp [multiples,sift,h,hd]

private theorem mul_inj (P : Place K) : Function.Injective (fun I => primeIdeal P * I) := by
  intro I J he
  exact Subtype.ext (mul_left_cancel₀ P.prime.ne_zero (congrArg Subtype.val he))

private theorem supports (f : NIdeal K → ℂ) (S : Finset (Place K)) (P : Place K) :
    Function.support (multiples f S P) ⊆ Set.range (fun I => primeIdeal P * I) := by
  intro I hi
  have hd : P.asIdeal ∣ I.val := by
    by_contra hn
    exact hi (ite_eq_right hn)
  obtain ⟨J,hj⟩ := hd
  have hn : J ≠ 0 := by
    intro he; rw [he,mul_zero] at hj
    exact nonZeroDivisors.ne_zero I.property hj
  exact ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,Subtype.ext hj.symm⟩

private theorem sum_multiples (f : NIdeal K →* ℂ) {P : Place K} {S : Finset (Place K)}
    (hp : P ∉ S) : (∑' I, multiples f S P I) = f (primeIdeal P) * ∑' I, sift f S I := by
  rw [←(mul_inj P).tsum_eq (supports f S P),←tsum_mul_left]
  refine tsum_congr fun I => ?_
  have hd : P.asIdeal ∣ (primeIdeal P * I).val := dvd_mul_right P.asIdeal I.val
  simp only [multiples,ite_eq_left hd,sift,allow_mul hp,map_mul,mul_ite,mul_zero]

theorem finite_sift (f : NIdeal K →* ℂ) (hs : Summable f) (S : Finset (Place K)) :
    (∏ P ∈ S, (1 - f (primeIdeal P))) * (∑' I, f I) = ∑' I, sift f S I := by
  induction S using Finset.induction_on with
  | empty => simp [sift,allow]
  | @insert P S hp ih =>
    have h1 := hs.norm.of_norm_bounded (sift_norm f S)
    have h2 := hs.norm.of_norm_bounded (multiples_norm f S P)
    simp only [sift_insert f S P,Finset.prod_insert hp,mul_assoc,ih,h1.tsum_sub h2,
      sum_multiples f hp,sub_mul,one_mul]

private theorem limit_sift (f : NIdeal K → ℂ) (I : NIdeal K) :
    Tendsto (fun S => sift f S I) atTop (𝓝 (if I = 1 then f I else 0)) := by
  by_cases hi : I = 1
  · subst I
    have ha (S : Finset (Place K)) : allow S (1 : NIdeal K) :=
      fun P _ => P.prime.not_dvd_one
    simp only [sift,ha,ite_true]
    exact tendsto_const_nhds
  · rw [ite_eq_right hi]
    obtain ⟨P,hp,hle⟩ := I.val.exists_le_maximal
      (show I.val ≠ ⊤ from fun h => hi (Subtype.ext (h.trans Ideal.one_eq_top.symm)))
    have hn : P ≠ ⊥ := fun he => nonZeroDivisors.ne_zero I.property
      (le_bot_iff.mp (he ▸ hle))
    let Q : Place K := ⟨P,hp.isPrime,hn⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({Q} : Finset (Place K))] with S hS
    have h : ¬allow S I := fun ha => ha Q (hS (Finset.mem_singleton_self _))
      (Ideal.dvd_iff_le.mpr hle)
    exact (ite_eq_right h).symm

theorem residue_one (f : NIdeal K →* ℂ) (hs : Summable f) :
    Tendsto (fun S : Finset (Place K) => (∏ P ∈ S, (1 - f (primeIdeal P))) * (∑' I, f I))
      atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (f:=sift f) hs.norm (limit_sift f)
    (Eventually.of_forall (sift_norm f))
  simp only [tsum_ite_eq,map_one] at h
  simpa only [finite_sift f hs] using h

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors Topology Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
abbrev Index (K : Type*) [Field K] [NumberField K] := Place K × ℕ

def ppower (i : Index K) : NIdeal K := primeIdeal i.1 ^ (i.2+1)

theorem ppower_val (P : Place K) (m : ℕ) :
    (ppower (P,m)).val = P.asIdeal ^ (m+1) := by
  exact map_pow ((Ideal (𝓞 K))⁰).subtype (primeIdeal P) (m+1)

theorem ppower_inj : Function.Injective (ppower (K:=K)) := by
  rintro ⟨P,m⟩ ⟨Q,n⟩ h
  have hv := congrArg Subtype.val h
  rw [ppower_val,ppower_val] at hv
  have hd : P.asIdeal ∣ Q.asIdeal := P.prime.dvd_of_dvd_pow
    (hv ▸ (dvd_pow_self P.asIdeal (Nat.succ_ne_zero m)))
  have he : P = Q := by
    by_contra hn
    exact P.prime.not_isUnit ((P.isCoprime_of_ne Q hn).isUnit_of_dvd hd)
  subst Q
  have hw := congrArg Ideal.absNorm hv
  rw [map_pow,map_pow] at hw
  rw [Nat.succ.inj (Nat.pow_right_injective (prime_norm P) hw)]

def atom (f : NIdeal K →* ℂ) (i : Index K) :=
  f (primeIdeal i.1)^(i.2+1) / ((i.2:ℂ)+1)

theorem atom_summable {f : NIdeal K →* ℂ} (hs : Summable f) : Summable (atom f) := by
  refine (hs.comp_injective ppower_inj).norm.of_norm_bounded fun i => ?_
  rw [atom,norm_div,Function.comp_apply,ppower,map_pow]
  apply div_le_self (norm_nonneg _)
  rw [← Nat.cast_succ,Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos _

theorem exp_tsum_atom (f : NIdeal K →* ℂ) (hs : Summable f)
    (hp : ∀ P : Place K, ‖f (primeIdeal P)‖ < 1) :
    (∑' I, f I) = Complex.exp (∑' i, atom f i) := by
  have h0 (P : Place K) : 1-f (primeIdeal P) ≠ 0 := by
    intro he
    have h := hp P
    rw [← sub_eq_zero.mp he,norm_one] at h
    exact lt_irrefl _ h
  have hpa (P : Place K) : HasSum (fun m : ℕ => atom f (P,m)) (-Complex.log (1-f (primeIdeal P))) := by
    simp only [atom]
    exact Complex.hasSum_taylorSeries_neg_log' (hp P)
  have hl : HasSum (fun P : Place K => Complex.log (1 - f (primeIdeal P))) (-(∑' i, atom f i)) := by
    have h := (atom_summable hs).hasSum.prod_fiberwise
      (g := fun P => -Complex.log (1-f (primeIdeal P)))
      hpa
    simpa only [neg_neg] using h.neg
  have hr : Tendsto (fun S : Finset (Place K) => ∏ P ∈ S, (1 - f (primeIdeal P))) atTop
      (𝓝 (Complex.exp (-(∑' i, atom f i)))) :=
    Complex.hasProd_of_hasSum_log (f:=fun P => 1 - f (primeIdeal P)) h0 hl
  have hh := tendsto_nhds_unique (hr.mul_const (∑' I, f I)) (residue_one f hs)
  rw [Complex.exp_neg,←div_eq_inv_mul,div_eq_iff (Complex.exp_ne_zero _),one_mul] at hh
  exact hh

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField IsDedekindDomain Filter Fermat519.Strip
open scoped nonZeroDivisors Topology Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def Y (i : Index K) : ℝ := (i.2+1:ℝ)*Real.log (Ideal.absNorm i.1.asIdeal : ℝ)
def H (χ : ClassGroup (𝓞 K) →* ℂ) (i : Index K) : ℝ :=
  (χ (ClassGroup.mk0 (primeIdeal i.1))).re^(i.2+1) / (i.2+1:ℝ)

theorem Y_bound (i : Index K) : 1/2 ≤ Y i := by
  have he : (2:ℝ) ≤ (Ideal.absNorm i.1.asIdeal : ℝ) := by exact_mod_cast prime_norm i.1
  have hl := Real.log_le_log (by norm_num) he
  rw [Y]
  have hh : 1/2 ≤ Real.log (Ideal.absNorm i.1.asIdeal : ℝ) := by
    linarith [Real.log_two_gt_d9]
  exact hh.trans (le_mul_of_one_le_left (by linarith) (by simp))

def euler (χ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ) : NIdeal K →* ℂ where
  toFun I := χ (ClassGroup.mk0 I) * (Ideal.absNorm I.val : ℂ) ^ (-s)
  map_one' := by rw [Submonoid.coe_one,map_one,map_one,map_one,Nat.cast_one,Complex.one_cpow,mul_one]
  map_mul' I J := by
    rw [Submonoid.coe_mul,map_mul,map_mul,map_mul,Nat.cast_mul]
    simp only [← Complex.ofReal_natCast]
    rw [Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    ring

theorem euler_eq (χ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ) (P : Place K) :
    euler χ s (primeIdeal P) = χ (ClassGroup.mk0 (primeIdeal P)) *
      Complex.exp (-s * (Real.log (Ideal.absNorm P.asIdeal : ℝ):ℂ)) := by
  have hp := prime_norm P
  have hn : 0 < Ideal.absNorm P.asIdeal := by omega
  change χ _ * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) = _
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), ←Complex.ofReal_natCast,
    ←Complex.ofReal_log (by positivity),mul_comm (↑(Real.log _):ℂ) (-s)]

variable {χ : ClassGroup (𝓞 K) →* ℂ} (hq : ∀ g, χ g ^ 2 = 1)
include hq

theorem euler_lt {s : ℂ} (hs : 1 < s.re) (P : Place K) : ‖euler χ s (primeIdeal P)‖ < 1 := by
  have hp : 1 < (Ideal.absNorm P.asIdeal : ℝ) := by exact_mod_cast prime_norm P
  have hn : ‖χ (ClassGroup.mk0 (primeIdeal P))‖ = 1 := by
    rcases sq_eq_one_iff.mp (hq (ClassGroup.mk0 (primeIdeal P))) with e|e <;> simp [e]
  rw [euler_eq,norm_mul,hn,one_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos hp))

theorem atom_eq (s : ℂ) (i : Index K) :
    atom (euler χ s) i = ↑(H χ i) * Complex.exp (-s*(Y i:ℂ)) := by
  have hh : (((χ (ClassGroup.mk0 (primeIdeal i.1))).re):ℂ) =
      χ (ClassGroup.mk0 (primeIdeal i.1)) := by
    rcases sq_eq_one_iff.mp (hq (ClassGroup.mk0 (primeIdeal i.1))) with e|e <;> simp [e]
  rw [atom,euler_eq,mul_pow,←Complex.exp_nat_mul,H,Y,Complex.ofReal_div,Complex.ofReal_pow,hh]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_succ]
  rw [show ((i.2:ℂ)+1)*(-s*(Real.log (Ideal.absNorm i.1.asIdeal : ℝ):ℂ)) =
      -s*(((i.2:ℂ)+1)*(Real.log (Ideal.absNorm i.1.asIdeal : ℝ):ℂ)) by ring]
  ring

theorem atom_real (s t : ℝ) (i : Index K) :
    (atom (euler χ (atHeight t s)) i).re = coeff Y (H χ) s i * Real.cos (t*Y i) := by
  rw [atom_eq hq,Complex.re_ofReal_mul,Complex.exp_re,coeff]
  simp [atHeight,Complex.mul_re,Complex.mul_im,mul_assoc]

theorem atom_norm (s : ℂ) (i : Index K) :
    ‖atom (euler χ s) i‖ = |H χ i| * Real.exp (-(s.re*Y i)) := by
  rw [atom_eq hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  simp [Complex.mul_re]

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField IsDedekindDomain Filter Fermat519.Strip
open scoped nonZeroDivisors Topology Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {χ : ClassGroup (𝓞 K) →* ℂ} (hq : ∀ g, χ g ^ 2 = 1)
include hq

theorem seriesControl {c : ℝ} (hs : Summable (euler χ c)) :
    SeriesControl Y (H χ) c := by
  have h := (atom_summable hs).norm
  simp_rw [atom_norm hq,Complex.ofReal_re] at h
  exact ⟨Y_bound,h⟩

theorem euler_boundary {s t : ℝ} (hs : 1 < s) (hsum : Summable (euler χ (atHeight t s))) :
    ‖∑' I, euler χ (atHeight t s) I‖ =
      Real.exp (∑' i, coeff Y (H χ) s i * Real.cos (t*Y i)) := by
  rw [exp_tsum_atom _ hsum (euler_lt hq (by rw [atHeight_re]; exact hs)),Complex.norm_exp,
    Complex.re_tsum (atom_summable hsum)]
  simp_rw [atom_real hq]

end
end Fermat519.Euler
end

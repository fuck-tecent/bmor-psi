import Mathlib

section BundleSourceCubicTrace
namespace CubicDiagonal
noncomputable section

theorem cubic_trace {z : ℂ} (hz : z ^ 3 = 1) :
    z + star z = if z = 1 then 2 else -1 := by
  by_cases h : z = 1
  · norm_num [h]
  have hnorm : ‖z‖ ^ 3 = 1 := by simpa using congrArg (fun w : ℂ => ‖w‖) hz
  have hu : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
    (hnorm.trans (one_pow 3).symm)
  have hc : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have z0 : z ≠ 0 := by intro hz0; simp [hz0] at hz
  have hinv : star z = z ^ 2 := by
    apply mul_left_cancel₀ z0
    rw [hc, ← pow_succ', hz]
  have hf : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    calc
      _ = z ^ 3 - 1 := by ring
      _ = 0 := by rw [hz, sub_self]
  have hsum : z ^ 2 + z + 1 = 0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h)
  rw [hinv, if_neg h]
  linear_combination hsum

theorem exists_cubic_trace_char (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h3 : 3 ∣ Fintype.card F - 1) :
    ∃ χ : MulChar F ℂ, χ ≠ 1 ∧ (∀ x, ‖χ x‖ ≤ 1) ∧
      ∀ x : F, x ≠ 0 →
        χ x + star (χ x) = if x ^ ((Fintype.card F - 1) / 3) = 1 then 2 else -1 := by
  classical
  let k := (Fintype.card F - 1) / 3
  have hk : Fintype.card Fˣ = 3 * k := by
    rw [Fintype.card_units, Nat.mul_div_cancel' h3]
  have hk0 : 0 < k := by
    have hFF := Fintype.one_lt_card (α := F)
    have hF : 0 < Fintype.card F - 1 := by omega
    rw [← Fintype.card_units] at hF
    have := hk
    omega
  let ξ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let ζ : ℂˣ := (hξ.isUnit (by decide : (3 : ℕ) ≠ 0)).unit
  have hζ : ζ ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
    apply (mem_rootsOfUnity _ _).mpr
    apply Units.ext
    change ξ ^ Fintype.card Fˣ = 1
    exact (hξ.pow_eq_one_iff_dvd _).mpr (hk ▸ dvd_mul_right 3 k)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let χ := MulChar.ofRootOfUnity hζ hg
  have hχg : χ (g : F) = ξ := MulChar.ofRootOfUnity_spec hζ hg
  have hgen : orderOf g = 3 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hk]
  have hgneq : χ ≠ 1 := by
    intro hh
    have hξ1 : ξ = 1 := by
      rw [← hχg, hh]
      exact MulChar.one_apply g.isUnit
    exact (by decide : ¬ 3 ∣ (1 : ℕ)) ((hξ.pow_eq_one_iff_dvd 1).mp (by simpa using hξ1))
  have hroot (x : F) (hx : x ≠ 0) : (χ x) ^ 3 = 1 ∧
      (χ x = 1 ↔ x ^ k = 1) := by
    let u := Units.mk0 x hx
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).mpr (hg u)
    have hxg : (g : F) ^ j = x := by
      exact congrArg (fun v : Fˣ => (v : F)) hj
    have hχ : χ x = ξ ^ j := by rw [← hxg, map_pow, hχg]
    have hxcase : x ^ k = 1 ↔ 3 ∣ j := by
      rw [← hxg, ← pow_mul]
      change (↑(g ^ (j*k)) : F) = 1 ↔ 3 ∣ j
      rw [Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one, hgen]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t, Nat.eq_of_mul_eq_mul_right hk0 ?_⟩
        exact ht.trans (by ring)
      · rintro ⟨t, rfl⟩
        exact ⟨t, by ring⟩
    constructor
    · rw [hχ, ← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
    · rw [hχ, hξ.pow_eq_one_iff_dvd, hxcase]
  refine ⟨χ, hgneq, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · rw [hx, χ.map_zero, norm_zero]
      exact zero_le_one
    have hp : ‖χ x‖ ^ 3 = 1 := by
      simpa using congrArg (fun w : ℂ => ‖w‖) (hroot x hx).1
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one
      (by decide : (3 : ℕ) ≠ 0)).mp (hp.trans (one_pow 3).symm))
  · intro x hx
    obtain ⟨hp, hiff⟩ := hroot x hx
    rw [cubic_trace hp]
    change (if χ x = 1 then (2 : ℂ) else -1) = if x ^ k = 1 then 2 else -1
    by_cases hc : χ x = 1
    · simp [hc, hiff.mp hc]
    · have hd : ¬ x ^ k = 1 := fun he => hc (hiff.mpr he)
      simp [hc, hd]

theorem exists_zmod_cubic_trace (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ (∀ x, ‖χ x‖ ≤ 1) ∧
      ∀ x : ℕ, ¬ p ∣ x →
        χ (x : ZMod p) + star (χ (x : ZMod p)) =
          if x ^ ((p - 1) / 3) % p = 1 then 2 else -1 := by
  have hp' : Nat.Prime p := Fact.out
  have hp3 : 3 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h3 : 3 ∣ Fintype.card (ZMod p) - 1 := by simpa only [ZMod.card] using hp3
  obtain ⟨χ, hχ, hb, ht⟩ := exists_cubic_trace_char (ZMod p) h3
  refine ⟨χ, hχ, hb, ?_⟩
  intro x hx
  have hx' : (x : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [ht _ hx', ZMod.card]
  have hi : ((x : ZMod p) ^ ((p - 1) / 3) = 1) ↔ (x ^ ((p - 1) / 3)) % p = 1 := by
    rw [← Nat.cast_pow]
    simpa only [Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt hp'.one_lt] using
      (ZMod.natCast_eq_natCast_iff (x ^ ((p - 1) / 3)) 1 p)
  by_cases h : x ^ ((p - 1) / 3) % p = 1
  · simp [h, hi.mpr h]
  · have h' : ¬ ((x : ZMod p) ^ ((p - 1) / 3) = 1) := fun he => h (hi.mp he)
    simp [h, h']

end
end CubicDiagonal

end BundleSourceCubicTrace

section BundleSourceCubicPrimePowers
/-! Small dependency slice adapted from the official verified
Conjectures.Goldbach.LiouvilleReflectedMoments, GoldbachOffline.PrimePowerMark.
-/
namespace CubicDiagonal
open Finset Nat
open scoped Classical
noncomputable section
def higherPrimePowers (U:ℕ):Finset ℕ:=
  (Icc 1 U).filter (fun n=>IsPrimePow n/\ ¬n.Prime)
theorem higherPrimePowers_card_le (U:ℕ) :
    (higherPrimePowers U).card<=U.sqrt*U.log2:=by
  let S:=(Icc 1 U.sqrt) ×ˢ (Icc 1 U.log2)
  have h:higherPrimePowers U⊆S.image (fun pe:ℕ×ℕ=>pe.1^pe.2):=by
    intro n hn
    obtain ⟨hnU,hnPP,hnNP⟩ :=mem_filter.mp hn
    obtain ⟨p,e,hp,he,hnp⟩ :=(isPrimePow_nat_iff n).mp hnPP
    have he2:2<=e:=by
      by_contra! h
      have he1:e=1:=by omega
      exact hnNP (by simpa [<-hnp,he1] using hp)
    have hpU:p<=U.sqrt:=Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos he2).trans
      (by simpa [hnp] using (mem_Icc.mp hnU).2))
    have h2U:2^e<=U:=(Nat.pow_le_pow_left hp.two_le _).trans (by simpa [hnp] using (mem_Icc.mp hnU).2)
    have hU:0<U:=(by positivity:0<(2:ℕ)^e).trans_le h2U
    have heU:e<=U.log2:=(Nat.le_log2 hU.ne').mpr h2U
    exact mem_image.mpr ⟨(p,e),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos,hpU⟩,mem_Icc.mpr ⟨he,heU⟩⟩,hnp⟩
  calc
    _<=(S.image (fun pe:ℕ×ℕ=>pe.1^pe.2)).card:=card_le_card h
    _<=S.card:=card_image_le
    _=_:=by simp [S,Nat.card_Icc]
theorem higherPrimePowers_card_rpow (U:ℕ) :
    ((higherPrimePowers U).card:ℝ)<=
      ((40:ℝ)/(11*Real.log 2))*(U:ℝ)^(31/40:ℝ):=by
  have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
  have hlog:=(Real.log2_le_logb U).trans
    (show Real.logb 2 (U:ℝ)<=((U:ℝ)^(11/40:ℝ)/(11/40))/(Real.log 2) from
      div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div U (by norm_num)) hlog2.le)
  have hsqrt:(U.sqrt:ℝ)<=(U:ℝ)^(1/2:ℝ):=by
    rw [<-Real.sqrt_eq_rpow, <-Real.sqrt_sq (Nat.cast_nonneg U.sqrt)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' U)
  calc
    _<=(U.sqrt:ℝ)*(U.log2:ℝ):=by exact_mod_cast higherPrimePowers_card_le U
    _<=(U:ℝ)^(1/2:ℝ)*(((U:ℝ)^(11/40:ℝ)/(11/40))/(Real.log 2)):=
      mul_le_mul hsqrt hlog (by positivity) (by positivity)
    _=_:=by
      rw [<-mul_div_assoc,<-mul_div_assoc,<-Real.rpow_add_of_nonneg (by positivity:0<=(U:ℝ))
        (by norm_num:0<=(1/2:ℝ)) (by norm_num:0<=(11/40:ℝ)),
        show (1/2:ℝ)+11/40=31/40 by norm_num]
      ring

def primeWeightError (q : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt q / Real.log (q : ℝ) - if q.Prime then 1 else 0

theorem primeWeightError_abs (q : ℕ) (hq : 1 < q) :
    |primeWeightError q| ≤ if IsPrimePow q ∧ ¬q.Prime then 1 else 0 := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  by_cases hprime : q.Prime
  · rw [primeWeightError, ArithmeticFunction.vonMangoldt_apply_prime hprime,
      div_self hp.ne']
    simp [hprime]
  by_cases hpp : IsPrimePow q
  · simp only [primeWeightError, hprime, if_false, sub_zero, hpp, not_false_eq_true, and_self,
      if_true]
    rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hp.le)]
    exact (div_le_one hp).mpr (ArithmeticFunction.vonMangoldt_le_log (n := q))
  · rw [primeWeightError, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    simp [hprime, hpp]

theorem prime_weight_row_error (P : Finset ℕ) (N U : ℕ) (c : ℕ → ℂ)
    (hP : ∀ p ∈ P, p ≤ N ∧ 1 < N-p ∧ N-p ≤ U)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    ‖∑ p ∈ P, (primeWeightError (N-p) : ℂ) * c p‖ ≤
      ((higherPrimePowers U).card : ℝ) := by
  let E := P.filter (fun p => IsPrimePow (N-p) ∧ ¬(N-p).Prime)
  have hm : (E.image (fun p => N-p)) ⊆ higherPrimePowers U := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpP, hpPP⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hlo, hhi⟩ := hP p hpP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.le, hhi⟩, hpPP⟩
  have hi : Set.InjOn (fun p => N-p) (↑E : Set ℕ) := by
    intro p hp r hr h
    have hpn := (hP p (Finset.mem_filter.mp hp).1).1
    have hrn := (hP r (Finset.mem_filter.mp hr).1).1
    change N-p = N-r at h
    omega
  have hcard : E.card ≤ (higherPrimePowers U).card := by
    rw [← Finset.card_image_of_injOn hi]
    exact Finset.card_le_card hm
  calc
    _ ≤ ∑ p ∈ P, ‖(primeWeightError (N-p) : ℂ) * c p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, (if IsPrimePow (N-p) ∧ ¬(N-p).Prime then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hc p hp)).trans
        (primeWeightError_abs _ (hP p hp).2.1)
    _ = E.card := by simp [E, Finset.sum_filter]
    _ ≤ _ := by exact_mod_cast hcard

end
end CubicDiagonal

end BundleSourceCubicPrimePowers

section BundleSourceCubicVaughan
/-! A standalone version of the exact Vaughan identity and factor support
for the cubic diagonal route. The convolution rearrangement is also used
in Goldbach's B13BilateralVaughanReduction and RoughFifthMass. -/
namespace CubicDiagonal
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def afCut (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ T then f n else 0, by simp⟩
@[simp] theorem afCut_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    afCut T f n = (if n ≤ T then f n else 0) := rfl

theorem afTail_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    (f - afCut T f) n = (if T < n then f n else 0) := by
  change f n - afCut T f n = _
  by_cases h : n ≤ T
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem cubic_vaughan (U V : ℕ) :
    let M := (μ : ArithmeticFunction ℝ)
    let Z := (ζ : ArithmeticFunction ℝ)
    let u := afCut U M
    let v := afCut V vonMangoldt
    vonMangoldt = v + u * ArithmeticFunction.log - (u * v) * Z +
      ((M - u) * Z) * (vonMangoldt - v) := by
  let M := (μ : ArithmeticFunction ℝ)
  let Z := (ζ : ArithmeticFunction ℝ)
  let u := afCut U M
  let v := afCut V vonMangoldt
  change vonMangoldt = v + u * ArithmeticFunction.log - (u * v) * Z +
    ((M - u) * Z) * (vonMangoldt - v)
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  change vonMangoldt = v + u * (vonMangoldt * Z) - (u * v) * Z +
    ((M - u) * Z) * (vonMangoldt - v)
  have h : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (M * Z) * vonMangoldt + (1 - M * Z) * v := by rw [h]; simp
    _ = _ := by ring

theorem first_convolution_supported (U V n : ℕ) (hn : U * V < n)
    (f g : ArithmeticFunction ℝ) : (afCut U f * afCut V g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have hm := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases h₁ : ab.1 ≤ U
  · have h₂ : ¬ ab.2 ≤ V := fun h =>
      (Nat.not_le.mpr hn) (hm ▸ Nat.mul_le_mul h₁ h)
    simp [h₂]
  · simp [h₁]

theorem tail_convolution_zeta_vanishes (U n : ℕ) (hn : n ≤ U)
    (f : ArithmeticFunction ℝ) :
    ((f - afCut U f) * (ζ : ArithmeticFunction ℝ)) n = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hdU : d ≤ U := (Nat.le_of_dvd hn₀ (Nat.mem_divisors.mp hd).1).trans hn
  rw [afTail_apply, if_neg (Nat.not_lt.mpr hdU)]

theorem vaughan_last_factors (U V n : ℕ) (f g : ArithmeticFunction ℝ) :
    ((((f - afCut U f) * (ζ : ArithmeticFunction ℝ)) * (g - afCut V g))) n =
      ∑ ab ∈ n.divisorsAntidiagonal.filter (fun ab => U < ab.1 ∧ V < ab.2),
        ((f - afCut U f) * (ζ : ArithmeticFunction ℝ)) ab.1 * g ab.2 := by
  classical
  rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ab _
  by_cases ha : U < ab.1
  · rw [afTail_apply]
    by_cases hb : V < ab.2 <;> simp [ha, hb]
  · have heq := tail_convolution_zeta_vanishes U ab.1 (Nat.le_of_not_gt ha) f
    simp [ha, heq]

end
end CubicDiagonal

end BundleSourceCubicVaughan

section BundleSourceCubicWeighted
namespace CubicDiagonal
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

/-- Only partners in the dyadic interval are retained. Dividing by log at
the partner makes the genuine prime terms have weight exactly one. -/
def partnerRows (P : Finset ℕ) (X N : ℕ) : Finset ℕ :=
  P.filter (fun p => X < N-p ∧ N-p ≤ 2*X)

def afRow (P : Finset ℕ) (X N : ℕ) (χ : ℕ → ℕ → ℂ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ p ∈ partnerRows P X N, (f (N-p) / Real.log (N-p : ℕ) : ℝ) * χ p (N-p)

def primeRow (P : Finset ℕ) (X N : ℕ) (χ : ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ (partnerRows P X N).filter (fun p => (N-p).Prime), χ p (N-p)

theorem afRow_add (P : Finset ℕ) (X N : ℕ) (χ : ℕ → ℕ → ℂ) (f g : ArithmeticFunction ℝ) :
    afRow P X N χ (f + g) = afRow P X N χ f + afRow P X N χ g := by
  simp only [afRow, ArithmeticFunction.add_apply, add_div, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem afRow_sub (P : Finset ℕ) (X N : ℕ) (χ : ℕ → ℕ → ℂ) (f g : ArithmeticFunction ℝ) :
    afRow P X N χ (f - g) = afRow P X N χ f - afRow P X N χ g := by
  unfold afRow
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  change ((f (N-p) - g (N-p)) / Real.log (N-p : ℕ) : ℝ) * χ p (N-p) = _
  rw [sub_div, Complex.ofReal_sub, sub_mul]

theorem afRow_cut_vanish (P : Finset ℕ) (X N V : ℕ) (hV : V ≤ X)
    (χ : ℕ → ℕ → ℂ) (f : ArithmeticFunction ℝ) :
    afRow P X N χ (afCut V f) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hgt := (mem_filter.mp hp).2.1
  have hpV : ¬N-p ≤ V := Nat.not_le.mpr (hV.trans_lt hgt)
  simp [hpV]

theorem vaughan_row (P : Finset ℕ) (X N U V : ℕ) (hV : V ≤ X) (χ : ℕ → ℕ → ℂ) :
    let M := (μ : ArithmeticFunction ℝ)
    let Z := (ζ : ArithmeticFunction ℝ)
    let u := afCut U M
    let v := afCut V vonMangoldt
    afRow P X N χ vonMangoldt =
      afRow P X N χ (u * ArithmeticFunction.log) -
      afRow P X N χ ((u * v) * Z) +
      afRow P X N χ (((M - u) * Z) * (vonMangoldt - v)) := by
  have hh := congrArg (afRow P X N χ) (cubic_vaughan U V)
  simpa only [afRow_add, afRow_sub, afRow_cut_vanish P X N V hV χ vonMangoldt,
    zero_add] using hh

theorem weighted_prime_diff_eq (P : Finset ℕ) (X N : ℕ) (χ : ℕ → ℕ → ℂ) :
    afRow P X N χ vonMangoldt - primeRow P X N χ =
      ∑ p ∈ partnerRows P X N, (primeWeightError (N-p) : ℂ) * χ p (N-p) := by
  unfold afRow primeRow
  rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : (N-p).Prime <;> simp [hp, primeWeightError, sub_mul]

theorem weighted_prime_diff_norm (P : Finset ℕ) (X N : ℕ) (hX : 1 ≤ X)
    (χ : ℕ → ℕ → ℂ) (hc : ∀ p ∈ P, ‖χ p (N-p)‖ ≤ 1) :
    ‖afRow P X N χ vonMangoldt - primeRow P X N χ‖ ≤
      ((higherPrimePowers (2*X)).card : ℝ) := by
  rw [weighted_prime_diff_eq]
  apply prime_weight_row_error (partnerRows P X N) N (2*X)
  · intro p hp
    obtain ⟨_, hlow, hhigh⟩ := mem_filter.mp hp
    have hpN : p ≤ N := by omega
    exact ⟨hpN, hX.trans_lt hlow, hhigh⟩
  · intro p hp
    exact hc p (mem_filter.mp hp).1

end
end CubicDiagonal

end BundleSourceCubicWeighted

section BundleSourceCubicExponent
namespace CubicDiagonal

/-- Turn a real dyadic power bound into precisely the integer exponent in the
frozen target, without rounding an asserted constant downward. -/
theorem integer_power_finish (C : ℝ) (hC : 0 < C) (ζ : ℝ)
    (k X E : ℕ) (hk : 1 ≤ k) (hX : 1 ≤ X) (hs : 1 ≤ ζ * (k : ℝ))
    (h : (E : ℝ) ≤ C * (X : ℝ) ^ (3 - ζ)) :
    E ^ k ≤ (⌈C ^ k⌉₊) * X ^ (3 * k - 1) := by
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXnonneg : (0 : ℝ) ≤ X := by positivity
  have hEnonneg : (0 : ℝ) ≤ E := by positivity
  have hk3 : 1 ≤ 3 * k := by omega
  have hexp : (3 - ζ) * (k : ℝ) ≤ ((3 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk3, Nat.cast_mul]
    push_cast
    nlinarith only [hs]
  have hpow : ((E : ℝ) ^ k) ≤ C ^ k * (X : ℝ) ^ (3 * k - 1 : ℕ) := by
    calc
      _ ≤ (C * (X : ℝ) ^ (3 - ζ)) ^ k := pow_le_pow_left₀ hEnonneg h _
      _ = C ^ k * (X : ℝ) ^ ((3 - ζ) * (k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hXnonneg, Real.rpow_natCast]
      _ ≤ C ^ k * (X : ℝ) ^ (3 * k - 1 : ℕ) := by
        have hh : (X : ℝ) ^ ((3 - ζ) * (k : ℝ)) ≤ (X : ℝ) ^ (3 * k - 1 : ℕ) := by
          simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hXreal hexp
        exact mul_le_mul_of_nonneg_left hh (pow_nonneg hC.le k)
  exact_mod_cast hpow.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pow_nonneg hXnonneg _))

end CubicDiagonal

end BundleSourceCubicExponent

section BundleSourceCoreReduction
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

def weightedRow (P : Finset ℤ) (χ : ℤ → ℤ → ℂ) (N p : ℤ) : ℂ :=
  if N-p ∈ P then χ p (N-p) else 0

def diagonal (P : Finset ℤ) (χ : ℤ → ℤ → ℂ) (N : ℤ) : ℂ :=
  ∑ p ∈ P, weightedRow P χ N p

def conductors (P : Finset ℤ) (h : ℤ) : Finset ℤ :=
  P.filter fun p => p+h ∈ P

def inner (χ : ℤ → ℤ → ℂ) (h n p : ℤ) : ℂ :=
  χ p n * conj (χ (p+h) (n-h))

def gram (P : Finset ℤ) (χ : ℤ → ℤ → ℂ) (h n : ℤ) : ℂ :=
  ∑ p ∈ conductors P h, inner χ h n p

def dyadic (X : ℤ) : Finset ℤ := Finset.Icc (X+1) (2*X)

def shifts (X : ℤ) : Finset ℤ := Finset.Icc (1-X) (X-1)

def partnerWindow (X h : ℤ) : Finset ℤ :=
  Finset.Icc (X+1+max 0 h) (2*X+min 0 h)

lemma mem_partnerWindow (X h n : ℤ) :
    n ∈ partnerWindow X h ↔ n ∈ dyadic X ∧ n-h ∈ dyadic X := by
  simp only [partnerWindow, dyadic, Finset.mem_Icc]
  omega

lemma shifts_of_pair {X n m : ℤ} (hn : n ∈ dyadic X) (hm : m ∈ dyadic X) :
    n-m ∈ shifts X := by
  simp only [dyadic, Finset.mem_Icc] at hn hm
  simp only [shifts, Finset.mem_Icc]
  omega

lemma card_partnerWindow {X h : ℤ} (hh : h ∈ shifts X) :
    ((partnerWindow X h).card : ℤ) = X - |h| := by
  simp only [shifts, Finset.mem_Icc] at hh
  rw [partnerWindow, Int.card_Icc]
  by_cases hh' : 0 ≤ h
  · rw [abs_of_nonneg hh', max_eq_right hh', min_eq_left hh']
    omega
  · have hh'' : h ≤ 0 := by omega
    rw [abs_of_nonpos hh'', max_eq_left hh'', min_eq_right hh'']
    omega

lemma card_dyadic {X : ℤ} (hX : 0 ≤ X) : ((dyadic X).card : ℤ) = X := by
  rw [dyadic, Int.card_Icc]
  omega

/-- Exact reindexing of the two partner windows, with no periodic wraparound. -/
theorem partner_reindex {R : Type*} [AddCommMonoid R]
    (X : ℤ) (f : ℤ → ℤ → R) :
    (∑ a ∈ (dyadic X) ×ˢ (dyadic X), f (a.1-a.2) a.1)
      = ∑ h ∈ shifts X, ∑ n ∈ partnerWindow X h, f h n := by
  rw [Finset.sum_sigma' (shifts X) (partnerWindow X) f]
  refine Finset.sum_nbij' (fun a => ⟨a.1-a.2, a.1⟩) (fun b => (b.2, b.2-b.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,m⟩ ha
    obtain ⟨hn,hm⟩ := Finset.mem_product.mp ha
    refine Finset.mem_sigma.mpr ⟨shifts_of_pair hn hm, (mem_partnerWindow _ _ _).mpr ⟨hn, ?_⟩⟩
    rwa [show n-(n-m)=m by omega]
  · intro b hb
    exact Finset.mem_product.mpr ((mem_partnerWindow _ _ _).mp (Finset.mem_sigma.mp hb).2)
  · rintro ⟨n,m⟩ _
    simp [show n-(n-m)=m by omega]
  · rintro ⟨h,n⟩ _
    simp [show n-(n-h)=h by omega]
  · rintro ⟨n,m⟩ _
    rfl

/-- Fix the first conductor p. A surviving row pair has unique coordinates n=N-p,m=N-r;
the inverse is N=p+n, r=p+n-m. -/
private theorem fixed_first_reindex (P J : Finset ℤ) (χ : ℤ → ℤ → ℂ)
    (hJ : ∀ p ∈ P, ∀ n ∈ P, p+n ∈ J) (p : ℤ) (hp : p ∈ P) :
    (∑ N ∈ J, ∑ r ∈ P, weightedRow P χ N p * conj (weightedRow P χ N r))
      = ∑ a ∈ P ×ˢ P, if p+(a.1-a.2) ∈ P then inner χ (a.1-a.2) a.1 p else 0 := by
  rw [← Finset.sum_product']
  let S := (J ×ˢ P).filter (fun b : ℤ × ℤ => b.1-p ∈ P ∧ b.1-b.2 ∈ P)
  let T := (P ×ˢ P).filter (fun a : ℤ × ℤ => p+(a.1-a.2) ∈ P)
  calc
    _ = ∑ b ∈ S, χ p (b.1-p) * conj (χ b.2 (b.1-b.2)) := by
      simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases h1 : b.1-p ∈ P <;> by_cases h2 : b.1-b.2 ∈ P <;> simp [weightedRow, h1, h2]
    _ = ∑ a ∈ T, inner χ (a.1-a.2) a.1 p := by
      refine Finset.sum_nbij' (fun b => (b.1-p,b.1-b.2)) (fun a => (p+a.1,p+(a.1-a.2))) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨N,r⟩ hb
        obtain ⟨hJP, hn, hm⟩ := Finset.mem_filter.mp hb
        have hr := (Finset.mem_product.mp hJP).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩, by
          change p+((N-p)-(N-r)) ∈ P
          rwa [show p+((N-p)-(N-r))=r by omega]⟩
      · rintro ⟨n,m⟩ ha
        obtain ⟨hPP, hr⟩ := Finset.mem_filter.mp ha
        obtain ⟨hn,hm⟩ := Finset.mem_product.mp hPP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hJ p hp n hn,hr⟩, by
          change p+n-p ∈ P ∧ p+n-(p+(n-m)) ∈ P
          simpa only [show p+n-p=n by omega, show p+n-(p+(n-m))=m by omega] using And.intro hn hm⟩
      · rintro ⟨N,r⟩ _
        simp [show p+(N-p)=N by omega]
      · rintro ⟨n,m⟩ _
        simp [show p+n-p=n by omega, show p+n-(p+(n-m))=m by omega]
      · rintro ⟨N,r⟩ _
        simp [inner]
    _ = _ := Finset.sum_filter ..

/-- Exact second-moment reindexing. N is sampled over any finite window containing P+P. -/
theorem diagonal_energy_identity
    (P J : Finset ℤ) (χ : ℤ → ℤ → ℂ)
    (hJ : ∀ p ∈ P, ∀ n ∈ P, p+n ∈ J) :
    (∑ N ∈ J, diagonal P χ N * conj (diagonal P χ N))
       = ∑ a ∈ P ×ˢ P, gram P χ (a.1-a.2) a.1 := by
  calc
    _ = ∑ N ∈ J, ∑ p ∈ P, ∑ r ∈ P,
        weightedRow P χ N p * conj (weightedRow P χ N r) := by
      apply Finset.sum_congr rfl
      intro N _
      simp only [diagonal, map_sum]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ p ∈ P, ∑ N ∈ J, ∑ r ∈ P,
        weightedRow P χ N p * conj (weightedRow P χ N r) := Finset.sum_comm
    _ = ∑ p ∈ P, ∑ a ∈ P ×ˢ P,
        if p+(a.1-a.2) ∈ P then inner χ (a.1-a.2) a.1 p else 0 :=
      Finset.sum_congr rfl (fun p hp => fixed_first_reindex P J χ hJ p hp)
    _ = _ := by
      rw [Finset.sum_comm]
      simp [gram, conductors, Finset.sum_filter]

private theorem norm_ofReal_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ‖∑ i ∈ s, (f i : ℂ)‖ = ∑ i ∈ s, f i := by
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg hf)]

/-- Cauchy in the partner variables pays exactly #P², not the number of moduli. -/
theorem diagonal_fourth_le_gram (X : ℤ) (P J : Finset ℤ) (χ : ℤ → ℤ → ℂ)
    (hp : P ⊆ dyadic X) (hJ : ∀ p ∈ P, ∀ n ∈ P, p+n ∈ J) :
    (∑ N ∈ J, ‖diagonal P χ N‖^2)^2 ≤
       (P.card : ℝ)^2 * ∑ h ∈ shifts X, ∑ n ∈ partnerWindow X h, ‖gram P χ h n‖^2 := by
  let f (a : ℤ × ℤ) := gram P χ (a.1-a.2) a.1
  have hE : (∑ N ∈ J, ‖diagonal P χ N‖^2) = ‖∑ a ∈ P ×ˢ P, f a‖ := by
    rw [← diagonal_energy_identity P J χ hJ]
    simp_rw [Complex.mul_conj, Complex.sq_norm]
    exact (norm_ofReal_sum_eq J (fun N => Complex.normSq (diagonal P χ N))
      (fun _ _ => Complex.normSq_nonneg _)).symm
  rw [hE]
  have ht := norm_sum_le (P ×ˢ P) f
  have hn := sq_nonneg ‖∑ a ∈ P ×ˢ P, f a‖
  calc
    _ ≤ (∑ a ∈ P ×ˢ P, ‖f a‖)^2 := by gcongr
    _ ≤ ((P ×ˢ P).card : ℝ) * ∑ a ∈ P ×ˢ P, ‖f a‖^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [Finset.card_product, Nat.cast_mul, ← sq,
        ← partner_reindex X (fun h n => ‖gram P χ h n‖^2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hp hp)
        (fun a _ _ => sq_nonneg _)

def correlation (X : ℤ) (χ : ℤ → ℤ → ℂ) (h p r : ℤ) : ℂ :=
  ∑ n ∈ partnerWindow X h, inner χ h n p * conj (inner χ h n r)

/-- Expansion groups the two conductors with the unshifted argument and the two
with the shifted argument. All four factors and both conjugations are explicit. -/
theorem correlation_explicit (X : ℤ) (χ : ℤ → ℤ → ℂ) (h p r : ℤ) :
    correlation X χ h p r = ∑ n ∈ partnerWindow X h,
      (χ p n * conj (χ r n)) * (conj (χ (p+h) (n-h)) * χ (r+h) (n-h)) := by
  apply Finset.sum_congr rfl
  intro n _
  simp only [inner, map_mul, starRingEnd_apply, star_star]
  ring

theorem gram_to_correlation (X : ℤ) (P : Finset ℤ) (χ : ℤ → ℤ → ℂ) (h : ℤ) :
    (∑ n ∈ partnerWindow X h, ‖gram P χ h n‖^2) ≤
      ∑ p ∈ conductors P h, ∑ r ∈ conductors P h, ‖correlation X χ h p r‖ := by
  have he : (∑ n ∈ partnerWindow X h, ((‖gram P χ h n‖^2 : ℝ) : ℂ)) =
      ∑ p ∈ conductors P h, ∑ r ∈ conductors P h, correlation X χ h p r := by
    simp_rw [Complex.sq_norm, ← Complex.mul_conj, gram,
      map_sum, Finset.sum_mul, Finset.mul_sum, correlation]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  calc
    _ = ‖∑ n ∈ partnerWindow X h, ((‖gram P χ h n‖^2 : ℝ) : ℂ)‖ :=
      (norm_ofReal_sum_eq _ _ (fun _ _ => sq_nonneg _)).symm
    _ ≤ _ := by
      rw [he]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

/-- Reusable finite inequality underlying the frozen cubic-diagonal problem.
No analytic bound for the four-conductor correlations is assumed or proved. -/
theorem real_diagonal_fourth_le_correlations
    (X : ℤ) (P J : Finset ℤ) (χ : ℤ → ℤ → ℂ)
    (hp : P ⊆ dyadic X) (hJ : ∀ p ∈ P, ∀ n ∈ P, p+n ∈ J) :
    (∑ N ∈ J, (2 * (diagonal P χ N).re)^2)^2 ≤
       16 * (P.card : ℝ)^2 *
         ∑ h ∈ shifts X, ∑ p ∈ conductors P h, ∑ r ∈ conductors P h, ‖correlation X χ h p r‖ := by
  have hD (N : ℤ) : (2 * (diagonal P χ N).re)^2 ≤ 4 * ‖diagonal P χ N‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (diagonal P χ N).im]
  have h1 := Finset.sum_le_sum (s := J) fun N _ => hD N
  have h2 := diagonal_fourth_le_gram X P J χ hp hJ
  have h3 := Finset.sum_le_sum (s := shifts X) fun h _ => gram_to_correlation X P χ h
  rw [← Finset.mul_sum] at h1
  calc
    _ ≤ (4 * ∑ N ∈ J, ‖diagonal P χ N‖^2)^2 := by gcongr
    _ = 16 * (∑ N ∈ J, ‖diagonal P χ N‖^2)^2 := by ring
    _ ≤ _ := by
      calc
        _ ≤ 16 * ((P.card : ℝ)^2 * ∑ h ∈ shifts X, ∑ n ∈ partnerWindow X h, ‖gram P χ h n‖^2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (by norm_num)

end
end CubicDiagonalReduction


namespace CubicDiagonalReduction

noncomputable section

lemma shifted_partner_iff (X h n : ℤ) :
    n ∈ partnerWindow X h ↔ n-h ∈ partnerWindow X (-h) := by
  rw [mem_partnerWindow, mem_partnerWindow]
  rw [show n-h-(-h)=n by omega]
  exact and_comm

lemma shifted_conductors_iff (P : Finset ℤ) (h p : ℤ) :
    p ∈ conductors P h ↔ p+h ∈ conductors P (-h) := by
  simp only [conductors, Finset.mem_filter]
  rw [show p+h+(-h)=p by omega]
  exact and_comm

/-- It is legitimate to run the analytic estimate for h>0 and reflect the sum;
precisely, the pointwise correlation is conjugated and the endpoints translate. -/
theorem correlation_reflection (X : ℤ) (χ : ℤ → ℤ → ℂ) (h p r : ℤ) :
    correlation X χ (-h) (p+h) (r+h) = conj (correlation X χ h p r) := by
  rw [correlation, correlation, map_sum]
  symm
  refine Finset.sum_nbij' (fun n => n-h) (fun v => v+h) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact (shifted_partner_iff X h n).mp hn
  · intro v hv
    apply (shifted_partner_iff X h (v+h)).mpr
    simpa only [add_sub_cancel_right] using hv
  · intro n _
    omega
  · intro v _
    omega
  · intro n _
    simp only [map_mul, inner, starRingEnd_apply, star_star]
    rw [show p+h+ -h=p by omega, show r+h+ -h=r by omega, show n-h-(-h)=n by omega]
    ring

end
end CubicDiagonalReduction


end BundleSourceCoreReduction

section BundleSourceFrozenTransfer
open scoped BigOperators ComplexConjugate

namespace CubicDiagonalReduction

noncomputable section

/-- The conductor window as natural numbers from the frozen registry. -/
def primeWindow (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter fun p => p.Prime ∧ p % 3=1

def intEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩

def primeWindowZ (X : ℕ) : Finset ℤ := (primeWindow X).map intEmbedding

lemma cast_mem_primeWindowZ (X n : ℕ) :
    (n : ℤ) ∈ primeWindowZ X ↔ n ∈ primeWindow X := by
  simp [primeWindowZ, intEmbedding]

lemma primeWindowZ_subset (X : ℕ) : primeWindowZ X ⊆ dyadic X := by
  intro z hz
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hz
  change (n : ℤ) ∈ _
  obtain ⟨hn,_⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn1,hn2⟩ := Finset.mem_Ioc.mp hn
  rw [dyadic, Finset.mem_Icc]
  omega

lemma primeWindowZ_add (X : ℕ) :
    ∀ p ∈ primeWindowZ X, ∀ n ∈ primeWindowZ X, p+n ∈ Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)) := by
  intro p hp n hn
  have hp' := Finset.mem_Icc.mp (primeWindowZ_subset X hp)
  have hn' := Finset.mem_Icc.mp (primeWindowZ_subset X hn)
  exact Finset.mem_Icc.mpr (by omega)

def frozenPairs (X N : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter (fun p =>
    let q := N-p
    p.Prime ∧ p % 3=1 ∧ X<q ∧ q≤2*X ∧ q.Prime ∧ q % 3=1 ∧ q≠p)

def cubicResidue (N p : ℕ) : Prop := (N-p)^((p-1)/3) % p=1

instance (N p : ℕ) : Decidable (cubicResidue N p) := inferInstanceAs (Decidable (_ = _))

def frozenDelta (X N : ℕ) : ℤ :=
  3 * (((frozenPairs X N).filter (cubicResidue N)).card : ℤ) -
      ((frozenPairs X N).card : ℤ)

def cubicWeight (N p : ℕ) : ℤ := if cubicResidue N p then 2 else -1

lemma frozenDelta_sum (X N : ℕ) :
    frozenDelta X N = ∑ p ∈ frozenPairs X N, cubicWeight N p := by
  simp only [frozenDelta]
  have h (p : ℕ) : cubicWeight N p = 3 * (if cubicResidue N p then (1:ℤ) else 0) - 1 := by
    by_cases hp : cubicResidue N p <;> simp [cubicWeight, hp]
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp

lemma frozenPairs_filter (X N : ℕ) :
    frozenPairs X N = (primeWindow X).filter (fun p => N-p ∈ primeWindow X ∧ N-p≠p) := by
  ext p
  simp only [frozenPairs, primeWindow, Finset.mem_filter, Finset.mem_Ioc]
  tauto

/-- Exact frozen statistic as twice the real part. The supplied family need
only have the actual trace law on distinct conductor/partner primes; its
values on the diagonal are zero. This theorem does not construct that family. -/
theorem frozenDelta_eq_trace (X N : ℕ) (χ : ℤ → ℤ → ℂ) (hN : 2*X ≤ N)
    (hzero : ∀ p ∈ primeWindow X, χ p p = 0)
    (htrace : ∀ p ∈ primeWindow X, ∀ q ∈ primeWindow X, q≠p →
      2*(χ p q).re = if q^((p-1)/3) % p=1 then (2:ℝ) else -1) :
    (frozenDelta X N : ℝ) = 2 * (diagonal (primeWindowZ X) χ N).re := by
  rw [frozenDelta_sum, frozenPairs_filter]
  simp only [Int.cast_sum, Finset.sum_filter, diagonal, primeWindowZ, Finset.sum_map,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hpN : p ≤ N :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hN
  change ((if N-p ∈ primeWindow X ∧ N-p≠p then cubicWeight N p else 0 : ℤ) : ℝ) =
    2 * (weightedRow (primeWindowZ X) χ N p).re
  simp only [Int.cast_ite, Int.cast_zero, weightedRow, ← Int.ofNat_sub hpN, cast_mem_primeWindowZ]
  by_cases hq : N-p ∈ primeWindow X
  · by_cases hneq : N-p = p
    · simp [hneq, hzero p hp]
    · rw [ite_eq_left ⟨hq,hneq⟩, ite_eq_left hq, htrace p hp (N-p) hq hneq]
      by_cases ht : (N-p)^((p-1)/3) % p=1 <;> simp [cubicWeight, cubicResidue, ht]
  · simp [hq]

/-- Since (natAbs z)² = z², there is no discrepancy caused by the
integer absolute value in the frozen statement. -/
private lemma natAbs_sq_cast (z : ℤ) : ((z.natAbs^2 : ℕ) : ℝ) = (z : ℝ)^2 := by
  rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

theorem frozen_energy_fourth (X : ℕ) (χ : ℤ → ℤ → ℂ)
    (hzero : ∀ p ∈ primeWindow X, χ p p = 0)
    (htrace : ∀ p ∈ primeWindow X, ∀ q ∈ primeWindow X, q≠p →
      2*(χ p q).re = if q^((p-1)/3) % p=1 then (2:ℝ) else -1) :
    ((∑ N ∈ Finset.Icc (2*X) (4*X), (frozenDelta X N).natAbs^2 : ℕ) : ℝ)^2 ≤
      16 * (X : ℝ)^2 *
      ∑ h ∈ shifts X, ∑ p ∈ conductors (primeWindowZ X) h,
        ∑ r ∈ conductors (primeWindowZ X) h, ‖correlation X χ h p r‖ := by
  have hmap : (Finset.Icc (2*X) (4*X)).map intEmbedding =
      Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)) := by
    ext n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp h
      change (m : ℤ) ∈ _
      have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr (by omega)
    · intro hn
      have hn' := Finset.mem_Icc.mp hn
      refine Finset.mem_map.mpr ⟨n.toNat,Finset.mem_Icc.mpr (by omega),?_⟩
      change (n.toNat : ℤ) = n
      omega
  have he : ((∑ N ∈ Finset.Icc (2*X) (4*X), (frozenDelta X N).natAbs^2 : ℕ) : ℝ)
       = ∑ N ∈ Finset.Icc (2*(X:ℤ)) (4*(X:ℤ)), (2 * (diagonal (primeWindowZ X) χ N).re)^2 := by
    rw [← hmap, Finset.sum_map, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro N hN
    change (((frozenDelta X N).natAbs^2 : ℕ) : ℝ) =
      (2 * (diagonal (primeWindowZ X) χ (N:ℤ)).re)^2
    rw [natAbs_sq_cast, frozenDelta_eq_trace X N χ (Finset.mem_Icc.mp hN).1 hzero htrace]
  rw [he]
  refine (real_diagonal_fourth_le_correlations X (primeWindowZ X)
    (Finset.Icc (2*(X:ℤ)) (4*(X:ℤ))) χ (primeWindowZ_subset X) (primeWindowZ_add X)).trans ?_
  have hcard : (primeWindowZ X).card ≤ X := by
    have hs := Finset.card_le_card (primeWindowZ_subset X)
    have hi := card_dyadic (X := (X : ℤ)) (by omega)
    omega
  gcongr

/-- Convert a power saving on the correlation count, already written with integer
exponents by raising to m, into the exact 3*k−1 frozen exponent with k=2*m. -/
theorem lift_correlation_power (m X E C : ℕ) (hm : 1 ≤ m) (hX : 1 ≤ X) (S : ℝ)
    (hE : (E : ℝ)^2 ≤ 16 * (X : ℝ)^2 * S)
    (hS : S^m ≤ (C : ℝ) * (X : ℝ)^(4*m-1)) :
    E^(2*m) ≤ (16^m*C)*X^(3*(2*m)-1) := by
  have hpos : 0 ≤ (E : ℝ)^2 := sq_nonneg _
  have hpow : ((E : ℝ)^2)^m ≤ (16 * (X : ℝ)^2 * S)^m :=
    pow_le_pow_left₀ hpos hE m
  have hr : (E : ℝ)^(2*m) ≤ ((16^m*C : ℕ) : ℝ) * (X : ℝ)^(3*(2*m)-1) := by
    rw [← pow_mul] at hpow
    simp only [mul_pow, ← pow_mul] at hpow
    refine hpow.trans ?_
    calc
      _ ≤ (16:ℝ)^m * (X : ℝ)^(2*m) * ((C:ℝ) * (X : ℝ)^(4*m-1)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by
        have hexp : 2*m+(4*m-1)=3*(2*m)-1 := by omega
        push_cast
        rw [← hexp, pow_add]
        ring
  exact_mod_cast hr

end
end CubicDiagonalReduction


namespace CubicDiagonalReduction

noncomputable section

/-- A single conditional entry point matching the frozen conclusion. An actual
solution still has to supply the character family with the stated analytic
average; none is baked in as an assumption. -/
theorem frozen_of_correlation_power
    {m C X₀ : ℕ} (hm : 1 ≤ m) (hC : 0 < C) (hX₀ : 4 ≤ X₀)
    (hInputs : ∀ X : ℕ, X₀ ≤ X →
      ∃ χ : ℤ → ℤ → ℂ,
        (∀ p ∈ primeWindow X, χ p p = 0) ∧
        (∀ p ∈ primeWindow X, ∀ q ∈ primeWindow X, q≠p →
          2*(χ p q).re = if q^((p-1)/3) % p=1 then (2:ℝ) else -1) ∧
        (∑ h ∈ shifts X, ∑ p ∈ conductors (primeWindowZ X) h,
          ∑ r ∈ conductors (primeWindowZ X) h, ‖correlation X χ h p r‖)^m ≤
          (C : ℝ) * (X : ℝ)^(4*m-1)) :
    ∃ k C X₀ : ℕ, 2 ≤ k ∧ 0 < C ∧ 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (∑ N ∈ Finset.Icc (2*X) (4*X), (frozenDelta X N).natAbs^2)^k ≤ C*X^(3*k-1) := by
  refine ⟨2*m,16^m*C,X₀,by omega,by positivity,hX₀,?_⟩
  intro X hX
  obtain ⟨χ,hzero,htrace,hcorr⟩ := hInputs X hX
  exact lift_correlation_power m X _ C hm (by omega) _
    (frozen_energy_fourth X χ hzero htrace) hcorr

end
end CubicDiagonalReduction


end BundleSourceFrozenTransfer

section BundleSourceCubicFrozenWeights
namespace CubicDiagonal
open CubicDiagonalReduction
open Finset
noncomputable section

def chosenCubic (p : ℕ) : DirichletCharacter ℂ p :=
  if h : p.Prime ∧ p % 3 = 1 then
    letI : Fact p.Prime := ⟨h.1⟩
    Classical.choose (exists_zmod_cubic_trace p h.2)
  else 1

theorem chosenCubic_spec {p : ℕ} (h : p.Prime ∧ p % 3 = 1) :
    chosenCubic p ≠ 1 ∧ (∀ x, ‖chosenCubic p x‖ ≤ 1) ∧
      ∀ x : ℕ, ¬p ∣ x → chosenCubic p (x : ZMod p) +
        star (chosenCubic p (x : ZMod p)) =
          if x ^ ((p-1)/3) % p = 1 then 2 else -1 := by
  letI : Fact p.Prime := ⟨h.1⟩
  simp only [chosenCubic, dif_pos h]
  exact Classical.choose_spec (exists_zmod_cubic_trace p h.2)

def chosenZ (p q : ℤ) : ℂ := chosenCubic p.toNat (q : ZMod p.toNat)
def chosenN (p q : ℕ) : ℂ := chosenCubic p (q : ZMod p)

theorem chosenZ_eq (p q : ℕ) : chosenZ p q = chosenN p q := by
  simp [chosenZ, chosenN]

private theorem qualifies {X p : ℕ} (hp : p ∈ primeWindow X) :
    p.Prime ∧ p % 3 = 1 := (mem_filter.mp hp).2

theorem chosenZ_zero (X : ℕ) : ∀ p ∈ primeWindow X, chosenZ p p = 0 := by
  intro p hp
  rw [chosenZ_eq]
  letI : Fact p.Prime := ⟨(qualifies hp).1⟩
  simp [chosenN, ZMod.natCast_self, MulChar.map_zero]

theorem chosenZ_trace (X : ℕ) :
    ∀ p ∈ primeWindow X, ∀ q ∈ primeWindow X, q ≠ p →
       2 * (chosenZ p q).re = if q ^ ((p-1)/3) % p = 1 then (2 : ℝ) else -1 := by
  intro p hp q hq hne
  have hd : ¬ p ∣ q := fun h => hne (((Nat.dvd_prime (qualifies hq).1).mp h).resolve_left
    (qualifies hp).1.ne_one).symm
  have ht := (chosenCubic_spec (qualifies hp)).2.2 q hd
  rw [chosenZ_eq]
  have hleft : (chosenCubic p (q : ZMod p) + star (chosenCubic p (q : ZMod p))).re =
      2 * (chosenN p q).re := by
    simp [chosenN, Complex.star_def]
    ring
  rw [← hleft, ht]
  split_ifs <;> norm_num

theorem frozenDelta_zero_of_residue (X N : ℕ) (hN : 2 * X ≤ N) (hbad : N % 3 ≠ 2) :
    frozenDelta X N = 0 := by
  have h : frozenPairs X N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpp, hqq, _⟩ := mem_filter.mp ((frozenPairs_filter X N) ▸ hp)
    have hpN : p ≤ N := (mem_Ioc.mp (mem_filter.mp hpp).1).2.trans hN
    have hp3 := (qualifies hpp).2
    have hq3 := (qualifies hqq).2
    omega
  simp [frozenDelta, h]

/-- For the contributing residue class the q≡1 condition is automatic;
the dropped q=p term is zero for the selected cubic character. -/
theorem frozenDelta_chosen_row (X N : ℕ) (hN : 2 * X ≤ N) (h3 : N % 3 = 2) :
    (frozenDelta X N : ℝ) = 2 * (primeRow (primeWindow X) X N chosenN).re := by
  rw [frozenDelta_eq_trace X N chosenZ hN (chosenZ_zero X) (chosenZ_trace X)]
  congr 1
  congr 1
  unfold diagonal primeRow partnerRows
  rw [show primeWindowZ X = (primeWindow X).map intEmbedding from rfl, sum_map, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hpN : p ≤ N := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans hN
  have hp3 := (qualifies hp).2
  have hq3 : (N-p) % 3 = 1 := by omega
  change (weightedRow (primeWindowZ X) chosenZ (N : ℤ) (p : ℤ)) = _
  simp only [weightedRow, ← Int.ofNat_sub hpN, cast_mem_primeWindowZ, chosenZ_eq, primeWindow,
    mem_filter, mem_Ioc, hq3, and_true]
  by_cases hlow : X < N-p <;> by_cases hhigh : N-p ≤ 2*X <;>
    by_cases hpq : (N-p).Prime <;> simp [hlow, hhigh, hpq]

end
end CubicDiagonal

end BundleSourceCubicFrozenWeights

section BundleSourceCubicEnergy
namespace CubicDiagonal
open CubicDiagonalReduction
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def cubicEnergy (X : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ N ∈ Icc (2*X) (4*X), ‖f N‖ ^ 2

private theorem absNat_sq_cast (D : ℤ) : ((D.natAbs^2 : ℕ) : ℝ) = (D : ℝ)^2 := by
  rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

private theorem prime_cubic_norm (X p q : ℕ) (hp : p ∈ primeWindow X) :
    ‖chosenN p q‖ ≤ 1 := (chosenCubic_spec (mem_filter.mp hp).2).2.1 _

theorem frozen_energy_from_vonMangoldt (X : ℕ) (hX : 1 ≤ X) :
    ((∑ N ∈ Icc (2*X) (4*X), (frozenDelta X N).natAbs^2 : ℕ) : ℝ) ≤
      8 * (cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN vonMangoldt) +
        (↑((Icc (2*X) (4*X)).card) : ℝ) * ((higherPrimePowers (2*X)).card : ℝ)^2) := by
  let P := primeWindow X
  let c : ℝ := (higherPrimePowers (2*X)).card
  let F := fun N : ℕ => afRow P X N chosenN vonMangoldt
  let G := fun N : ℕ => primeRow P X N chosenN
  have hc : 0 ≤ c := by positivity
  rw [Nat.cast_sum]
  change (∑ N ∈ Icc (2*X) (4*X), (((frozenDelta X N).natAbs^2 : ℕ) : ℝ)) ≤
       8 * ((∑ N ∈ Icc (2*X) (4*X), ‖F N‖^2) + ((Icc (2*X) (4*X)).card : ℝ) * c^2)
  calc
    _ ≤ ∑ N ∈ Icc (2*X) (4*X), 8 * (‖F N‖^2 + c^2) := by
      apply sum_le_sum
      intro N hN
      rw [absNat_sq_cast]
      by_cases h3 : N % 3 = 2
      · rw [frozenDelta_chosen_row X N (mem_Icc.mp hN).1 h3]
        change (2 * (G N).re)^2 ≤ _
        have hr : |(G N).re| ≤ ‖G N‖ := Complex.abs_re_le_norm _
        have herr : ‖F N - G N‖ ≤ c := weighted_prime_diff_norm P X N hX chosenN
          (fun p hp => prime_cubic_norm X p (N-p) hp)
        have hG : ‖G N‖ ≤ ‖F N‖ + c := by
          calc
            _ = ‖F N + (-(F N-G N))‖ := by congr 1 <;> abel
            _ ≤ ‖F N‖ + ‖-(F N - G N)‖ := norm_add_le _ _
            _ ≤ _ := by rw [norm_neg]; exact add_le_add_right herr _
        have hstep : |(G N).re| ^ 2 ≤ (‖F N‖ + c)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hr.trans hG) _
        rw [sq_abs] at hstep
        nlinarith only [hstep, sq_nonneg (‖F N‖ - c)]
      · rw [frozenDelta_zero_of_residue X N (mem_Icc.mp hN).1 h3]
        simp
        positivity
    _ = _ := by rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]

theorem vonMangoldt_energy_from_parts (X U V : ℕ) (hV : V ≤ X) :
    let M := (μ : ArithmeticFunction ℝ)
    let Z := (ζ : ArithmeticFunction ℝ)
    let u := afCut U M
    let v := afCut V vonMangoldt
    let W := fun f => cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN f)
    W vonMangoldt ≤ 3 * (W (u * ArithmeticFunction.log) +
      W ((u * v) * Z) + W (((M - u) * Z) * (vonMangoldt - v))) := by
  dsimp only
  unfold cubicEnergy
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro N _
  rw [vaughan_row (primeWindow X) X N U V hV chosenN]
  let a := afRow (primeWindow X) X N chosenN (afCut U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)
  let b := afRow (primeWindow X) X N chosenN ((afCut U (μ : ArithmeticFunction ℝ) * afCut V vonMangoldt) * (ζ : ArithmeticFunction ℝ))
  let d := afRow (primeWindow X) X N chosenN ((((μ : ArithmeticFunction ℝ) - afCut U μ) * (ζ : ArithmeticFunction ℝ)) * (vonMangoldt - afCut V vonMangoldt))
  change ‖a - b + d‖ ^ 2 ≤ 3*‖a‖^2 + 3*‖b‖^2 + 3*‖d‖^2
  have h : ‖a-b+d‖ ≤ ‖a‖+‖b‖+‖d‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have h2 := pow_le_pow_left₀ (norm_nonneg (a-b+d)) h 2
  nlinarith only [h2, sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖b‖-‖d‖), sq_nonneg (‖a‖-‖d‖)]

end
end CubicDiagonal

end BundleSourceCubicEnergy

section BundleSourceCubicFinish
namespace CubicDiagonal
open CubicDiagonalReduction Finset
open ArithmeticFunction
noncomputable section

/-- The prime-power replacement error already has a substantial power saving. -/
theorem power_error_budget (X : ℕ) (hX : 1 ≤ X) (η : ℝ) (hη : η ≤ 9/20) :
    ((Icc (2*X) (4*X)).card : ℝ) * ((higherPrimePowers (2*X)).card : ℝ)^2 ≤
       3 * (2 * ((40:ℝ)/(11*Real.log 2)))^2 * (X : ℝ)^(3-η) := by
  let K := (40:ℝ)/(11*Real.log 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx₀ : (0 : ℝ) ≤ X := by positivity
  have hN : ((Icc (2*X) (4*X)).card : ℝ) ≤ 3*(X : ℝ) := by
    exact_mod_cast (show (Icc (2*X) (4*X)).card ≤ 3*X by rw [Nat.card_Icc]; omega)
  have h2 : (2 : ℝ) ^ (31/40:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (31/40:ℝ) ≤ 1)
  have hpp : ((higherPrimePowers (2*X)).card : ℝ) ≤ (2*K)*(X : ℝ)^(31/40:ℝ) := by
    calc
      _ ≤ K*((2*X : ℕ):ℝ)^(31/40:ℝ) := higherPrimePowers_card_rpow _
      _ = (K*(2:ℝ)^(31/40:ℝ))*(X : ℝ)^(31/40:ℝ) := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx₀]
        ring
      _ ≤ _ := by
        rw [mul_comm 2 K]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK) (by positivity)
  have hpow : (X : ℝ) * ((X : ℝ) ^ (31/40:ℝ))^2 = (X : ℝ)^(51/20:ℝ) := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (31/40:ℝ)), ← Real.rpow_mul hx₀]
    nth_rewrite 1 [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
    norm_num
  calc
    _ ≤ (3*(X : ℝ))*(((2*K)*(X : ℝ)^(31/40:ℝ))^2) :=
      mul_le_mul hN (pow_le_pow_left₀ (by positivity) hpp _) (by positivity) (by positivity)
    _ = 3*(2*K)^2 * (X : ℝ)^(51/20:ℝ) := by
      rw [mul_pow, ← hpow]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hη]))
        (by positivity)

theorem frozen_exact_from_vonMangoldt (η : ℝ) (hη : 0 < η) (hη' : η ≤ 9/20)
    (bound : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN vonMangoldt) ≤
        C * (X : ℝ)^(3-η)) :
    ∃ k C X₀ : ℕ, 2 ≤ k ∧ 0<C ∧ 4≤X₀ ∧ ∀ X : ℕ, X₀≤X →
      (∑ N ∈ Finset.Icc (2*X) (4*X), (frozenDelta X N).natAbs^2)^k ≤
        C*X^(3*k-1) := by
  obtain ⟨C, hC, X₀, hX₀, hbound⟩ := bound
  let k := 2 + ⌈η⁻¹⌉₊
  let K := 8*(C + 3*(2*((40:ℝ)/(11*Real.log 2)))^2)
  have hK : 0 < K := by
    change 0 < 8*(C + _)
    positivity
  have hk : 2 ≤ k := by unfold k; omega
  have hceil : η⁻¹ ≤ (k : ℝ) := by
    unfold k
    push_cast
    linarith only [Nat.le_ceil η⁻¹]
  have hprod : 1 ≤ η * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hceil hη.le
    rwa [mul_inv_cancel₀ hη.ne'] at this
  refine ⟨k, ⌈K^k⌉₊, X₀, hk, Nat.ceil_pos.mpr (pow_pos hK k), hX₀, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := by omega
  apply integer_power_finish K hK η k X _ (by omega) hX1 hprod
  calc
    _ ≤ _ := frozen_energy_from_vonMangoldt X hX1
    _ ≤ 8 * (C*(X : ℝ)^(3-η) + 3*(2*((40:ℝ)/(11*Real.log 2)))^2 * (X : ℝ)^(3-η)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hbound X hX) (power_error_budget X hX1 η hη'))
        (by norm_num)
    _ = _ := by unfold K; ring

end
end CubicDiagonal

end BundleSourceCubicFinish

section BundleSourceCubicRegistry
/-! The exact, unmodified registry statement. The theorem below is conditional
on the actual dyadic energy estimate, not a contest submission. -/
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction
noncomputable section
def RegistryStatement : Prop := by
  classical
  exact
    let pairs : ℕ → ℕ → Finset ℕ := fun X N =>
      (Finset.Ioc X (2*X)).filter (fun p =>
        let q := N-p
        p.Prime ∧ Nat.mod p 3=1 ∧ X<q ∧ q≤2*X ∧ q.Prime ∧ Nat.mod q 3=1 ∧ q≠p)
    let D : ℕ → ℕ → ℤ := fun X N =>
      let P := pairs X N
      let c := (P.filter (fun p => Nat.mod ((N-p)^((p-1)/3)) p=1)).card
      3*(c : ℤ) - (P.card : ℤ)
    ∃ k C X₀ : ℕ, 2 ≤ k ∧ 0<C ∧ 4≤X₀ ∧
      ∀ X : ℕ, X₀≤X →
        (∑ N ∈ Finset.Icc (2*X) (4*X), (D X N).natAbs^2)^k ≤ C*X^(3*k-1)

theorem registry_of_weighted_energy (η : ℝ) (hη : 0 < η) (hη' : η ≤ 9/20)
    (bound : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN vonMangoldt) ≤
        C * (X : ℝ)^(3-η)) :
    RegistryStatement :=
  frozen_exact_from_vonMangoldt η hη hη' bound

end
end CubicDiagonal

end BundleSourceCubicRegistry

section BundleSourceCubicAssembly
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def typeOneLogEnergy (cut : ℕ → ℕ) (X : ℕ) : ℝ :=
  cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN
    (afCut (cut X) (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log))

def typeOneZetaEnergy (cut : ℕ → ℕ) (X : ℕ) : ℝ :=
  cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN
    ((afCut (cut X) (μ : ArithmeticFunction ℝ) * afCut (cut X) vonMangoldt) *
      (ζ : ArithmeticFunction ℝ)))

def typeTwoEnergy (cut : ℕ → ℕ) (X : ℕ) : ℝ :=
  cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN
    ((((μ : ArithmeticFunction ℝ)-afCut (cut X) μ)*(ζ : ArithmeticFunction ℝ)) *
        (vonMangoldt-afCut (cut X) vonMangoldt)))

/-- Glue the three genuine Vaughan estimates to the verbatim registry goal.
The prime window, Fourier weights and fixed statistic are unchanged. -/
theorem registry_of_three_energies (cut : ℕ → ℕ) (η : ℝ) (hη : 0<η) (hη' : η≤9/20)
    (hcut : ∀ X≥4, cut X≤X)
    (hOne : ∃ C : ℝ, 0<C ∧ ∃ Y : ℕ, ∀ X≥Y, typeOneLogEnergy cut X≤C*(X:ℝ)^(3-η))
    (hTwo : ∃ C : ℝ, 0<C ∧ ∃ Y : ℕ, ∀ X≥Y, typeOneZetaEnergy cut X≤C*(X:ℝ)^(3-η))
    (hThree : ∃ C : ℝ, 0<C ∧ ∃ Y : ℕ, ∀ X≥Y, typeTwoEnergy cut X≤C*(X:ℝ)^(3-η)) :
    RegistryStatement := by
  apply registry_of_weighted_energy η hη hη'
  obtain ⟨A,hA,Y,hY⟩ := hOne
  obtain ⟨B,hB,Z,hZ⟩ := hTwo
  obtain ⟨D,hD,T,hT⟩ := hThree
  let V := max 4 (max Y (max Z T))
  refine ⟨3*(A+B+D),by positivity,V,le_max_left _ _,?_⟩
  intro X hX
  have hX4 := (le_max_left 4 _).trans hX
  have hy : Y≤X := (le_max_left Y _).trans ((le_max_right 4 _).trans hX)
  have hz : Z≤X := (le_max_left Z _).trans ((le_max_right Y _).trans ((le_max_right 4 _).trans hX))
  have ht : T≤X := (le_max_right Z T).trans ((le_max_right Y _).trans ((le_max_right 4 _).trans hX))
  calc
    _ ≤ 3*(typeOneLogEnergy cut X + typeOneZetaEnergy cut X + typeTwoEnergy cut X) :=
      vonMangoldt_energy_from_parts X (cut X) (cut X) (hcut X hX4)
    _ ≤ 3*(A*(X:ℝ)^(3-η) + B*(X:ℝ)^(3-η) + D*(X:ℝ)^(3-η)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hY X hy) (hZ X hz)) (hT X ht))
        (by norm_num)
    _ = _ := by ring

end
end CubicDiagonal

end BundleSourceCubicAssembly

section BundleSourceCubicTypeIRow
namespace CubicDiagonal
open CubicDiagonalReduction
open ArithmeticFunction Finset
noncomputable section

/-- Expand a Dirichlet convolution using a bounded first factor, with the
complementary divisor q/a determined and no multiplicity. -/
theorem bounded_convolution (f g : ArithmeticFunction ℝ) (W q : ℕ) (hq : q ≠ 0)
    (hf : ∀ a > W, f a = 0) :
    (f * g) q = ∑ a ∈ Icc 1 W, if a ∣ q then f a * g (q/a) else 0 := by
  classical
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, sum_map, ← sum_filter]
  change (∑ a ∈ q.divisors, f a * g (q/a)) =
    ∑ a ∈ (Icc 1 W).filter (fun a => a ∣ q), f a * g (q/a)
  symm
  apply sum_subset
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hq⟩
  · intro a ha hnot
    obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp ha
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hq)
    have hw : W < a := by
      by_contra! hw
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1,hw⟩,hdiv⟩)
    rw [hf a hw, zero_mul]

/-- Moving the character from q=N−p to N is exact. -/
theorem chosenN_partner (p N : ℕ) (hpN : p ≤ N) :
    chosenN p (N-p) = chosenN p N := by
  unfold chosenN
  congr 1
  rw [Nat.cast_sub hpN, ZMod.natCast_self, sub_zero]

def typeIAtom (X : ℕ) (f g : ArithmeticFunction ℝ) (N p a : ℕ) : ℂ :=
  if X < N-p ∧ N-p ≤ 2*X ∧ a ∣ (N-p) then
    ((f a * g ((N-p)/a)) / Real.log (N-p : ℕ) : ℝ) * chosenN p N
  else 0

theorem afRow_eq_typeI (X N W : ℕ) (hN : 2*X ≤ N) (f g : ArithmeticFunction ℝ)
    (hf : ∀ a > W, f a = 0) :
    afRow (primeWindow X) X N chosenN (f * g) =
      ∑ p ∈ primeWindow X, ∑ a ∈ Icc 1 W, typeIAtom X f g N p a := by
  classical
  unfold afRow partnerRows
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have hpN := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans hN
  by_cases hx : X < N-p ∧ N-p ≤ 2*X
  · have hq : N-p ≠ 0 := by omega
    rw [if_pos hx, bounded_convolution f g W _ hq hf, chosenN_partner p N hpN, sum_div,
      Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases hd : a ∣ (N-p) <;> simp [typeIAtom, hx, hd]
  · have he : ∀ a : ℕ, typeIAtom X f g N p a = 0 := by
      intro a
      unfold typeIAtom
      split_ifs with hh
      · exact (hx ⟨hh.1,hh.2.1⟩).elim
      · rfl
    rw [if_neg hx]
    exact (sum_eq_zero (fun a _ => he a)).symm

private theorem row_mul_star (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) :
    ((‖∑ a ∈ S, F a‖^2 : ℝ) : ℂ) =
       ∑ a ∈ S, ∑ b ∈ S, F a * star (F b) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [show (starRingEnd ℂ) (∑ a ∈ S, F a) = ∑ a ∈ S, star (F a) from map_sum (starRingEnd ℂ) F S]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]

/-- Exact second-moment expansion; the p,a pair is fixed before the N sum. -/
theorem typeI_energy_expand (X W : ℕ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ a > W, f a = 0) :
    cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN (f * g)) =
      (∑ pa ∈ primeWindow X ×ˢ Icc 1 W, ∑ rc ∈ primeWindow X ×ˢ Icc 1 W,
        ∑ N ∈ Icc (2*X) (4*X),
          typeIAtom X f g N pa.1 pa.2 * star (typeIAtom X f g N rc.1 rc.2)).re := by
  classical
  let S := primeWindow X ×ˢ Icc 1 W
  let I := Icc (2*X) (4*X)
  let F := fun (N : ℕ) (pa : ℕ × ℕ) => typeIAtom X f g N pa.1 pa.2
  unfold cubicEnergy
  change (∑ N ∈ I, ‖afRow (primeWindow X) X N chosenN (f * g)‖^2) =
    (∑ pa ∈ S, ∑ rc ∈ S, ∑ N ∈ I, F N pa * star (F N rc)).re
  have h : ∀ N ∈ I, afRow (primeWindow X) X N chosenN (f * g) = ∑ pa ∈ S, F N pa := by
    intro N hN
    rw [afRow_eq_typeI X N W (mem_Icc.mp hN).1 f g hf, Finset.sum_product]
  calc
    _ = (∑ N ∈ I, (((‖∑ pa ∈ S, F N pa‖^2 : ℝ) : ℂ))).re := by
      rw [Complex.re_sum]
      apply sum_congr rfl
      intro N hN
      rw [h N hN, Complex.ofReal_re]
    _ = _ := by
      simp_rw [row_mul_star]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro u _
      rw [sum_comm]

end
end CubicDiagonal

end BundleSourceCubicTypeIRow

section BundleSourceCubicDivisorSmall
/-! Isolated version of the elementary three-lemma divisor estimate from the
official repository: Conjectures/QuadraticPrimes/LpfBaseline/LpfSieveCore,
namespace LpfBaselineDensity. We isolate it to avoid importing unrelated cuts.
-/
open Filter Real
open scoped BigOperators Topology
namespace CubicDivisorSmall
noncomputable section
theorem succ_le_geometric_factor (a : ℕ) {r : ℝ} (hr : 1 < r) :
    (a : ℝ) + 1 ≤ (r / (r - 1)) * r ^ a := by
  have hsum : (a : ℝ) + 1 ≤ ∑ j ∈ Finset.range (a + 1), r ^ j := by
    simpa using Finset.sum_le_sum (s := Finset.range (a + 1)) (f := fun _ => (1 : ℝ))
      (g := fun j => r ^ j) (fun j _ => one_le_pow₀ hr.le)
  calc
    _ ≤ ∑ j ∈ Finset.range (a + 1), r ^ j := hsum
    _ ≤ r ^ (a + 1) / (r - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
      rw [geom_sum_mul]
      linarith
    _ = _ := by rw [pow_succ', div_mul_eq_mul_div]

theorem succ_le_two_pow_real (a : ℕ) : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ]
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    linarith

theorem divisor_count_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let R : ℝ := (2 : ℝ) ^ ε
  let K : ℝ := R / (R - 1)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) hε
  have hK : 1 ≤ K := by
    change 1 ≤ R / (R - 1)
    exact (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith)
  have hevent : ∀ᶠ p : ℕ in Filter.atTop, (2 : ℝ) ≤ (p : ℝ) ^ ε :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop 2)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp hevent
  let correction (p : ℕ) : ℝ := if p < P then K else 1
  refine ⟨K ^ P, pow_pos (zero_lt_one.trans_le hK) _, fun n hn => ?_⟩
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ) + 1 ≤ correction p * ((p : ℝ) ^ ε) ^ n.factorization p := by
    let a := n.factorization p
    change (a : ℝ) + 1 ≤ correction p * ((p : ℝ) ^ ε) ^ a
    by_cases hsmall : p < P
    · simp only [correction, ite_eq_left hsmall]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hbase : R ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
      exact (succ_le_geometric_factor a hR).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (zero_le_one.trans hK))
    · simp only [correction, ite_eq_right hsmall, one_mul]
      exact (succ_le_two_pow_real a).trans
        (pow_le_pow_left₀ (by norm_num) (hP p (le_of_not_gt hsmall)) _)
  have hpr : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
    have heq (p : ℕ) :
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm,
        Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    simp_rw [heq]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hcorrection : (∏ p ∈ n.primeFactors, correction p) ≤ K ^ P := by
    have hcard : (n.primeFactors.filter (fun p => p < P)).card ≤ P := by
      simpa using Finset.card_le_card (t := Finset.range P)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    simp only [correction, ← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hK hcard
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, correction p * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, correction p) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpr]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcorrection (by positivity)

end
end CubicDivisorSmall

end BundleSourceCubicDivisorSmall

section BundleSourceCubicCoefficients
namespace CubicDiagonal
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

theorem abs_moebius_real (a : ℕ) : |(μ : ArithmeticFunction ℝ) a| ≤ 1 := by
  change |((μ a : ℤ) : ℝ)| ≤ 1
  rw [← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))

theorem vonMangoldt_bounded {Y a : ℕ} (ha : a≤Y) (hY : 1≤Y) :
    |vonMangoldt a| ≤ Real.log Y := by
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hYL : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  by_cases hz : a=0
  · simpa [hz] using hYL
  · exact (ArithmeticFunction.vonMangoldt_le_log (n:=a)).trans
       (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast ha))

theorem afCut_moebius_unit (U a : ℕ) : |afCut U (μ : ArithmeticFunction ℝ) a| ≤ 1 := by
  rw [afCut_apply]
  by_cases h : a≤U
  · rw [if_pos h]; exact abs_moebius_real a
  · simp [h]

theorem afCut_moebius_zero (U a : ℕ) (ha : U<a) : afCut U (μ : ArithmeticFunction ℝ) a = 0 := by
  simp [Nat.not_le.mpr ha]

theorem afCut_moebius_vonMangoldt_abs (U V a Y : ℕ) (ha : a≤Y) (hY : 1≤Y) :
    |(afCut U (μ : ArithmeticFunction ℝ) * afCut V vonMangoldt) a| ≤
      (a.divisors.card : ℝ)*Real.log Y := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, sum_map]
  change |∑ d ∈ a.divisors, afCut U (μ : ArithmeticFunction ℝ) d * afCut V vonMangoldt (a/d)| ≤ _
  calc
    _ ≤ ∑ d ∈ a.divisors, |afCut U (μ : ArithmeticFunction ℝ) d * afCut V vonMangoldt (a/d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ a.divisors, Real.log Y := by
      apply sum_le_sum
      intro d _
      have hΛ : |afCut V vonMangoldt (a/d)| ≤ Real.log Y := by
        by_cases h : a/d≤V
        · simpa [h] using vonMangoldt_bounded ((Nat.div_le_self a d).trans ha) hY
        · have hYL : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
          simpa [h] using hYL
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (afCut_moebius_unit U d)).trans hΛ
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem typeII_alpha_abs (U a : ℕ) :
    |(((μ : ArithmeticFunction ℝ) - afCut U μ) * (ζ : ArithmeticFunction ℝ)) a| ≤
      (a.divisors.card : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  calc
    _ ≤ ∑ d ∈ a.divisors, |((μ : ArithmeticFunction ℝ) - afCut U μ) d| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ a.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [afTail_apply]
      by_cases h : U<d
      · rw [if_pos h]; exact abs_moebius_real d
      · simp [h]
    _ = _ := by simp

theorem typeII_beta_abs (V b Y : ℕ) (hb : b≤Y) (hY : 1≤Y) :
    |(vonMangoldt - afCut V vonMangoldt) b| ≤ Real.log Y := by
  rw [afTail_apply]
  by_cases h : V<b
  · simpa [h] using vonMangoldt_bounded hb hY
  · have hYL : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
    simpa [h] using hYL

end
end CubicDiagonal

end BundleSourceCubicCoefficients

section BundleSourceCubicTypeIScales
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius
namespace CubicDiagonal
noncomputable section

def hundredthCut (X : ℕ) : ℕ := ⌊(X:ℝ)^(1/100:ℝ)⌋₊

theorem hundredthCut_window (X : ℕ) (hX : 1≤X) :
    1≤hundredthCut X ∧ (hundredthCut X:ℝ)≤(X:ℝ)^(1/100:ℝ) ∧
      ((hundredthCut X * hundredthCut X : ℕ):ℝ)≤(X:ℝ)^(1/50:ℝ) := by
  let x : ℝ := X
  have hx : 1≤x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0≤x := zero_le_one.trans hx
  have hp : 1≤x^(1/100:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hU : 1≤hundredthCut X := by unfold hundredthCut; exact (Nat.le_floor (by convert hp; norm_num))
  have hub : (hundredthCut X:ℝ) ≤ x^(1/100:ℝ) := Nat.floor_le (by positivity)
  refine ⟨hU,hub,?_⟩
  push_cast
  calc
    _ ≤ x^(1/100:ℝ)*x^(1/100:ℝ) := mul_le_mul hub hub (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hx)]; norm_num [x]

/-- Uniform small power for both actual short-factor coefficient families. -/
theorem typeI_coeff_scale :
    ∃ K : ℝ, 1≤K ∧ ∀ X U V a : ℕ, 1≤a → a≤X →
      |afCut U (μ : ArithmeticFunction ℝ) a| ≤ K*(X:ℝ)^(1/100:ℝ) ∧
      |(afCut U (μ : ArithmeticFunction ℝ)*afCut V vonMangoldt) a| ≤ K*(X:ℝ)^(1/100:ℝ) := by
  obtain ⟨K,hK,hdiv⟩ := CubicDivisorSmall.divisor_count_le_rpow (show 0<(1/200:ℝ) by norm_num)
  let D := max 1 (200*K)
  have hD : 1≤D := le_max_left _ _
  refine ⟨D,hD,?_⟩
  intro X U V a ha haX
  have hx : 1≤(X:ℝ) := by exact_mod_cast (ha.trans haX)
  have hx0 : 0<(X:ℝ) := zero_lt_one.trans_le hx
  have hxa : (a:ℝ)^(1/200:ℝ) ≤ (X:ℝ)^(1/200:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast haX) (by norm_num)
  have hl : Real.log (X:ℝ) ≤ 200*(X:ℝ)^(1/200:ℝ) := by
    convert Real.log_le_rpow_div hx0.le (show (0:ℝ)<1/200 by norm_num) using 1 <;> ring
  refine ⟨(afCut_moebius_unit U a).trans ((one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_rpow hx (by norm_num)))),?_⟩
  calc
    _ ≤ (a.divisors.card:ℝ)*Real.log (X:ℝ) := afCut_moebius_vonMangoldt_abs U V a X haX (ha.trans haX)
    _ ≤ (K*(X:ℝ)^(1/200:ℝ))*(200*(X:ℝ)^(1/200:ℝ)) :=
      mul_le_mul ((hdiv a ha).trans (mul_le_mul_of_nonneg_left hxa hK.le)) hl (Real.log_nonneg hx) (by positivity)
    _ = (200*K)*((X:ℝ)^(1/200:ℝ)*(X:ℝ)^(1/200:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx0]
      norm_num
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- All the losses in the actual Type-I finite estimate, with fixed
choices ε=1/100 and δ=X^(-1/10). -/
theorem typeI_numeric_budget (x w C K : ℝ) (hx : 1≤x) (hw1 : 1≤w)
    (hw : w≤x^(1/50:ℝ)) (hC : 0≤C) (hK : 0≤K) :
    C*(K*x^(1/100:ℝ))^2 * (x^3*x^(-1/10:ℝ)*(1+Real.log w)^3 +
      x^2*(x^(1/100:ℝ)*((x^(-1/10:ℝ))⁻¹)^6)*w^7) ≤
    (C*K^2*(101^3+1))*x^(3-1/20:ℝ) := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have h1 : 1≤x^(1/100:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hwx : w≤x := hw.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1/50:ℝ)≤1 by norm_num))
  have hlog : 1+Real.log w ≤ 101*x^(1/100:ℝ) := by
    have hl := (Real.log_le_log (zero_lt_one.trans_le hw1) hwx).trans
      (Real.log_le_rpow_div hx0.le (show 0<(1/100:ℝ) by norm_num))
    linarith
  have hinv : (x^(-1/10:ℝ))⁻¹=x^(1/10:ℝ) := by
    rw [show (-1/10:ℝ)=-(1/10) by ring,Real.rpow_neg hx0.le,inv_inv]
  have hgood : (x^(1/100:ℝ))^2*x^3*x^(-1/10:ℝ)*(x^(1/100:ℝ))^3 = x^(3-1/20:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_natCast x 3, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hbad : (x^(1/100:ℝ))^2*x^2*x^(1/100:ℝ)*(x^(1/10:ℝ))^6*(x^(1/50:ℝ))^7 = x^(277/100:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0]
    norm_num
  have hb : x^(277/100:ℝ) ≤ x^(3-1/20:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [hinv]
  calc
    _ ≤ C*(K*x^(1/100:ℝ))^2*(x^3*x^(-1/10:ℝ)*(101*x^(1/100:ℝ))^3 +
      x^2*(x^(1/100:ℝ)*(x^(1/10:ℝ))^6)*(x^(1/50:ℝ))^7) := by
        have hv : 0≤1+Real.log w := add_nonneg zero_le_one (Real.log_nonneg hw1)
        have hw0 : 0≤w := zero_le_one.trans hw1
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hlog 3) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 7) (by positivity))) (by positivity)
    _ = C*K^2*(101^3*((x^(1/100:ℝ))^2*x^3*x^(-1/10:ℝ)*(x^(1/100:ℝ))^3)
        + ((x^(1/100:ℝ))^2*x^2*x^(1/100:ℝ)*(x^(1/10:ℝ))^6*(x^(1/50:ℝ))^7)) := by ring
    _ ≤ C*K^2*(101^3*x^(3-1/20:ℝ)+x^(3-1/20:ℝ)) := by rw [hgood,hbad];gcongr
    _ = _ := by ring

end
end CubicDiagonal

end BundleSourceCubicTypeIScales

section BundleSourceTypeISupport
open scoped BigOperators

namespace CubicDiagonalReduction

/-- In a fixed residue class of p mod a, the two Type-I divisibility
conditions belong to a single progression mod lcm(a,c) if consistent.
The exceptional set may therefore be estimated with coefficients fixed
throughout that residue class of p. -/
theorem typeI_residue_lcm {a c p r u N : ℕ}
    (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    (N ≡ p [MOD a] ∧ N ≡ r [MOD c]) ↔ N ≡ u [MOD a.lcm c] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1.trans hua.symm,h2.trans hur.symm⟩,
    fun ⟨h1,h2⟩ => ⟨h1.trans hua,h2.trans hur⟩⟩

theorem typeI_residue_stable {a c p p' r u N : ℕ}
    (hpp : p' ≡ p [MOD a]) (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    (N ≡ p' [MOD a] ∧ N ≡ r [MOD c]) ↔ N ≡ u [MOD a.lcm c] :=
  typeI_residue_lcm (hua.trans hpp.symm) hur

/-- On the genuine Goldbach range N≥p,r, natural subtraction introduces no
spurious solutions to the divisibility tests. -/
theorem typeI_divisibility_lcm {a c p r u N : ℕ}
    (hp : p ≤ N) (hr : r ≤ N)
    (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    (a ∣ N-p ∧ c ∣ N-r) ↔ N ≡ u [MOD a.lcm c] := by
  rw [← typeI_residue_lcm hua hur]
  exact ⟨fun ⟨ha,hc⟩ => ⟨((Nat.modEq_iff_dvd' hp).mpr ha).symm,
      ((Nat.modEq_iff_dvd' hr).mpr hc).symm⟩,
    fun ⟨ha,hc⟩ => ⟨(Nat.modEq_iff_dvd' hp).mp ha.symm,
      (Nat.modEq_iff_dvd' hr).mp hc.symm⟩⟩

/-- A residue class sampled on [0,L] contains at most L/d+1 integers,
by injection into the quotient coordinate. Handles d=0 as well. -/
theorem residue_count_card (L d u : ℕ) :
    ((Finset.range (L+1)).filter (fun n => n ≡ u [MOD d])).card ≤ L/d+1 := by
  rw [← Finset.card_range (L/d+1)]
  apply Finset.card_le_card_of_injOn (fun n => n/d)
  · intro n hn
    have hn' : n ∈ (Finset.range (L+1)).filter (fun n => n ≡ u [MOD d]) := hn
    have hL : n ≤ L := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hn').1
      omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hL))
  · intro n hn m hm hdiv
    change n/d = m/d at hdiv
    have hnn : n ∈ (Finset.range (L+1)).filter (fun n => n ≡ u [MOD d]) := hn
    have hmm : m ∈ (Finset.range (L+1)).filter (fun n => n ≡ u [MOD d]) := hm
    have hmod : n % d=m % d :=
      (Finset.mem_filter.mp hnn).2.trans (Finset.mem_filter.mp hmm).2.symm
    calc
      n = n % d + d*(n/d) := (Nat.mod_add_div n d).symm
      _ = m % d + d*(m/d) := by rw [hmod,hdiv]
      _ = m := Nat.mod_add_div m d

/-- The common Type-I progression supports at most 4X/lcm(a,c)+1 N values. -/
theorem typeI_support_count (X a c p r u : ℕ)
    (hp : p ≤ 2*X) (hr : r ≤ 2*X)
    (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    ((Finset.Icc (2*X) (4*X)).filter (fun N => a ∣ N-p ∧ c ∣ N-r)).card ≤
      (4*X)/(a.lcm c)+1 := by
  refine (Finset.card_le_card (t := (Finset.range (4*X+1)).filter (fun N => N ≡ u [MOD a.lcm c])) ?_).trans
    (residue_count_card (4*X) (a.lcm c) u)
  intro N hN
  obtain ⟨hI,hdiv⟩ := Finset.mem_filter.mp hN
  obtain ⟨hNlo,hNhi⟩ := Finset.mem_Icc.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hNhi),
    (typeI_divisibility_lcm (hp.trans hNlo) (hr.trans hNlo) hua hur).mp hdiv⟩

end CubicDiagonalReduction


end BundleSourceTypeISupport

section BundleSourceCubicTypeIProgression
namespace CubicDiagonal
open Finset ArithmeticFunction CubicDiagonalReduction
noncomputable section

/-- Exact inclusive endpoints, including the original dyadic N window. -/
def typeIWindow (X p r : ℕ) : Finset ℕ :=
  Icc (max (2*X) (max (p+X+1) (r+X+1))) (min (4*X) (min (p+2*X) (r+2*X)))

theorem mem_typeIWindow (X p r N : ℕ) :
    N ∈ typeIWindow X p r ↔
      N ∈ Icc (2*X) (4*X) ∧ X < N-p ∧ N-p ≤ 2*X ∧ X < N-r ∧ N-r ≤ 2*X := by
  simp only [typeIWindow, mem_Icc, max_le_iff, le_min_iff]
  omega

/-- A fixed progression supplies the same coefficients for all p in the
given residue class; nonmatching progressions vanish, not an additional cost. -/
def typeIFixed (r a c u N : ℕ) : ℂ :=
  if N ≡ u [MOD a.lcm c] then star (chosenN r N) else 0

def typeILogRatio (g : ArithmeticFunction ℝ) (p a N : ℕ) : ℝ :=
  g ((N-p)/a) / Real.log (N-p : ℕ)

theorem typeI_pair_progression (X p r a c u : ℕ) (f g : ArithmeticFunction ℝ)
    (hp : p ≤ 2*X) (hr : r ≤ 2*X) (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    (∑ N ∈ Icc (2*X) (4*X), typeIAtom X f g N p a * star (typeIAtom X f g N r c)) =
      ((f a * f c : ℝ) : ℂ) *
        ∑ N ∈ typeIWindow X p r,
          ((typeILogRatio g p a N * typeILogRatio g r c N : ℝ) : ℂ) *
            (typeIFixed r a c u N * chosenN p N) := by
  classical
  rw [mul_sum]
  have hwin : typeIWindow X p r =
      (Icc (2*X) (4*X)).filter (fun N => X < N-p ∧ N-p ≤ 2*X ∧ X < N-r ∧ N-r ≤ 2*X) := by
    ext N
    simp only [mem_typeIWindow, mem_filter]
  rw [hwin, sum_filter]
  apply sum_congr rfl
  intro N hN
  have hd := typeI_divisibility_lcm (hp.trans (mem_Icc.mp hN).1)
      (hr.trans (mem_Icc.mp hN).1) hua hur
  by_cases hh : X < N-p ∧ N-p ≤ 2*X ∧ X < N-r ∧ N-r ≤ 2*X
  · rw [if_pos hh]
    by_cases hmod : N ≡ u [MOD a.lcm c]
    · obtain ⟨ha, hc⟩ := hd.mpr hmod
      have hpa : X < N-p ∧ N-p ≤ 2*X ∧ a ∣ N-p := ⟨hh.1,hh.2.1,ha⟩
      have hrc : X < N-r ∧ N-r ≤ 2*X ∧ c ∣ N-r := ⟨hh.2.2.1,hh.2.2.2,hc⟩
      simp only [typeIAtom, if_pos hpa, if_pos hrc, typeIFixed, if_pos hmod, typeILogRatio, star_mul]
      have hs (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp
      rw [hs]
      push_cast
      ring
    · have hno := fun h : a ∣ N-p ∧ c ∣ N-r => hmod (hd.mp h)
      by_cases ha : a ∣ N-p
      · have hc : ¬ c ∣ N-r := fun hc => hno ⟨ha,hc⟩
        simp [typeIAtom, typeIFixed, hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,ha,hc,hmod]
      · simp [typeIAtom,typeIFixed,hmod,ha]
  · rw [if_neg hh]
    by_cases hh₁ : X < N-p ∧ N-p ≤ 2*X
    · have hh₂ : ¬ (X < N-r ∧ N-r ≤ 2*X) :=
        fun hp₂ => hh ⟨hh₁.1,hh₁.2,hp₂.1,hp₂.2⟩
      have hz : typeIAtom X f g N r c = 0 := by
        unfold typeIAtom
        exact if_neg (fun h0 => hh₂ ⟨h0.1,h0.2.1⟩)
      simp [hz]
    · have hz : typeIAtom X f g N p a = 0 := by
        unfold typeIAtom
        exact if_neg (fun h0 => hh₁ ⟨h0.1,h0.2.1⟩)
      simp [hz]

end
end CubicDiagonal

end BundleSourceCubicTypeIProgression

section BundleSourceTypeILogWeights
namespace CubicDiagonalReduction

noncomputable section

/-- Rectangular Type I (f=log) weight within its actual positive dyadic support. -/
def logRatio (a q : ℝ) : ℝ := Real.log (q/a) / Real.log q

theorem logRatio_eq_sub (a q : ℝ) (ha : 0<a) (hq : 1<q) :
    logRatio a q = 1-Real.log a / Real.log q := by
  rw [logRatio, Real.log_div (by linarith : q≠0) (ne_of_gt ha), sub_div,
    div_self (ne_of_gt (Real.log_pos hq))]

theorem reciprocal_log_antitone {q Q : ℝ} (hq : 1<q) (hQ : q≤Q) :
    (Real.log Q)⁻¹ ≤ (Real.log q)⁻¹ := by
  have hlogQ : 0<Real.log Q := Real.log_pos (hq.trans_le hQ)
  have hlogq : 0<Real.log q := Real.log_pos hq
  exact (inv_le_inv₀ hlogQ hlogq).mpr (Real.log_le_log (by linarith) hQ)

theorem logRatio_monotone {a q Q : ℝ} (ha : 1≤a) (hq : 1<q) (hQ : q≤Q) :
    logRatio a q ≤ logRatio a Q := by
  have ha' : 0<a := by linarith
  rw [logRatio_eq_sub a q ha' hq, logRatio_eq_sub a Q ha' (hq.trans_le hQ)]
  apply sub_le_sub_left
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (reciprocal_log_antitone hq hQ) (Real.log_nonneg ha)

theorem logRatio_nonneg {a q : ℝ} (ha : 1≤a) (hqa : a≤q) (hq : 1<q) :
    0≤logRatio a q := by
  unfold logRatio
  exact div_nonneg (Real.log_nonneg ((one_le_div (by linarith : 0<a)).mpr hqa)) (Real.log_pos hq).le

theorem logRatio_le_one {a q : ℝ} (ha : 1≤a) (hq : 1<q) :
    logRatio a q ≤ 1 := by
  rw [logRatio_eq_sub a q (by linarith) hq]
  exact sub_le_self _ (div_nonneg (Real.log_nonneg ha) (Real.log_pos hq).le)

/-- No product-variation lemma is necessary in Type I: when f=log both
normalized factors are nonnegative increasing; their product is increasing. -/
theorem logRatio_product_monotone {a c q r Q R : ℝ}
    (ha : 1≤a) (hc : 1≤c) (hqa : a≤q) (hrc : c≤r)
    (hq : 1<q) (hr : 1<r) (hQ : q≤Q) (hR : r≤R) :
    logRatio a q * logRatio c r ≤ logRatio a Q * logRatio c R :=
  mul_le_mul (logRatio_monotone ha hq hQ) (logRatio_monotone hc hr hR)
    (logRatio_nonneg hc hrc hr) (logRatio_nonneg ha (hqa.trans hQ) (hq.trans_le hQ))

/-- Type I (f=1) and Type II instead have the product of two nonnegative
decreasing reciprocal logs. -/
theorem reciprocal_log_product_antitone {q r Q R : ℝ}
    (hq : 1<q) (hr : 1<r) (hQ : q≤Q) (hR : r≤R) :
    (Real.log Q)⁻¹ * (Real.log R)⁻¹ ≤ (Real.log q)⁻¹ * (Real.log r)⁻¹ :=
  mul_le_mul (reciprocal_log_antitone hq hQ) (reciprocal_log_antitone hr hR)
    (inv_nonneg.mpr (Real.log_pos (hr.trans_le hR)).le) (inv_nonneg.mpr (Real.log_pos hq).le)

theorem reciprocal_log_le_one {q : ℝ} (hq : Real.exp 1 ≤ q) :
    (Real.log q)⁻¹ ≤ 1 := by
  have h : 1≤Real.log q := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hq
  have hpos : 0<Real.log q := by linarith
  simpa only [inv_one] using (inv_le_inv₀ hpos (show (0:ℝ)<1 by norm_num)).mpr h

end
end CubicDiagonalReduction


end BundleSourceTypeILogWeights

section BundleSourceCubicAbel
namespace CubicDiagonal
open Finset
open scoped BigOperators

theorem finite_abel (f w : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range n, f i * w i) =
      (∑ i ∈ range n, f i) * w n +
      ∑ j ∈ range n, (∑ i ∈ range (j+1), f i) * (w j - w (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ i ∈ range n, f i * w i) + f n * w n := sum_range_succ _ _
      _ = _ := by
        rw [ih]
        simp only [sum_range_succ _ n]
        ring

/-- Bounded variation costs only the endpoint and total variation; the
initial segment estimate can come from a maximal interval bound. -/
theorem finite_abel_bound (f w : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (h : ∀ m : ℕ, m ≤ n → ‖∑ i ∈ range m, f i‖ ≤ M) :
    ‖∑ i ∈ range n, f i * w i‖ ≤
      M * (‖w n‖ + ∑ j ∈ range n, ‖w j - w (j+1)‖) := by
  rw [finite_abel]
  calc
    _ ≤ ‖(∑ i ∈ range n, f i) * w n‖ +
        ‖∑ j ∈ range n, (∑ i ∈ range (j+1), f i) * (w j - w (j+1))‖ :=
      norm_add_le _ _
    _ ≤ M * ‖w n‖ + ∑ j ∈ range n, M * ‖w j - w (j+1)‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h n le_rfl) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h _ (mem_range.mp hj)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

theorem finite_real_monotone_variation (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ j < n, w (j+1) ≤ w j) :
    (∑ j ∈ range n, |w j - w (j+1)|) = w 0 - w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun j hj => hw j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      abs_of_nonneg (sub_nonneg.mpr (hw n (Nat.lt_succ_self n)))]
    ring

end CubicDiagonal

end BundleSourceCubicAbel

section BundleSourceIntervalWeights
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

def typeIILower (X A b d : ℤ) : ℤ := max (A+1) (X/b+1) + max 0 d

def typeIIUpper (X A b d : ℤ) : ℤ := min (2*A) (2*X/b) + min 0 d

/-- Exact a window from both a dyadic conditions and both q dyadic conditions,
including signed d. The b denominator is positive; no loss from replacing
the progression by an arbitrary length-X translate is introduced. -/
theorem typeII_support_window (X A b d a : ℤ) (hb : 0<b) :
    (X < a*b ∧ a*b ≤ 2*X ∧ X < (a-d)*b ∧ (a-d)*b ≤ 2*X ∧
      A<a ∧ a≤2*A ∧ A<a-d ∧ a-d≤2*A) ↔
    a∈Finset.Icc (typeIILower X A b d) (typeIIUpper X A b d) := by
  have hle (s t : ℤ) : s*b ≤ t ↔ s ≤ t/b := (Int.le_ediv_iff_mul_le hb).symm
  have hlt (s t : ℤ) : t < s*b ↔ t/b < s := by
    simpa only [not_le] using not_congr (hle s t)
  simp only [hle,hlt,Finset.mem_Icc,typeIILower,typeIIUpper]
  omega

theorem typeII_window_upper_le (X A b d : ℤ) : typeIIUpper X A b d ≤ 2*A := by
  dsimp [typeIIUpper]
  omega

theorem typeII_window_lower_ge (X A b d : ℤ) : A+1 ≤ typeIILower X A b d := by
  dsimp [typeIILower]
  omega

/-- A real weight monotone in either direction on its actual half-open
integer interval and bounded in [0,1] costs a factor at most two relative
to the unweighted interval maximum. All cutoffs remain exact. -/
theorem abel_Ico_unit_monotone (f : ℕ→ℂ) (w : ℕ→ℝ) (l r : ℕ) (M : ℝ)
    (hlr : l≤r) (hM0 : 0≤M)
    (hM : ∀ t, l≤t → t≤r → ‖∑ i∈Finset.Ico l t,f i‖≤M)
    (hw : ∀ t,l≤t → t≤r → 0≤w t ∧ w t≤1)
    (hmono : (∀ t,l≤t → t<r → w (t+1)≤w t) ∨
      (∀ t,l≤t → t<r → w t≤w (t+1))) :
    ‖∑ i∈Finset.Ico l r, f i*(w i:ℂ)‖ ≤ 2*M := by
  let L := r-l
  let f₀ (j : ℕ) := f (l+j)
  let w₀ (j : ℕ) := w (l+j)
  have hPrefix (j : ℕ) (hj : j≤L) : ‖∑ i∈Finset.range j, f₀ i‖ ≤ M := by
    have he := hM (l+j) (by omega) (by dsimp [L] at hj; omega)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at he
    simpa only [f₀,Nat.add_comm] using he
  have hWl := hw l le_rfl hlr
  have hWr := hw r hlr le_rfl
  have hend : w₀ L = w r := by
    dsimp [w₀,L]
    rw [Nat.add_sub_of_le hlr]
  have hzero : w₀ 0 = w l := by simp [w₀]
  have hv : (∑ j∈Finset.range L, |w₀ j-w₀ (j+1)|) ≤ 1 := by
    rcases hmono with dec|inc
    · have hdec (j : ℕ) (hj : j<L) : w₀ (j+1)≤w₀ j := by
        dsimp [L] at hj
        simpa only [w₀, Nat.add_assoc] using dec (l+j) (by omega) (by omega)
      rw [CubicDiagonal.finite_real_monotone_variation w₀ L hdec,hend,hzero]
      linarith [hWl.2,hWr.1]
    · have hdec (j : ℕ) (hj : j<L) : -w₀ (j+1)≤ -w₀ j := by
        dsimp [L] at hj
        simpa only [w₀,Nat.add_assoc,neg_le_neg_iff] using inc (l+j) (by omega) (by omega)
      have hvar := CubicDiagonal.finite_real_monotone_variation (fun j => -w₀ j) L hdec
      simp only [neg_sub_neg, abs_sub_comm (w₀ (_+1)) (w₀ _),hend,hzero] at hvar
      rw [hvar]
      linarith [hWr.2,hWl.1]
  have hab := CubicDiagonal.finite_abel_bound f₀ (fun i => (w₀ i:ℂ)) L M hPrefix
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hend, abs_of_nonneg hWr.1] at hab
  rw [Finset.sum_Ico_eq_sum_range]
  calc
    _ ≤ M*(w r + ∑ j∈Finset.range L,|w₀ j-w₀ (j+1)|) := by
      simpa only [L,f₀,w₀,Nat.add_comm] using hab
    _ ≤ M*2 := mul_le_mul_of_nonneg_left (by linarith [hWr.2,hv]) hM0
    _ = _ := mul_comm _ _

end
end CubicDiagonalReduction


end BundleSourceIntervalWeights

section BundleSourceCubicTypeIAbel
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
noncomputable section

def typeIG (isLog : Bool) : ArithmeticFunction ℝ :=
  if isLog then ArithmeticFunction.log else (ζ : ArithmeticFunction ℝ)

def typeIExtendedWeight (isLog : Bool) (p a N : ℕ) : ℝ :=
  if isLog then logRatio a (N-p : ℕ) else (Real.log (N-p : ℕ))⁻¹

theorem typeILogRatio_eq_extended (isLog : Bool) (p a N : ℕ) (ha : 0<a)
    (hq : 0 < N-p) (hd : a ∣ N-p) :
    typeILogRatio (typeIG isLog) p a N = typeIExtendedWeight isLog p a N := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hqdiv : (N-p)/a ≠ 0 := by
    intro hh
    have hz := Nat.div_mul_cancel hd
    rw [hh,zero_mul] at hz
    omega
  cases isLog
  · simp [typeILogRatio, typeIG, typeIExtendedWeight, hqdiv, one_div]
  · simp [typeILogRatio,typeIG,typeIExtendedWeight,logRatio,Nat.cast_div hd haR]

theorem typeIExtendedWeight_unit (isLog : Bool) (p a N X : ℕ) (ha : 1≤a)
    (haX : a≤X) (hq : X<N-p) (hX : 1≤X) (hExp : Real.exp 1 ≤ X) :
    0 ≤ typeIExtendedWeight isLog p a N ∧ typeIExtendedWeight isLog p a N ≤ 1 := by
  have hp : (1:ℝ)<(N-p:ℕ) := by exact_mod_cast hX.trans_lt hq
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have hqR : (a:ℝ)≤(N-p:ℕ) := by exact_mod_cast haX.trans hq.le
  have hx : (X : ℝ) ≤ (N-p:ℕ) := by exact_mod_cast hq.le
  cases isLog
  · change 0≤(Real.log (N-p:ℕ))⁻¹ ∧ (Real.log (N-p:ℕ))⁻¹ ≤ 1
    exact ⟨inv_nonneg.mpr (Real.log_pos hp).le, reciprocal_log_le_one (hExp.trans hx)⟩
  · change 0≤logRatio a (N-p:ℕ) ∧ logRatio a (N-p:ℕ) ≤ 1
    exact ⟨logRatio_nonneg haR hqR hp, logRatio_le_one haR hp⟩

theorem typeIExtendedWeight_product_mono (isLog : Bool) (p r a c N T X : ℕ)
    (ha : 1≤a) (hc : 1≤c) (haX : a≤X) (hcX : c≤X)
    (hqp : X<N-p) (hqr : X<N-r) (hX : 1≤X) (hNT : N≤T) :
    if isLog then
      typeIExtendedWeight isLog p a N * typeIExtendedWeight isLog r c N ≤
        typeIExtendedWeight isLog p a T * typeIExtendedWeight isLog r c T
    else
      typeIExtendedWeight isLog p a T * typeIExtendedWeight isLog r c T ≤
        typeIExtendedWeight isLog p a N * typeIExtendedWeight isLog r c N := by
  have hp : (1:ℝ)<(N-p:ℕ) := by exact_mod_cast hX.trans_lt hqp
  have hr : (1:ℝ)<(N-r:ℕ) := by exact_mod_cast hX.trans_lt hqr
  have hpt : ((N-p:ℕ):ℝ)≤(T-p:ℕ) := by exact_mod_cast Nat.sub_le_sub_right hNT p
  have hrt : ((N-r:ℕ):ℝ)≤(T-r:ℕ) := by exact_mod_cast Nat.sub_le_sub_right hNT r
  cases isLog
  · exact reciprocal_log_product_antitone hp hr hpt hrt
  · have haR : (1:ℝ)≤a := by exact_mod_cast ha
    have hcR : (1:ℝ)≤c := by exact_mod_cast hc
    have hpa : (a:ℝ)≤(N-p:ℕ) := by exact_mod_cast haX.trans hqp.le
    have hrc : (c:ℝ)≤(N-r:ℕ) := by exact_mod_cast hcX.trans hqr.le
    exact logRatio_product_monotone haR hcR hpa hrc hp hr hpt hrt

theorem typeI_pair_progression_extended (X p r a c u : ℕ) (f : ArithmeticFunction ℝ)
    (isLog : Bool) (hp : p≤2*X) (hr : r≤2*X) (ha : 0<a) (hc : 0<c)
    (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) :
    (∑ N ∈ Icc (2*X) (4*X), typeIAtom X f (typeIG isLog) N p a *
        star (typeIAtom X f (typeIG isLog) N r c)) =
      ((f a*f c : ℝ):ℂ)* ∑ N ∈ typeIWindow X p r,
        (typeIFixed r a c u N * chosenN p N) *
          ((typeIExtendedWeight isLog p a N * typeIExtendedWeight isLog r c N : ℝ):ℂ) := by
  rw [typeI_pair_progression X p r a c u f _ hp hr hua hur]
  congr 1
  apply sum_congr rfl
  intro N hN
  obtain ⟨hI,hlo,_,hlo',_⟩ := (mem_typeIWindow X p r N).mp hN
  unfold typeIFixed
  have hd := typeI_divisibility_lcm (hp.trans (mem_Icc.mp hI).1) (hr.trans (mem_Icc.mp hI).1) hua hur
  by_cases hm : N ≡ u [MOD a.lcm c]
  · obtain ⟨hda,hdc⟩ := hd.mpr hm
    simp only [if_pos hm, typeILogRatio_eq_extended isLog p a N ha (by omega) hda,
      typeILogRatio_eq_extended isLog r c N hc (by omega) hdc]
    ring
  · simp [hm]

theorem typeI_pair_norm_le (X p r a c u : ℕ) (f : ArithmeticFunction ℝ) (isLog : Bool)
    (hX : 1≤X) (hExp : Real.exp 1≤X) (hp : p≤2*X) (hr : r≤2*X)
    (ha : 1≤a) (hc : 1≤c) (haX : a≤X) (hcX : c≤X)
    (hua : u ≡ p [MOD a]) (hur : u ≡ r [MOD c]) (M : ℝ) (hM : 0≤M)
    (hunw : ∀ l t : ℕ, l≤t → t≤4*X+1 →
      ‖∑ n ∈ Ico l t, typeIFixed r a c u n * chosenN p n‖ ≤ M) :
    ‖∑ N ∈ Icc (2*X) (4*X), typeIAtom X f (typeIG isLog) N p a *
        star (typeIAtom X f (typeIG isLog) N r c)‖ ≤ 2*|f a| *|f c| *M := by
  rw [typeI_pair_progression_extended X p r a c u f isLog hp hr ha hc hua hur]
  let L := max (2*X) (max (p+X+1) (r+X+1))
  let H := min (4*X) (min (p+2*X) (r+2*X)) + 1
  let w := fun n => typeIExtendedWeight isLog p a n * typeIExtendedWeight isLog r c n
  let F := fun n => typeIFixed r a c u n * chosenN p n
  have he : typeIWindow X p r = Ico L H := by
    ext n
    dsimp [typeIWindow,L,H]
    simp only [mem_Icc,mem_Ico]
    omega
  have hH : H≤4*X+1 := Nat.succ_le_succ (min_le_left _ _)
  have hq (n : ℕ) (hn : L≤n) : X<n-p ∧ X<n-r := by
    have hh := (le_max_right (2*X) (max (p+X+1) (r+X+1))).trans hn
    have hp' := (le_max_left (p+X+1) (r+X+1)).trans hh
    have hr' := (le_max_right (p+X+1) (r+X+1)).trans hh
    omega
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  change (|f a| *|f c|)*‖∑ n ∈ Ico L H, F n*(w n:ℂ)‖ ≤ _
  by_cases hLH : L≤H
  · have hw n (hn : L≤n) (_ : n≤H) : 0≤w n ∧ w n≤1 := by
      have hpw := typeIExtendedWeight_unit isLog p a n X ha haX (hq n hn).1 hX hExp
      have hrw := typeIExtendedWeight_unit isLog r c n X hc hcX (hq n hn).2 hX hExp
      exact ⟨mul_nonneg hpw.1 hrw.1, mul_le_one₀ hpw.2 hrw.1 hrw.2⟩
    have hmono : (∀ n,L≤n → n<H → w (n+1)≤w n) ∨
        (∀ n,L≤n → n<H → w n≤w (n+1)) := by
      cases isLog
      · left
        intro n hn _
        exact typeIExtendedWeight_product_mono false p r a c n (n+1) X ha hc haX hcX
          (hq n hn).1 (hq n hn).2 hX (Nat.le_succ _)
      · right
        intro n hn _
        exact typeIExtendedWeight_product_mono true p r a c n (n+1) X ha hc haX hcX
          (hq n hn).1 (hq n hn).2 hX (Nat.le_succ _)
    have hab := abel_Ico_unit_monotone F w L H M hLH hM
      (fun t ht htH => hunw L t ht (htH.trans hH)) hw hmono
    calc
      _ ≤ (|f a| *|f c|)*(2*M) := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  · have hi : Ico L H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hLH ((mem_Ico.mp hn).1.trans (mem_Ico.mp hn).2.le)
    rw [hi,sum_empty,norm_zero,mul_zero]
    positivity

theorem typeI_pair_incompatible (X p r a c : ℕ) (f g : ArithmeticFunction ℝ)
    (hp : p≤2*X) (hr : r≤2*X)
    (h : ¬ ∃ u : ℕ, u ≡ p [MOD a] ∧ u ≡ r [MOD c]) :
    (∑ N ∈ Icc (2*X) (4*X), typeIAtom X f g N p a *
        star (typeIAtom X f g N r c)) = 0 := by
  apply sum_eq_zero
  intro N hN
  have hpN := hp.trans (mem_Icc.mp hN).1
  have hrN := hr.trans (mem_Icc.mp hN).1
  by_cases ha : a ∣ N-p
  · have hc : ¬ c ∣ N-r := fun hc => h ⟨N, ((Nat.modEq_iff_dvd' hpN).mpr ha).symm,
        ((Nat.modEq_iff_dvd' hrN).mpr hc).symm⟩
    have he : typeIAtom X f g N r c = 0 := by
      unfold typeIAtom
      exact if_neg (fun hh => hc hh.2.2)
    simp [he]
  · have he : typeIAtom X f g N p a = 0 := by
      unfold typeIAtom
      exact if_neg (fun hh => ha hh.2.2)
    simp [he]

end
end CubicDiagonal

end BundleSourceCubicTypeIAbel

section BundleSourceTypeIWeights
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

private def gcdCoordinates (ac : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  let g := ac.1.gcd ac.2
  (g,(ac.1/g,ac.2/g))

private lemma gcd_recover_left (ac : ℕ × ℕ) :
    (gcdCoordinates ac).1*(gcdCoordinates ac).2.1=ac.1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma gcd_recover_right (ac : ℕ × ℕ) :
    (gcdCoordinates ac).1*(gcdCoordinates ac).2.2=ac.2 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

private theorem gcdCoordinates_injective : Function.Injective gcdCoordinates := by
  intro ac bd he
  apply Prod.ext
  · rw [← gcd_recover_left ac, ← gcd_recover_left bd, he]
  · rw [← gcd_recover_right ac, ← gcd_recover_right bd, he]

private theorem gcdCoordinates_mapsTo (W : ℕ) :
    (Finset.image gcdCoordinates ((Finset.Icc 1 W) ×ˢ (Finset.Icc 1 W))) ⊆
      (Finset.Icc 1 W) ×ˢ ((Finset.Icc 1 W) ×ˢ (Finset.Icc 1 W)) := by
  intro v hv
  obtain ⟨ac,hac,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac
  obtain ⟨ha1,haW⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hc1,hcW⟩ := Finset.mem_Icc.mp hc
  have hg : 0 < ac.1.gcd ac.2 := Nat.gcd_pos_of_pos_left _ ha1
  have hga : ac.1.gcd ac.2 ≤ ac.1 := Nat.le_of_dvd ha1 (Nat.gcd_dvd_left _ _)
  have hgc : ac.1.gcd ac.2 ≤ ac.2 := Nat.le_of_dvd hc1 (Nat.gcd_dvd_right _ _)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg,hga.trans haW⟩,
    Finset.mem_product.mpr ⟨
      Finset.mem_Icc.mpr ⟨Nat.div_pos hga hg,(Nat.div_le_self _ _).trans haW⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hgc hg,(Nat.div_le_self _ _).trans hcW⟩⟩⟩

private lemma lcm_gcdCoordinates (ac : ℕ × ℕ) (ha : 0<ac.1) :
    ac.1.lcm ac.2 = (gcdCoordinates ac).1*((gcdCoordinates ac).2.1*(gcdCoordinates ac).2.2) := by
  let g := gcdCoordinates ac
  have hg : 0<g.1 := Nat.gcd_pos_of_pos_left _ ha
  apply mul_left_cancel₀ hg.ne'
  calc
    g.1 * ac.1.lcm ac.2 = ac.1*ac.2 := Nat.gcd_mul_lcm _ _
    _ = (g.1*g.2.1)*(g.1*g.2.2) := by rw [gcd_recover_left ac,gcd_recover_right ac]
    _ = _ := by ring

/-- The Type-I good kernel sees the global p count, with no extra factor a.
The sum of its reciprocal lcm weights is bounded by a product of three
ordinary harmonic sums. -/
theorem lcm_inverse_sum (W : ℕ) :
    (∑ a ∈ Finset.Icc 1 W, ∑ c ∈ Finset.Icc 1 W, ((a.lcm c : ℕ) : ℝ)⁻¹) ≤
      (∑ n ∈ Finset.Icc 1 W, (n:ℝ)⁻¹)^3 := by
  let I := Finset.Icc 1 W
  let f (ac : ℕ × ℕ) := ((ac.1.lcm ac.2 : ℕ):ℝ)⁻¹
  let g (z : ℕ × (ℕ × ℕ)) := (z.1:ℝ)⁻¹*((z.2.1:ℝ)⁻¹*(z.2.2:ℝ)⁻¹)
  calc
    _ = ∑ ac ∈ I ×ˢ I, f ac := by rw [Finset.sum_product]
    _ ≤ ∑ z ∈ I ×ˢ (I ×ˢ I), g z := by
      refine Finset.sum_le_sum_of_injOn gcdCoordinates gcdCoordinates_injective.injOn
        (gcdCoordinates_mapsTo W) ?_ (fun _ _ _ => by dsimp [g]; positivity)
      intro ac hac
      have ha := (Finset.mem_Icc.mp (Finset.mem_product.mp hac).1).1
      dsimp only [f,g]
      rw [lcm_gcdCoordinates ac ha, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
    _ = _ := by
      simp only [Finset.sum_product,g]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

theorem lcm_inverse_sum_log (W : ℕ) :
    (∑ a ∈ Finset.Icc 1 W, ∑ c ∈ Finset.Icc 1 W, ((a.lcm c : ℕ) : ℝ)⁻¹) ≤
      (1+Real.log (W:ℝ))^3 := by
  have h := harmonic_le_one_add_log W
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact (lcm_inverse_sum W).trans (pow_le_pow_left₀ (by positivity) h 3)

/-- The Type-I bad rows carry at most a times the number per congruence
class. After cancellation of one lcm in the support length, the remaining
elementary total is at most W⁷. -/
theorem lcm_bad_coefficient_sum (W : ℕ) :
    (∑ a ∈ Finset.Icc 1 W, ∑ c ∈ Finset.Icc 1 W, (a:ℝ)*((a.lcm c:ℕ):ℝ)^2) ≤ (W:ℝ)^7 := by
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 W, ∑ c ∈ Finset.Icc 1 W, (W:ℝ)^5 := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => ?_
      obtain ⟨ha1,haW⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hc1,hcW⟩ := Finset.mem_Icc.mp hc
      have hN : a.lcm c ≤ W^2 :=
        (Nat.le_of_dvd (Nat.mul_pos ha1 hc1) (Nat.lcm_dvd_mul a c)).trans
        (by rw [pow_two]; exact Nat.mul_le_mul haW hcW)
      have hR : ((a.lcm c:ℕ):ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast hN
      have haR : (a:ℝ) ≤ W := by exact_mod_cast haW
      calc
        _ ≤ (W:ℝ)*((W:ℝ)^2)^2 := by gcongr
        _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring

end
end CubicDiagonalReduction


end BundleSourceTypeIWeights

section BundleSourceTypeIIAggregate
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

/-- At fixed (r,d), apply the strong estimate except on the finite exceptional
row set. In the use here, each prime row comes from at most one b. -/
theorem finite_good_bad {ι : Type*} (P : Finset ι) (bad : ι → Prop)
    [DecidablePred bad] (z : ι → ℝ) (B M U δ : ℝ)
    (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (hP : (P.card:ℝ) ≤ B) (hB : ((P.filter bad).card:ℝ) ≤ M)
    (hbad : ∀ p ∈ P, bad p → z p ≤ U)
    (hgood : ∀ p ∈ P, ¬bad p → z p ≤ U*δ) :
    (∑ p ∈ P, z p) ≤ U*(B*δ+M) := by
  have hgb : (((P.filter fun p => ¬bad p).card:ℕ):ℝ) ≤ B :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ P))).trans hP
  have hsplit : (∑ p ∈ P, z p) =
      (∑ p ∈ P.filter bad, z p) + ∑ p ∈ P.filter (fun p => ¬bad p), z p := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : bad p <;> simp [h]
  rw [hsplit]
  calc
    _ ≤ (∑ p ∈ P.filter bad, U) + ∑ p ∈ P.filter (fun p => ¬bad p), U*δ := by
      apply add_le_add <;> apply Finset.sum_le_sum
      · exact fun p hp => hbad p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      · exact fun p hp => hgood p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    _ ≤ M*U+B*(U*δ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hB hU)
        (mul_le_mul_of_nonneg_right hgb (mul_nonneg hU hδ))
    _ = _ := by ring

/-- Exact post-Markov aggregation of the diagonal, good and exceptional
Type-II contributions. Here W is a nonnegative coefficient loss and C is
the harmless scale constant in AB≤CX. -/
theorem typeII_aggregate (E β D G H X A B δ M W C : ℝ)
    (hX : 0 ≤ X) (hA : 0<A) (hB : 0<B)
    (hδ : 0≤δ) (hM : 0≤M) (hW : 0≤W) (_hC : 0≤C)
    (hβ0 : 0≤β) (hAB : A*B ≤ C*X)
    (hE : E ≤ β*(D+G+H)) (hβ : β ≤ B*W)
    (hD : D ≤ X*A*B*W) (hG : G ≤ X*A*(B*A*δ)*W) (hH : H ≤ X*A*(A*M)*W) :
    E ≤ W^2*C^2*X^3*(A⁻¹+δ+M/B) := by
  have hsum : D+G+H ≤ X*A*B*W+X*A*(B*A*δ)*W+X*A*(A*M)*W := by
    exact add_le_add (add_le_add hD hG) hH
  have hpos : 0 ≤ X*A*B*W+X*A*(B*A*δ)*W+X*A*(A*M)*W := by positivity
  have hsq : (A*B)^2 ≤ (C*X)^2 := pow_le_pow_left₀ (by positivity) hAB 2
  calc
    _ ≤ β*(D+G+H) := hE
    _ ≤ β*(X*A*B*W+X*A*(B*A*δ)*W+X*A*(A*M)*W) :=
      mul_le_mul_of_nonneg_left hsum hβ0
    _ ≤ (B*W)*(X*A*B*W+X*A*(B*A*δ)*W+X*A*(A*M)*W) :=
      mul_le_mul_of_nonneg_right hβ hpos
    _ = (W^2*X*(A⁻¹+δ+M/B))*(A*B)^2 := by
      field_simp [ne_of_gt hA, ne_of_gt hB]
    _ ≤ (W^2*X*(A⁻¹+δ+M/B))*(C*X)^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Once A and B are at least X^σ, the exceptional row cost is harmless
as soon as τ+ζ≤σ. The lemma explicitly prevents the no-saving parameter
choice τ=σ. -/
theorem typeII_power_saving (X A B δ M σ τ ζ : ℝ)
    (hX : 1≤X) (hA : X^σ ≤ A) (hB : X^σ ≤ B)
    (hδ : δ ≤ X^(-ζ)) (hM : M ≤ X^τ)
    (hσ : ζ≤σ) (hgap : τ+ζ ≤ σ) :
    A⁻¹+δ+M/B ≤ 3*X^(-ζ) := by
  have hX' : 0<X := lt_of_lt_of_le zero_lt_one hX
  have hpow : 0 < X^σ := Real.rpow_pos_of_pos hX' _
  have hB' : 0 < B := hpow.trans_le hB
  have hAi : A⁻¹ ≤ X^(-ζ) := by
    calc
      _ ≤ (X^σ)⁻¹ := (inv_le_inv₀ (hpow.trans_le hA) hpow).mpr hA
      _ = X^(-σ) := (Real.rpow_neg (le_of_lt hX') σ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hσ)
  have hMi : M/B ≤ X^(-ζ) := by
    calc
      _ ≤ (X^τ)*(X^σ)⁻¹ := by
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hB' hpow).mpr hB) (by positivity)
      _ = X^(τ-σ) := by
        rw [← Real.rpow_neg (le_of_lt hX') σ, ← Real.rpow_add hX']
        simp only [sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  linarith

end
end CubicDiagonalReduction


end BundleSourceTypeIIAggregate

section BundleSourceTypeIAggregate
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

/-- Summing exceptions over residues incurs ×a only on the exceptional
term. The globally good p rows are counted just once. -/
theorem typeI_residue_good_bad (P : Finset ℕ) (a : ℕ) (ha : 0<a)
    (bad : ℕ → Prop) [DecidablePred bad] (z : ℕ → ℝ) (X M U δ : ℝ)
    (hU : 0≤U) (hδ : 0≤δ) (hP : (P.card:ℝ)≤X)
    (hM : ∀ j<a, ((((P.filter bad).filter (fun p => p % a=j)).card:ℕ):ℝ)≤M)
    (hbad : ∀ p ∈ P, bad p → z p ≤ U)
    (hgood : ∀ p ∈ P, ¬bad p → z p ≤ U*δ) :
    (∑ p ∈ P, z p) ≤ U*(X*δ+(a:ℝ)*M) := by
  have hm : ∀ p ∈ P.filter bad, p % a ∈ Finset.range a :=
    fun p _ => Finset.mem_range.mpr (Nat.mod_lt p ha)
  have hcard : ((P.filter bad).card:ℝ) ≤ (a:ℝ)*M := by
    calc
      _ = ∑ j ∈ Finset.range a, ((((P.filter bad).filter (fun p => p % a=j)).card:ℕ):ℝ) := by
        have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
        simpa using he.symm
      _ ≤ ∑ _j ∈ Finset.range a, M := Finset.sum_le_sum (fun j hj => hM j (Finset.mem_range.mp hj))
      _ = _ := by simp
  exact finite_good_bad P bad z X ((a:ℝ)*M) U δ hU hδ hP hcard hbad hgood

/-- Expand the fixed-(r,a,c) bounds, apply the two distinct lcm sums,
and restore the outer conductor count. All constants remain explicit. -/
theorem typeI_sum_aggregate (P : Finset ℕ) (W : ℕ) (X δ T C : ℝ)
    (hX : 0≤X) (hδ : 0≤δ) (hT : 0≤T) (hC : 0≤C) (hP : (P.card:ℝ)≤X)
    (cost : ℕ → ℕ → ℕ → ℝ)
    (hcost : ∀ r∈P, ∀ a∈Finset.Icc 1 W, ∀ c∈Finset.Icc 1 W,
      cost r a c ≤ C*(X^2*δ*((a.lcm c:ℕ):ℝ)⁻¹ + X*T*(a:ℝ)*((a.lcm c:ℕ):ℝ)^2)) :
    (∑ r∈P, ∑ a∈Finset.Icc 1 W, ∑ c∈Finset.Icc 1 W, cost r a c) ≤
      C*(X^3*δ*(1+Real.log (W:ℝ))^3 + X^2*T*(W:ℝ)^7) := by
  let I := Finset.Icc 1 W
  let f (a c : ℕ) := ((a.lcm c:ℕ):ℝ)⁻¹
  let g (a c : ℕ) := (a:ℝ)*((a.lcm c:ℕ):ℝ)^2
  let F := ∑ a∈I, ∑ c∈I, f a c
  let G := ∑ a∈I, ∑ c∈I, g a c
  let H := C*(X^2*δ*F + X*T*G)
  have hF : F≤(1+Real.log (W:ℝ))^3 := lcm_inverse_sum_log W
  have hG : G≤(W:ℝ)^7 := lcm_bad_coefficient_sum W
  have hH : 0≤H := by
    dsimp [H,F,G,f,g]
    positivity
  have hh (r:ℕ) (hr:r∈P) : (∑ a∈I,∑ c∈I, cost r a c)≤H := by
    calc
      _ ≤ ∑ a∈I,∑ c∈I, C*(X^2*δ*f a c+X*T*g a c) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => ?_
        simpa only [f,g,mul_assoc] using hcost r hr a ha c hc
      _ = _ := by
        simp [H,F,G,Finset.sum_add_distrib,←Finset.mul_sum]
  calc
    _ ≤ ∑ _r∈P, H := Finset.sum_le_sum hh
    _ = (P.card:ℝ)*H := by simp
    _ ≤ X*H := mul_le_mul_of_nonneg_right hP hH
    _ ≤ X*(C*(X^2*δ*(1+Real.log (W:ℝ))^3+X*T*(W:ℝ)^7)) := by
      dsimp only [H]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity))
          (mul_le_mul_of_nonneg_left hG (by positivity))) hC) hX
    _ = _ := by ring

end
end CubicDiagonalReduction


end BundleSourceTypeIAggregate

section BundleSourceCubicHighMoment
open Finset
namespace CubicHighMoment

private theorem norm_sum_sq_le {ι : Type*} (T : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ T, f i‖^2 ≤ (T.card : ℝ) * ∑ i ∈ T, ‖f i‖^2 := by
  calc
    _ ≤ (∑ i ∈ T, ‖f i‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T f) _
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- L² energy of coefficients grouped by any finite map, bounded by the
maximum multiplicity of that map on the actual support. -/
theorem fiber_energy {ι κ : Type*} [DecidableEq κ] (T : Finset ι) (M : Finset κ)
    (f : ι → κ) (w : ι → ℂ) (D : ℝ)
    (hm : ∀ i ∈ T, f i ∈ M)
    (hD : ∀ j ∈ M, (((T.filter fun i => f i = j).card : ℕ) : ℝ) ≤ D) :
    ∑ j ∈ M, ‖∑ i ∈ T.filter (fun i => f i = j), w i‖^2 ≤
      D * ∑ i ∈ T, ‖w i‖^2 := by
  classical
  calc
    _ ≤ ∑ j ∈ M, D * ∑ i ∈ T.filter (fun i => f i = j), ‖w i‖^2 := by
      apply sum_le_sum
      intro j hj
      exact (norm_sum_sq_le _ w).trans (mul_le_mul_of_nonneg_right (hD j hj) (by positivity))
    _ = _ := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hm]

/-- The concrete fixed-interval high moment. Inputs are the linear sieve
estimate and the actual product-fibre counting bound. No individual short
character-sum estimate is assumed. -/
theorem power_moment {ρ : Type*} (P : Finset ρ) (I M : Finset ℕ)
    (k : ℕ) (w : ℕ → ℂ) (χ : ρ → ℕ →* ℂ)
    (C D : ℝ) (hC : 0 ≤ C)
    (hM : ∀ t ∈ Fintype.piFinset (fun _ : Fin k => I), (∏ j, t j) ∈ M)
    (hD : ∀ m ∈ M, ((((Fintype.piFinset (fun _ : Fin k => I)).filter
      (fun t => (∏ j, t j) = m)).card : ℕ) : ℝ) ≤ D)
    (hLin : ∀ b : ℕ → ℂ,
      ∑ p ∈ P, ‖∑ m ∈ M, b m * χ p m‖^2 ≤ C * ∑ m ∈ M, ‖b m‖^2) :
    ∑ p ∈ P, ‖∑ n ∈ I, w n * χ p n‖^(2*k) ≤
      C * (D * (∑ n ∈ I, ‖w n‖^2)^k) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin k => I)
  let f (t : Fin k → ℕ) : ℕ := ∏ j, t j
  let W (t : Fin k → ℕ) : ℂ := ∏ j, w (t j)
  let b (m : ℕ) : ℂ := ∑ t ∈ T.filter (fun t => f t = m), W t
  have hpow (p : ρ) : (∑ n ∈ I, w n * χ p n)^k = ∑ m ∈ M, b m * χ p m := by
    rw [sum_pow']
    calc
      _ = ∑ t ∈ T, W t * χ p (f t) := by
        apply sum_congr rfl
        intro t ht
        simp [W, f, prod_mul_distrib, map_prod]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hM (fun t => W t * χ p (f t))]
        apply sum_congr rfl
        intro m hm
        rw [show b m = ∑ t ∈ T.filter (fun t => f t = m), W t from rfl, sum_mul]
        apply sum_congr rfl
        intro t ht
        have hh : f t = m := (mem_filter.mp ht).2
        rw [hh]
  have hmass : ∑ t ∈ T, ‖W t‖^2 = (∑ n ∈ I, ‖w n‖^2)^k := by
    rw [sum_pow']
    apply sum_congr rfl
    intro t ht
    simp [W, norm_prod, prod_pow]
  calc
    _ = ∑ p ∈ P, ‖∑ m ∈ M, b m * χ p m‖^2 := by
      apply sum_congr rfl
      intro p hp
      rw [← hpow, norm_pow, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := hLin b
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← hmass]
      exact fiber_energy T M f W D hM hD

/-- Every coordinate of a tuple of positive product m divides m. This reduces
the multiplicity hypothesis above to the ordinary divisor-count bound,
including k=0. -/
theorem product_fiber_le (I : Finset ℕ) (k m : ℕ) (hm : m ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin k => I)).filter
       (fun t => (∏ j, t j) = m)).card ≤ m.divisors.card ^ k := by
  classical
  rw [← Fintype.card_piFinset_const m.divisors k]
  apply card_le_card
  intro t ht
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hm⟩
  rw [← (mem_filter.mp ht).2]
  exact dvd_prod_of_mem t (mem_univ j)

/-- Count the rows exceeding a fixed threshold, without a p-dependent loss. -/
theorem bad_rows_mass {ρ : Type*} (P : Finset ρ) (z : ρ → ℝ) (T : ℝ)
    (k : ℕ) (hT : 0 ≤ T) (hz : ∀ p ∈ P, 0 ≤ z p) :
    (((P.filter fun p => T < z p).card : ℕ) : ℝ) * T^k ≤
      ∑ p ∈ P, (z p)^k := by
  classical
  calc
    _ = ∑ _p ∈ P.filter (fun p => T < z p), T^k := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => T < z p), (z p)^k := by
      apply sum_le_sum
      intro p hp
      exact pow_le_pow_left₀ hT (mem_filter.mp hp).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => pow_nonneg (hz i hi) _)

end CubicHighMoment


end BundleSourceCubicHighMoment

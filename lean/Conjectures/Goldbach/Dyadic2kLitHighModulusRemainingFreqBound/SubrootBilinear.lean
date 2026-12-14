import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017

open Finset Filter ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical

namespace Goldbach.Dyadic2k.HighModulus.RemFreq
noncomputable section

def subrootPowB1 : ℕ := 7 + 2 * (2 ^ 7 - 1)
def subrootPowB2 : ℕ := 14 + 2 * (2 ^ 14 - 1)
def subrootPowA2 : ℕ := 8 + 2 * (2 ^ 8 - 1)
def subrootPowTau (J : ℕ) : ℕ := 2 * (2 * 2 ^ J)
def subrootPowTau2J (J : ℕ) : ℕ := 2 * (2 ^ (2 * J * 2) - 1)
def subrootPowR2 (J : ℕ) : ℕ := 4 + 2 * subrootPowA2 + subrootPowTau2J J

theorem sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => hf _) _

theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x.gcd a, x / x.gcd a)) ?_ ?_
  · intro x hx
    have hxd : x ∣ a * b := Nat.dvd_of_mem_divisors hx
    have hgpos : 0 < x.gcd a := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero ha)
    have hga : x.gcd a ∣ a := Nat.gcd_dvd_right x a
    have hgx : x.gcd a ∣ x := Nat.gcd_dvd_left x a
    have hq : x / x.gcd a ∣ b := by
      have h1 : x.gcd a * (x / x.gcd a) ∣ x.gcd a * ((a / x.gcd a) * b) := by
        rw [Nat.mul_div_cancel' hgx, ← Nat.mul_assoc, Nat.mul_div_cancel' hga]
        exact hxd
      have h2 : x / x.gcd a ∣ (a / x.gcd a) * b := (Nat.mul_dvd_mul_iff_left hgpos).mp h1
      have hcop : (x / x.gcd a).Coprime (a / x.gcd a) := Nat.coprime_div_gcd_div_gcd hgpos
      exact hcop.dvd_of_dvd_mul_left h2
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩, Nat.mem_divisors.mpr ⟨hq, hb⟩⟩
  · intro x _ y _ hxy
    have hx1 : x.gcd a = y.gcd a := congrArg Prod.fst hxy
    have hx2 : x / x.gcd a = y / y.gcd a := congrArg Prod.snd hxy
    calc
      x = x.gcd a * (x / x.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x a)).symm
      _ = y.gcd a * (y / y.gcd a) := by rw [hx2, hx1]
      _ = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y a)

theorem sum_divisorPower_le {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ u ∈ Ioc 0 X, (u.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

theorem sum_divisorPower_div_totient_le {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ q ∈ Ioc 0 X, (q.divisors.card : ℝ) ^ J / (q.totient : ℝ)) ≤ (1 + Real.log X) ^ (2 * 2 ^ J) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ ∑ q ∈ Ioc 0 X, (fouvryTau (2 ^ J) q : ℝ) / (q.totient : ℝ) := by
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp hq).1.ne'
    _ ≤ _ := by simpa only [Nat.floor_natCast] using sum_fouvryTau_div_totient_le_real (2 ^ J) hX'

theorem one_add_log_le_sq {H X : ℕ} (hX : 0 < X) (hXH : X ≤ H) (hL : 2 ≤ Real.log H) :
    1 + Real.log X ≤ (Real.log H) ^ 2 := by
  have hle : Real.log X ≤ Real.log H := Real.log_le_log (by positivity) (by exact_mod_cast hXH)
  nlinarith

theorem bilinear_changeLevel_dvd {d r : ℕ} (hd : 0 < d) (hdiv : d ∣ r)
    (χ : DirichletCharacter ℂ d) (I J : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ m ∈ I, ∑ n ∈ J, f m * g n * χ.changeLevel hdiv ((m * n : ℕ) : ZMod r)) =
      coprimeCharacterMoment χ (r / d) I f * coprimeCharacterMoment χ (r / d) J g := by
  rcases hdiv with ⟨j, rfl⟩
  rw [Nat.mul_div_cancel_left j hd]
  exact bilinear_changeLevel_moment χ I J f g

theorem hbKernel_eq_nonprincipal_sum {H r : ℕ} [NeZero r] (hcop : H.Coprime r) (x : ℕ) :
    (hbKernel H r x : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) * χ (x : ZMod r) := by
  have ha : IsUnit (H : ZMod r) := (ZMod.isUnit_iff_coprime H r).mpr hcop
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [nonprincipal_character_sum ha (x : ZMod r)]
  have hmod : ((H : ZMod r) = (x : ZMod r)) ↔ (x % r = H % r) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  have hunit : IsUnit (x : ZMod r) ↔ x.Coprime r := ZMod.isUnit_iff_coprime x r
  unfold hbKernel
  simp only [hmod, hunit]
  split_ifs <;> push_cast <;> field_simp [hφ] <;> ring

theorem r4Rect_character_bound {H M N r : ℕ} (hr : 0 < r) (hcop : H.Coprime r)
    (B A : ℕ → ℝ) :
    |r4Rect H M N B A r| ≤
      (r.totient : ℝ)⁻¹ *
        ∑ d ∈ r.divisors.filter (fun d => 1 < d),
          if hd : 0 < d then
            let : NeZero d := ⟨hd.ne'⟩
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
              ‖coprimeCharacterMoment χ (r / d) (Ioc M (2 * M)) (fun m => if Odd m then (B m : ℂ) else 0)‖ *
              ‖coprimeCharacterMoment χ (r / d) (Ioc N (2 * N)) (fun n => (A n : ℂ))‖
          else 0 := by
  let : NeZero r := ⟨hr.ne'⟩
  let I_M := Ioc M (2 * M)
  let I_N := Ioc N (2 * N)
  let B_odd : ℕ → ℂ := fun m => if Odd m then (B m : ℂ) else 0
  let A_c : ℕ → ℂ := fun n => (A n : ℂ)
  have hcast : (r4Rect H M N B A r : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) *
            ∑ m ∈ I_M, ∑ n ∈ I_N, B_odd m * A_c n * χ ((m * n : ℕ) : ZMod r) := by
    unfold r4Rect
    rw [Finset.sum_filter]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero]
    simp only [hbKernel_eq_nonprincipal_sum hcop]
    have h1 : ∀ m ∈ I_M,
        (∑ n ∈ I_N, (if Odd m then (B m : ℂ) * A_c n *
          ((r.totient : ℂ)⁻¹ * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r => 1 < χ.conductor),
            χ ((H : ZMod r)⁻¹) * χ ((m * n : ℕ) : ZMod r)) else 0)) =
        ((r.totient : ℂ)⁻¹) *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r => 1 < χ.conductor),
            χ ((H : ZMod r)⁻¹) * ∑ n ∈ I_N, B_odd m * A_c n * χ ((m * n : ℕ) : ZMod r) := by
      intro m _
      by_cases ho : Odd m
      · simp only [B_odd, ite_eq_left ho, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        exact Finset.sum_congr rfl fun n _ => by ring
      · simp [B_odd, ite_eq_right ho]
    have h2 : (∑ m ∈ I_M, (if Odd m then
        ∑ n ∈ I_N, (B m : ℂ) * A_c n *
          ((r.totient : ℂ)⁻¹ * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r => 1 < χ.conductor),
            χ ((H : ZMod r)⁻¹) * χ ((m * n : ℕ) : ZMod r)) else 0)) =
        ∑ m ∈ I_M, ∑ n ∈ I_N, (if Odd m then (B m : ℂ) * A_c n *
          ((r.totient : ℂ)⁻¹ * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r => 1 < χ.conductor),
            χ ((H : ZMod r)⁻¹) * χ ((m * n : ℕ) : ZMod r)) else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [h2, Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum]
  let F : DirichletCharacter ℂ r → ℂ := fun χ =>
    if 1 < χ.conductor then
      χ ((H : ZMod r)⁻¹) * ∑ m ∈ I_M, ∑ n ∈ I_N, B_odd m * A_c n * χ ((m * n : ℕ) : ZMod r)
    else 0
  have hsum : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
      χ ((H : ZMod r)⁻¹) * ∑ m ∈ I_M, ∑ n ∈ I_N, B_odd m * A_c n * χ ((m * n : ℕ) : ZMod r)) =
      ∑ χ : DirichletCharacter ℂ r, F χ := by
    rw [Finset.sum_filter]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hsum, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Fintype.sum_equiv (primitiveConductorEquiv r) (fun x => F (primitiveConductorEquiv r x)) F
    (fun _ => rfl), Fintype.sum_sigma]
  have hsub : (∑ d : {d : ℕ // d ∈ r.divisors},
      ∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}, F (primitiveConductorEquiv r ⟨d, χ⟩)) =
      ∑ d ∈ r.divisors.attach,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d.1)).filter DirichletCharacter.IsPrimitive,
          if 1 < d.1 then
            (χ.changeLevel (Nat.dvd_of_mem_divisors d.2)) ((H : ZMod r)⁻¹) *
              (coprimeCharacterMoment χ (r / d.1) I_M B_odd *
               coprimeCharacterMoment χ (r / d.1) I_N A_c)
          else 0 := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdpos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    let Gχ : DirichletCharacter ℂ d.1 → ℂ := fun χ =>
      if 1 < d.1 then
        (χ.changeLevel (Nat.dvd_of_mem_divisors d.2)) ((H : ZMod r)⁻¹) *
          (coprimeCharacterMoment χ (r / d.1) I_M B_odd *
           coprimeCharacterMoment χ (r / d.1) I_N A_c)
      else 0
    have hcongr : (∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive},
        F (primitiveConductorEquiv r ⟨d, χ⟩)) =
        ∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}, Gχ χ.1 := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      dsimp only [F, Gχ]
      rw [primitiveConductorEquiv_conductor, primitiveConductorEquiv_apply]
      split_ifs with hd1
      · rw [bilinear_changeLevel_dvd hdpos (Nat.dvd_of_mem_divisors d.2) χ.1 I_M I_N B_odd A_c]
      · rfl
    rw [hcongr]
    exact (Finset.sum_subtype (univ.filter DirichletCharacter.IsPrimitive) (by intro _; simp) Gχ).symm
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ r.divisors.attach,
          if 1 < d.1 then
            if hd : 0 < d.1 then
              let : NeZero d.1 := ⟨hd.ne'⟩
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d.1)).filter DirichletCharacter.IsPrimitive,
                ‖coprimeCharacterMoment χ (r / d.1) I_M B_odd‖ *
                ‖coprimeCharacterMoment χ (r / d.1) I_N A_c‖
            else 0
          else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hdpos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
        by_cases hd1 : 1 < d.1
        · simp only [ite_eq_left hd1, dite_eq_left hdpos]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
          rw [norm_mul, norm_mul]
          exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)
        · simp only [ite_eq_right hd1, sum_const_zero, norm_zero, le_rfl]
    _ = ∑ d ∈ r.divisors, if 1 < d then
          if hd : 0 < d then
            let : NeZero d := ⟨hd.ne'⟩
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
              ‖coprimeCharacterMoment χ (r / d) I_M B_odd‖ *
              ‖coprimeCharacterMoment χ (r / d) I_N A_c‖
          else 0
        else 0 := Finset.sum_attach r.divisors (fun d =>
          if 1 < d then
            if hd : 0 < d then
              let : NeZero d := ⟨hd.ne'⟩
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
                ‖coprimeCharacterMoment χ (r / d) I_M B_odd‖ *
                ‖coprimeCharacterMoment χ (r / d) I_N A_c‖
            else 0
          else 0)
    _ = _ := by rw [Finset.sum_filter]

theorem coprimeCharacterMoment_eq_masked {d : ℕ} (χ : DirichletCharacter ℂ d)
    (b : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) :
    coprimeCharacterMoment χ b I a = ∑ n ∈ I, hbMasked b a n * χ (n : ZMod d) := by
  unfold coprimeCharacterMoment hbMasked
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem ablPrimitiveVarianceTerm_le_hbClassVar {d : ℕ} (hd : 1 < d)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    ablPrimitiveVarianceTerm d I a ≤ hbClassVar d I a := by
  have hd0 : 0 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  unfold hbClassVar
  rw [dite_eq_left hd0, abl_classVariance_eq_sum_induced]
  have hmem : d ∈ d.divisors.filter (fun e => 1 < e) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors_self d hd0.ne', hd⟩
  have hterm : ablPrimitiveVarianceTerm d I a = ablPrimitiveInducedVarianceTerm d (d / d) I a := by
    rw [Nat.div_self hd0]
    unfold ablPrimitiveVarianceTerm ablPrimitiveInducedVarianceTerm
    rw [dite_eq_left hd0, dite_eq_left hd0, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    congr 2
    unfold coprimeCharacterMoment
    have hfilt : I.filter (fun n => n.Coprime 1) = I := by
      ext n; simp
    rw [hfilt]
  rw [hterm]
  exact Finset.single_le_sum (f := fun e => ablPrimitiveInducedVarianceTerm e (d / e) I a)
    (fun e _ => by unfold ablPrimitiveInducedVarianceTerm; split <;> positivity) hmem

theorem cs_primitive_sum (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d)
    (w : ℕ → ℝ) (hw : ∀ d ∈ S, 0 ≤ w d)
    (b : ℕ) (I_M I_N : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ d ∈ S, w d / (d.totient : ℝ) *
      if hd : 0 < d then
        let : NeZero d := ⟨hd.ne'⟩
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖coprimeCharacterMoment χ b I_M f‖ * ‖coprimeCharacterMoment χ b I_N g‖
      else 0) ≤
    Real.sqrt (∑ d ∈ S, ablPrimitiveVarianceTerm d I_M (hbMasked b f)) *
    Real.sqrt (∑ d ∈ S, w d ^ 2 * ablPrimitiveVarianceTerm d I_N (hbMasked b g)) := by
  have hstep : ∀ d ∈ S,
      (w d / (d.totient : ℝ) *
        if hd : 0 < d then
          let : NeZero d := ⟨hd.ne'⟩
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            ‖coprimeCharacterMoment χ b I_M f‖ * ‖coprimeCharacterMoment χ b I_N g‖
        else 0) ≤
      Real.sqrt (ablPrimitiveVarianceTerm d I_M (hbMasked b f)) *
      Real.sqrt (w d ^ 2 * ablPrimitiveVarianceTerm d I_N (hbMasked b g)) := by
    intro d hd
    have hd0 := hS d hd
    let : NeZero d := ⟨hd0.ne'⟩
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
    rw [dite_eq_left hd0]
    let P := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun χ => ‖coprimeCharacterMoment χ b I_M f‖)
      (fun χ => ‖coprimeCharacterMoment χ b I_N g‖)
    have hcs' : (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_M f‖ * ‖coprimeCharacterMoment χ b I_N g‖) ≤
        Real.sqrt (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_M f‖ ^ 2) *
        Real.sqrt (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_N g‖ ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hM : ablPrimitiveVarianceTerm d I_M (hbMasked b f) =
        (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_M f‖ ^ 2) / (d.totient : ℝ) := by
      unfold ablPrimitiveVarianceTerm
      rw [dite_eq_left hd0]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [coprimeCharacterMoment_eq_masked]
    have hN : ablPrimitiveVarianceTerm d I_N (hbMasked b g) =
        (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_N g‖ ^ 2) / (d.totient : ℝ) := by
      unfold ablPrimitiveVarianceTerm
      rw [dite_eq_left hd0]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [coprimeCharacterMoment_eq_masked]
    rw [hM, hN, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw d hd),
      Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
    have hsqφ : Real.sqrt (d.totient : ℝ) * Real.sqrt (d.totient : ℝ) = (d.totient : ℝ) :=
      Real.mul_self_sqrt hφ.le
    calc
      w d / (d.totient : ℝ) * ∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_M f‖ * ‖coprimeCharacterMoment χ b I_N g‖
        ≤ w d / (d.totient : ℝ) *
            (Real.sqrt (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_M f‖ ^ 2) *
             Real.sqrt (∑ χ ∈ P, ‖coprimeCharacterMoment χ b I_N g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs' (div_nonneg (hw d hd) hφ.le)
      _ = _ := by
        have hsqpos : (0 : ℝ) < Real.sqrt (d.totient : ℝ) := Real.sqrt_pos.mpr hφ
        field_simp [hφ.ne', hsqpos.ne']
        rw [Real.sq_sqrt hφ.le]
        ring
  refine (Finset.sum_le_sum hstep).trans ?_
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun d => Real.sqrt (ablPrimitiveVarianceTerm d I_M (hbMasked b f)))
    (fun d => Real.sqrt (w d ^ 2 * ablPrimitiveVarianceTerm d I_N (hbMasked b g)))
  have h1 : (∑ d ∈ S, Real.sqrt (ablPrimitiveVarianceTerm d I_M (hbMasked b f)) ^ 2) =
      ∑ d ∈ S, ablPrimitiveVarianceTerm d I_M (hbMasked b f) :=
    Finset.sum_congr rfl fun d _ => Real.sq_sqrt (ablPrimitiveVarianceTerm_nonneg d _ _)
  have h2 : (∑ d ∈ S, Real.sqrt (w d ^ 2 * ablPrimitiveVarianceTerm d I_N (hbMasked b g)) ^ 2) =
      ∑ d ∈ S, w d ^ 2 * ablPrimitiveVarianceTerm d I_N (hbMasked b g) :=
    Finset.sum_congr rfl fun d _ =>
      Real.sq_sqrt (mul_nonneg (sq_nonneg _) (ablPrimitiveVarianceTerm_nonneg d _ _))
  rw [h1, h2] at hcs2
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => ablPrimitiveVarianceTerm_nonneg _ _ _)]
  exact Real.le_sqrt_of_sq_le hcs2

theorem dyadic_cover_Ioc {A B k : ℕ} (_hA : 0 < A) (hBk : B ≤ A * 2 ^ k)
    (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    (∑ d ∈ Ioc A B, F d) ≤
      ∑ ℓ ∈ range k, ∑ d ∈ (Ioc (A * 2 ^ ℓ) (min B (A * 2 ^ (ℓ + 1)))), F d := by
  have hsub : Ioc A B ⊆ (range k).biUnion (fun ℓ => Ioc (A * 2 ^ ℓ) (min B (A * 2 ^ (ℓ + 1)))) := by
    intro d hd
    obtain ⟨hdA, hdB⟩ := mem_Ioc.mp hd
    have hfin : ∃ m, d ≤ A * 2 ^ m := ⟨k, hdB.trans hBk⟩
    let m := Nat.find hfin
    have hm : d ≤ A * 2 ^ m := Nat.find_spec hfin
    have hmpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      simp at hm
      omega
    have hℓ1 : A * 2 ^ (m - 1) < d := by
      have hlt := Nat.find_min hfin (show m - 1 < m by omega)
      omega
    have hℓ2 : d ≤ A * 2 ^ (m - 1 + 1) := by rwa [Nat.sub_add_cancel hmpos]
    have hℓk : m - 1 < k := by
      by_contra hge
      have h1 : A * 2 ^ k ≤ A * 2 ^ (m - 1) :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    exact mem_biUnion.mpr ⟨m - 1, mem_range.mpr hℓk, mem_Ioc.mpr ⟨hℓ1, le_min hdB hℓ2⟩⟩
  have hbi : ∀ t : Finset ℕ, (∑ d ∈ t.biUnion (fun ℓ => Ioc (A * 2 ^ ℓ) (min B (A * 2 ^ (ℓ + 1)))), F d) ≤
      ∑ ℓ ∈ t, ∑ d ∈ Ioc (A * 2 ^ ℓ) (min B (A * 2 ^ (ℓ + 1))), F d := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_nonneg hF).trans (add_le_add_right ih _)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)).trans (hbi (range k))

theorem reindex_cond_range {S : Finset ℕ} {T A B : ℕ}
    (hS : ∀ r ∈ S, 0 < r ∧ r ≤ T) (G : ℕ → ℕ → ℝ) (hG : ∀ d b, 0 ≤ G d b) :
    (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => A < d ∧ d ≤ B), G d (r / d)) ≤
      ∑ b ∈ Ioc 0 T, ∑ d ∈ (Ioc A (min B T)).filter (fun d => d * b ∈ S), G d b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let src := S.sigma fun r => r.divisors.filter (fun d => A < d ∧ d ≤ B)
  let tgt := (Ioc 0 T).sigma fun b => (Ioc A (min B T)).filter (fun d => d * b ∈ S)
  let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
  have hinj : Set.InjOn φ src := by
    rintro ⟨r1, d1⟩ hp1 ⟨r2, d2⟩ hp2 heq
    have hd1 : d1 ∣ r1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp1).2).1
    have hd2 : d2 ∣ r2 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp2).2).1
    have hdeq : d1 = d2 := congrArg Sigma.snd heq
    have hqeq : r1 / d1 = r2 / d2 := congrArg Sigma.fst heq
    have hreq : r1 = r2 := by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hqeq, hdeq]
    cases hreq; cases hdeq; rfl
  have hsub : src.image φ ⊆ tgt := by
    intro q hq
    rcases mem_image.mp hq with ⟨⟨r, d⟩, hp, rfl⟩
    obtain ⟨hr, hd⟩ := mem_sigma.mp hp
    obtain ⟨hdd, hA, hB⟩ := mem_filter.mp hd
    have hr0 := (hS r hr).1
    have hrT := (hS r hr).2
    have hmul : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdd)
    have hb0 : 0 < r / d := by
      by_contra h
      have hz : r / d = 0 := Nat.eq_zero_of_not_pos h
      rw [hz, mul_zero] at hmul
      exact hr0.ne hmul
    have hbT : r / d ≤ T := (Nat.div_le_self r d).trans hrT
    have hdT : d ≤ T := (Nat.le_of_dvd hr0 (Nat.dvd_of_mem_divisors hdd)).trans hrT
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hb0, hbT⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hA, le_min hB hdT⟩, hmul.symm ▸ hr⟩⟩
  have hsum_img : (∑ x ∈ src.image φ, G x.2 x.1) = ∑ x ∈ src, G x.2 (x.1 / x.2) :=
    Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ => G x.2 x.1) hinj
  rw [← hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hG _ _)

theorem physical_l1_B {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hL : 2 ≤ Real.log H) :
    (∑ m ∈ Ioc M (2 * M), ‖if Odd m then (B m : ℂ) else 0‖) ≤
      2 * (M : ℝ) * (Real.log H) ^ subrootPowB1 := by
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have h2MH : 2 * M ≤ H :=
    (Nat.mul_le_mul_left M (show 2 ≤ N by have := hp.short; omega)).trans hp.upper |> fun h => by
      simpa only [Nat.mul_comm] using h
  have hlog : 1 + Real.log (2 * M : ℕ) ≤ (Real.log H) ^ 2 := one_add_log_le_sq (by omega) h2MH hL
  calc
    (∑ m ∈ Ioc M (2 * M), ‖if Odd m then (B m : ℂ) else 0‖)
      ≤ ∑ m ∈ Ioc M (2 * M), (Real.log H * (m.divisors.card : ℝ)) ^ 7 := by
        refine sum_le_sum fun m _ => ?_
        split_ifs
        · simpa only [Complex.norm_real, Real.norm_eq_abs] using hp.longWeight m
        · rw [norm_zero]; positivity
    _ = (Real.log H) ^ 7 * ∑ m ∈ Ioc M (2 * M), (m.divisors.card : ℝ) ^ 7 := by
        simp only [mul_pow, ← Finset.mul_sum]
    _ ≤ (Real.log H) ^ 7 * ∑ m ∈ Ioc 0 (2 * M), (m.divisors.card : ℝ) ^ 7 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le M)) (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (Real.log H) ^ 7 * (((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * M : ℕ)) ^ (2 ^ 7 - 1)) :=
        mul_le_mul_of_nonneg_left (sum_divisorPower_le (by omega) 7) (by positivity)
    _ ≤ (Real.log H) ^ 7 * (((2 * M : ℕ) : ℝ) * ((Real.log H) ^ 2) ^ (2 ^ 7 - 1)) := by
        have hnn : 0 ≤ 1 + Real.log (2 * M : ℕ) := by
          have := Real.log_natCast_nonneg (2 * M); linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * (M : ℝ) * (Real.log H) ^ subrootPowB1 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← pow_mul, subrootPowB1, pow_add]
        ring

theorem physical_l2_B {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hL : 2 ≤ Real.log H) (b : ℕ) :
    (∑ m ∈ Ioc M (2 * M), ‖hbMasked b (fun m => if Odd m then (B m : ℂ) else 0) m‖ ^ 2) ≤
      2 * (M : ℝ) * (Real.log H) ^ subrootPowB2 := by
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have h2MH : 2 * M ≤ H :=
    (Nat.mul_le_mul_left M (show 2 ≤ N by have := hp.short; omega)).trans hp.upper |> fun h => by
      simpa only [Nat.mul_comm] using h
  have hlog : 1 + Real.log (2 * M : ℕ) ≤ (Real.log H) ^ 2 := one_add_log_le_sq (by omega) h2MH hL
  calc
    _ ≤ ∑ m ∈ Ioc M (2 * M), ((Real.log H * (m.divisors.card : ℝ)) ^ 7) ^ 2 := by
        refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        unfold hbMasked
        by_cases hc : m.Coprime b
        · rw [ite_eq_left hc]
          dsimp only
          by_cases ho : Odd m
          · rw [ite_eq_left ho]
            simpa only [Complex.norm_real, Real.norm_eq_abs] using hp.longWeight m
          · rw [ite_eq_right ho, norm_zero]; positivity
        · rw [ite_eq_right hc, norm_zero]; positivity
    _ = (Real.log H) ^ 14 * ∑ m ∈ Ioc M (2 * M), (m.divisors.card : ℝ) ^ 14 := by
        simp only [← pow_mul, mul_pow, ← Finset.mul_sum]
    _ ≤ (Real.log H) ^ 14 * ∑ m ∈ Ioc 0 (2 * M), (m.divisors.card : ℝ) ^ 14 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le M)) (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (Real.log H) ^ 14 * (((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * M : ℕ)) ^ (2 ^ 14 - 1)) :=
        mul_le_mul_of_nonneg_left (sum_divisorPower_le (by omega) 14) (by positivity)
    _ ≤ (Real.log H) ^ 14 * (((2 * M : ℕ) : ℝ) * ((Real.log H) ^ 2) ^ (2 ^ 14 - 1)) := by
        have hnn : 0 ≤ 1 + Real.log (2 * M : ℕ) := by
          have := Real.log_natCast_nonneg (2 * M); linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * (M : ℝ) * (Real.log H) ^ subrootPowB2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← pow_mul, subrootPowB2, pow_add]
        ring

theorem physical_l2_A {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hL : 2 ≤ Real.log H) (b : ℕ) :
    (∑ n ∈ Ioc N (2 * N), ‖hbMasked b (fun n => (A n : ℂ)) n‖ ^ 2) ≤
      2 * (N : ℝ) * (Real.log H) ^ subrootPowA2 := by
  have hN : 0 < N := by have := hp.short; omega
  have h2NH : 2 * N ≤ H :=
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.short; have := hp.order; omega)).trans hp.upper
  have hlog : 1 + Real.log (2 * N : ℕ) ≤ (Real.log H) ^ 2 := one_add_log_le_sq (by omega) h2NH hL
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), ((Real.log H * (n.divisors.card : ℝ)) ^ 4) ^ 2 := by
        refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        unfold hbMasked
        split_ifs
        · simpa only [Complex.norm_real, Real.norm_eq_abs] using hp.shortWeight n
        · rw [norm_zero]; positivity
    _ = (Real.log H) ^ 8 * ∑ n ∈ Ioc N (2 * N), (n.divisors.card : ℝ) ^ 8 := by
        simp only [← pow_mul, mul_pow, ← Finset.mul_sum]
    _ ≤ (Real.log H) ^ 8 * ∑ n ∈ Ioc 0 (2 * N), (n.divisors.card : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le N)) (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (Real.log H) ^ 8 * (((2 * N : ℕ) : ℝ) * (1 + Real.log (2 * N : ℕ)) ^ (2 ^ 8 - 1)) :=
        mul_le_mul_of_nonneg_left (sum_divisorPower_le (by omega) 8) (by positivity)
    _ ≤ (Real.log H) ^ 8 * (((2 * N : ℕ) : ℝ) * ((Real.log H) ^ 2) ^ (2 ^ 8 - 1)) := by
        have hnn : 0 ≤ 1 + Real.log (2 * N : ℕ) := by
          have := Real.log_natCast_nonneg (2 * N); linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * (N : ℝ) * (Real.log H) ^ subrootPowA2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← pow_mul, subrootPowA2, pow_add]
        ring

def subrootTerm (J M N : ℕ) (B Awt : ℕ → ℝ) (d b : ℕ) : ℝ :=
  ((d.divisors.card : ℝ) ^ J / (d.totient : ℝ)) *
  ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
    if hd : 0 < d then
      let : NeZero d := ⟨hd.ne'⟩
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        ‖coprimeCharacterMoment χ b (Ioc M (2 * M)) (fun m => if Odd m then (B m : ℂ) else 0)‖ *
        ‖coprimeCharacterMoment χ b (Ioc N (2 * N)) (fun n => (Awt n : ℂ))‖
    else 0

theorem subrootTerm_nonneg (J M N : ℕ) (B Awt : ℕ → ℝ) (d b : ℕ) :
    0 ≤ subrootTerm J M N B Awt d b := by
  unfold subrootTerm
  split <;> positivity

theorem subroot_range1_bound {H P J M N u K T U : ℕ} {B Awt : ℕ → ℝ} {S : Finset ℕ}
    (hp : R4Physical H P M N B Awt)
    (hsw : R4ShortAt H N u 4 K (fun n => (Awt n : ℂ)))
    (hL : 2 ≤ Real.log H) (hH1 : (1 : ℝ) < H)
    (hTpos : 0 < T) (hTH : T ≤ H) (hUpos : 0 < U) (hUT : U ≤ T)
    (hUreal : (U : ℝ) ≤ (Real.log H) ^ u)
    (hS : ∀ r ∈ S, 0 < r ∧ r ≤ T) :
    (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => 1 < d ∧ d ≤ U), subrootTerm J M N B Awt d (r / d)) ≤
      2 * (H : ℝ) * (Real.log H) ^ (u + 2 * (2 ^ J - 1) + subrootPowTau J + subrootPowB1) /
        (Real.log H) ^ K := by
  have hre := reindex_cond_range (A := 1) (B := U) hS (subrootTerm J M N B Awt) (subrootTerm_nonneg J M N B Awt)
  rw [min_eq_left hUT] at hre
  have hsumB : (∑ b ∈ Ioc 0 T, (b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) ≤
      (Real.log H) ^ subrootPowTau J := by
    have hlog := one_add_log_le_sq hTpos hTH hL
    calc
      _ ≤ (1 + Real.log T) ^ (2 * 2 ^ J) := sum_divisorPower_div_totient_le hTpos J
      _ ≤ ((Real.log H) ^ 2) ^ (2 * 2 ^ J) := pow_le_pow_left₀ (by positivity) hlog _
      _ = (Real.log H) ^ subrootPowTau J := by rw [← pow_mul, subrootPowTau]
  have hinner : ∀ b ∈ Ioc 0 T,
      (∑ d ∈ (Ioc 1 U).filter (fun d => d * b ∈ S), subrootTerm J M N B Awt d b) ≤
      ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
      ((U : ℝ) * (Real.log H) ^ (2 * (2 ^ J - 1))) *
      (2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) *
      ((N : ℝ) / (Real.log H) ^ K) := by
    intro b hb
    have hb0 := (mem_Ioc.mp hb).1
    have hbT := (mem_Ioc.mp hb).2
    have hbH4 : (b : ℝ) ≤ (H : ℝ) ^ (4 : ℕ) :=
      (show (b : ℝ) ≤ H by exact_mod_cast hbT.trans hTH).trans (le_self_pow₀ hH1.le (by decide))
    have hterm : ∀ d ∈ (Ioc 1 U).filter (fun d => d * b ∈ S),
        subrootTerm J M N B Awt d b ≤ (d.divisors.card : ℝ) ^ J *
          (((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
            (2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := mem_Ioc.mp (mem_filter.mp hd).1
      have hd0 : 0 < d := by omega
      let : NeZero d := ⟨hd0.ne'⟩
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
      unfold subrootTerm
      rw [dite_eq_left hd0]
      let Pset := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
      have hPcard : Pset.card ≤ d.totient := by
        refine (card_filter_le _ _).trans ?_
        rw [card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      have hsumχ : (∑ χ ∈ Pset,
          ‖coprimeCharacterMoment χ b (Ioc M (2 * M)) (fun m => if Odd m then (B m : ℂ) else 0)‖ *
          ‖coprimeCharacterMoment χ b (Ioc N (2 * N)) (fun n => (Awt n : ℂ))‖) ≤
          (d.totient : ℝ) * ((2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K)) := by
        calc
          _ ≤ ∑ _χ ∈ Pset, (2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K) := by
            refine sum_le_sum fun χ hχ => ?_
            have hcond : χ.conductor = d := (mem_filter.mp hχ).2
            have hne : χ ≠ 1 := by intro heq; have := χ.eq_one_iff_conductor_eq_one.mp heq; omega
            have hM_triv : ‖coprimeCharacterMoment χ b (Ioc M (2 * M))
                (fun m => if Odd m then (B m : ℂ) else 0)‖ ≤
                2 * (M : ℝ) * (Real.log H) ^ subrootPowB1 := by
              unfold coprimeCharacterMoment
              refine (norm_sum_le _ _).trans ?_
              calc
                _ ≤ ∑ m ∈ (Ioc M (2 * M)).filter (fun m => m.Coprime b),
                    ‖if Odd m then (B m : ℂ) else 0‖ :=
                  sum_le_sum fun m _ => by
                    rw [norm_mul]
                    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
                _ ≤ ∑ m ∈ Ioc M (2 * M), ‖if Odd m then (B m : ℂ) else 0‖ :=
                  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
                _ ≤ _ := physical_l1_B hp hL
            have hN_sw : ‖coprimeCharacterMoment χ b (Ioc N (2 * N)) (fun n => (Awt n : ℂ))‖ ≤
                (N : ℝ) / (Real.log H) ^ K :=
              hsw d χ hne ((show (d : ℝ) ≤ U by exact_mod_cast hdU).trans hUreal) b N (2 * N) hb0 hbH4
            exact mul_le_mul hM_triv hN_sw (norm_nonneg _) (by positivity)
          _ = (Pset.card : ℝ) * ((2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K)) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hPcard) (by positivity)
      calc
        _ ≤ ((d.divisors.card : ℝ) ^ J / (d.totient : ℝ)) *
            ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
            ((d.totient : ℝ) * ((2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K))) :=
          mul_le_mul_of_nonneg_left hsumχ (by positivity)
        _ = _ := by field_simp [hφ.ne']
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have htauU : (∑ d ∈ (Ioc 1 U).filter (fun d => d * b ∈ S), (d.divisors.card : ℝ) ^ J) ≤
        (U : ℝ) * (Real.log H) ^ (2 * (2 ^ J - 1)) := by
      have hlogU := one_add_log_le_sq hUpos (hUT.trans hTH) hL
      calc
        _ ≤ ∑ d ∈ Ioc 0 U, (d.divisors.card : ℝ) ^ J :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Ioc_subset_Ioc_left (by decide)))
            (fun _ _ _ => by positivity)
        _ ≤ (U : ℝ) * (1 + Real.log U) ^ (2 ^ J - 1) := sum_divisorPower_le hUpos J
        _ ≤ (U : ℝ) * ((Real.log H) ^ 2) ^ (2 ^ J - 1) := by gcongr
        _ = (U : ℝ) * (Real.log H) ^ (2 * (2 ^ J - 1)) := by rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_right htauU (by positivity)).trans_eq ?_
    ring
  refine (hre.trans (sum_le_sum hinner)).trans ?_
  simp only [← Finset.sum_mul]
  have hMN : (M : ℝ) * N ≤ H := by exact_mod_cast hp.upper
  calc
    (∑ b ∈ Ioc 0 T, (b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
      ((U : ℝ) * (Real.log H) ^ (2 * (2 ^ J - 1))) *
      (2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K)
      ≤ (Real.log H) ^ subrootPowTau J *
        ((Real.log H) ^ u * (Real.log H) ^ (2 * (2 ^ J - 1))) *
        (2 * (M : ℝ) * (Real.log H) ^ subrootPowB1) * ((N : ℝ) / (Real.log H) ^ K) := by gcongr
    _ = 2 * ((M : ℝ) * N) *
        (Real.log H) ^ (u + 2 * (2 ^ J - 1) + subrootPowTau J + subrootPowB1) /
        (Real.log H) ^ K := by
        simp only [pow_add]; ring
    _ ≤ _ := by gcongr

theorem subroot_range2_block {H P J M N u0 K U V b D0 : ℕ} {B Awt : ℕ → ℝ} {Sd : Finset ℕ}
    (hp : R4Physical H P M N B Awt)
    (hsw : R4ShortAt H N (2 * u0) 4 K (fun n => (Awt n : ℂ)))
    (hL : 2 ≤ Real.log H)
    (hHpos : (0 : ℝ) < H) (hUpos : 0 < U) (hb0 : 0 < b) (hD0pos : 0 < D0)
    (hUD0 : U ≤ D0) (hD0V : D0 ≤ V) (h2VH : 2 * V ≤ H) (hbH : b ≤ H)
    (hUreal : (U : ℝ) ≤ (Real.log H) ^ (2 * u0))
    (hUlow : (Real.log H) ^ (2 * u0) / 2 ≤ U)
    (hUK : 2 * u0 ≤ K)
    (hD0sqM : (2 * (D0 : ℝ)) ^ 2 ≤ M)
    (hD0UN : 4 * (D0 : ℝ) * U ≤ N)
    (hSd_range : ∀ d ∈ Sd, D0 ≤ d ∧ d ≤ 2 * D0)
    (hSd_gt1 : ∀ d ∈ Sd, 1 < d) :
    (∑ d ∈ Sd, subrootTerm J M N B Awt d b) ≤
      ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
      (2000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J) / (Real.log H) ^ u0) := by
  let I_M := Ioc M (2 * M)
  let I_N := Ioc N (2 * N)
  let B_odd : ℕ → ℂ := fun m => if Odd m then (B m : ℂ) else 0
  let A_c : ℕ → ℂ := fun n => (Awt n : ℂ)
  have h2D0H : 2 * D0 ≤ H := (Nat.mul_le_mul_left 2 hD0V).trans h2VH
  have hlog2D0 : 1 + Real.log (2 * D0 : ℕ) ≤ (Real.log H) ^ 2 :=
    one_add_log_le_sq (by omega) h2D0H hL
  have hL1 : 1 ≤ Real.log H := by linarith
  have hfactor : (∑ d ∈ Sd, subrootTerm J M N B Awt d b) =
      ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
      ∑ d ∈ Sd, ((d.divisors.card : ℝ) ^ J / (d.totient : ℝ)) *
        if hd : 0 < d then
          let : NeZero d := ⟨hd.ne'⟩
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            ‖coprimeCharacterMoment χ b I_M B_odd‖ * ‖coprimeCharacterMoment χ b I_N A_c‖
        else 0 := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun d _ => by unfold subrootTerm; ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (cs_primitive_sum Sd (fun d hd => lt_trans zero_lt_one (hSd_gt1 d hd))
    (fun d => (d.divisors.card : ℝ) ^ J) (fun _ _ => by positivity) b I_M I_N B_odd A_c).trans ?_
  have hpi : 1 + (2 * Real.pi) ^ 2 ≤ 45 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have hLHS : (∑ d ∈ Sd, ablPrimitiveVarianceTerm d I_M (hbMasked b B_odd)) ≤
      400 * (M : ℝ) ^ 2 / U * (Real.log H) ^ subrootPowB2 := by
    have hMpos : 0 < M := by have := hp.short; have := hp.order; omega
    have hs := abl_sum_primitiveVarianceTerm_le hD0pos (Nat.mul_pos (by decide) hD0pos) Sd
      hSd_range (show (0 : ℝ) < 2 * M by positivity) I_M (hbMasked b B_odd)
      (fun m hm => by exact_mod_cast (mem_Ioc.mp hm).2)
    have hfac : 2 * (((2 * D0 : ℕ) : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (M : ℝ))) / (D0 : ℝ) ≤
        200 * (M : ℝ) / U := by
      have hnum : 2 * (((2 * D0 : ℕ) : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (M : ℝ))) ≤ 200 * (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith [hD0sqM, hpi]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hUpos) (by exact_mod_cast hUD0))
    refine hs.trans ((mul_le_mul hfac (physical_l2_B hp hL b)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hRHS_sq : (∑ d ∈ Sd, ((d.divisors.card : ℝ) ^ J) ^ 2 *
      ablPrimitiveVarianceTerm d I_N (hbMasked b A_c)) ^ 2 ≤
      4812 * ((N : ℝ) ^ 4 / U) * (Real.log H) ^ subrootPowR2 J := by
    have hle_var : (∑ d ∈ Sd, ((d.divisors.card : ℝ) ^ J) ^ 2 *
        ablPrimitiveVarianceTerm d I_N (hbMasked b A_c)) ≤
        ∑ d ∈ Sd, (d.divisors.card : ℝ) ^ (2 * J) * hbClassVar d I_N (hbMasked b A_c) := by
      refine sum_le_sum fun d hd => ?_
      rw [← pow_mul, Nat.mul_comm J 2]
      exact mul_le_mul_of_nonneg_left (ablPrimitiveVarianceTerm_le_hbClassVar (hSd_gt1 d hd) _ _)
        (by positivity)
    have hhm : ((2 * D0 * b : ℕ) : ℝ) ≤ (H : ℝ) ^ (4 : ℕ) := by
      have h1 : 2 * D0 * b ≤ H * H := Nat.mul_le_mul h2D0H hbH
      have h2 : H * H ≤ H ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by exact_mod_cast hHpos) (by decide)
      exact_mod_cast h1.trans h2
    have hNpos : 0 < N := by have := hp.short; omega
    have hwv := hsw.weighted_variance hD0pos (by decide : 0 < 2) hUpos hUreal hb0 hhm Sd
      hSd_range N (2 * N) (by omega) (2 * J)
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ablPrimitiveVarianceTerm_nonneg _ _ _))
      hle_var 2).trans (hwv.trans ?_)
    have hEA := physical_l2_A hp hL b
    have hsieve : hbSieveCost D0 2 U (2 * N : ℕ) ≤ 200 * (N : ℝ) / U := by
      unfold hbSieveCost
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h4D0 : (2 : ℝ) ^ 2 * D0 ≤ (N : ℝ) / U := by
        rw [le_div_iff₀ (by exact_mod_cast hUpos)]; nlinarith only [hD0UN]
      have h2nd : (1 + (2 * Real.pi) ^ 2) * (2 * (N : ℝ)) / U ≤ 90 * ((N : ℝ) / U) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith only [hpi, Nat.cast_nonneg (α := ℝ) N]) (Nat.cast_nonneg U)
      have hNU : 0 ≤ (N : ℝ) / U := by positivity
      calc
        2 * ((2 : ℝ) ^ 2 * D0 + (1 + (2 * Real.pi) ^ 2) * (2 * (N : ℝ)) / U)
          ≤ 2 * ((N : ℝ) / U + 90 * ((N : ℝ) / U)) := by linarith only [h4D0, h2nd]
        _ ≤ 200 * (N : ℝ) / U := by rw [mul_div_assoc]; linarith only [hNU]
    have hUZ : (U : ℝ) * ((N : ℝ) / (Real.log H) ^ K) ^ 2 ≤ (N : ℝ) ^ 2 / U := by
      have hUK' : (U : ℝ) ≤ (Real.log H) ^ K := hUreal.trans (pow_le_pow_right₀ hL1 hUK)
      rw [div_pow, le_div_iff₀ (by exact_mod_cast hUpos)]
      calc
        (U : ℝ) * ((N : ℝ) ^ 2 / ((Real.log H) ^ K) ^ 2) * U
          = (N : ℝ) ^ 2 * ((U : ℝ) ^ 2 / ((Real.log H) ^ K) ^ 2) := by ring
        _ ≤ (N : ℝ) ^ 2 * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hUK' 2
        _ = _ := mul_one _
    have hmid : (U : ℝ) * ((N : ℝ) / (Real.log H) ^ K) ^ 2 +
        hbSieveCost D0 2 U (2 * N : ℕ) * (∑ n ∈ I_N, ‖hbMasked b A_c n‖ ^ 2) ≤
        401 * ((N : ℝ) ^ 2 / U) * (Real.log H) ^ subrootPowA2 := by
      have h1 : (N : ℝ) ^ 2 / U ≤ (N : ℝ) ^ 2 / U * (Real.log H) ^ subrootPowA2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
      have h2 : hbSieveCost D0 2 U (2 * N : ℕ) * (∑ n ∈ I_N, ‖hbMasked b A_c n‖ ^ 2) ≤
          400 * ((N : ℝ) ^ 2 / U) * (Real.log H) ^ subrootPowA2 :=
        (mul_le_mul hsieve hEA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    have htauB : hbTauBudget (2 * N) D0 2 (2 * J) ≤
        6 * (N : ℝ) * (Real.log H) ^ subrootPowTau2J J := by
      unfold hbTauBudget
      have hD0N : (D0 : ℝ) ≤ N := by
        have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hUpos
        nlinarith only [hD0UN, hU1, Nat.cast_nonneg (α := ℝ) D0]
      have hq : (((2 * N / D0 : ℕ) + 1 : ℝ) * ((2 * D0 : ℕ) : ℝ)) ≤ 6 * N := by
        have hdiv : ((2 * N / D0 : ℕ) : ℝ) * D0 ≤ 2 * N := by exact_mod_cast Nat.div_mul_le_self (2 * N) D0
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hdiv, hD0N]
      have hlp : (1 + Real.log ((2 * D0 : ℕ) : ℝ)) ^ (2 ^ (2 * J * 2) - 1) ≤
          (Real.log H) ^ subrootPowTau2J J := by
        calc
          _ ≤ ((Real.log H) ^ 2) ^ (2 ^ (2 * J * 2) - 1) := pow_le_pow_left₀ (by positivity) hlog2D0 _
          _ = _ := by rw [← pow_mul, subrootPowTau2J]
      exact (mul_le_mul hq hlp (by positivity) (by positivity)).trans_eq (by ring)
    have hlog2 : (1 + Real.log ((2 * D0 : ℕ) : ℝ)) ^ 2 ≤ (Real.log H) ^ 4 := by
      calc
        _ ≤ ((Real.log H) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hlog2D0 2
        _ = (Real.log H) ^ 4 := by ring
    have hnn1 : 0 ≤ (U : ℝ) * ((N : ℝ) / (Real.log H) ^ K) ^ 2 +
        hbSieveCost D0 2 U (2 * N : ℕ) * (∑ n ∈ I_N, ‖hbMasked b A_c n‖ ^ 2) := by
      unfold hbSieveCost; positivity
    have hnn2 : 0 ≤ hbTauBudget (2 * N) D0 2 (2 * J) := by
      have h1 : (1 : ℝ) ≤ (2 * D0 : ℕ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hD0pos
      have := Real.log_nonneg h1
      unfold hbTauBudget; positivity
    refine (mul_le_mul (mul_le_mul (mul_le_mul hlog2 hmid hnn1 (by positivity))
      hEA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) htauB hnn2 (by positivity)).trans_eq ?_
    have heq : subrootPowR2 J = 4 + subrootPowA2 + subrootPowA2 + subrootPowTau2J J := by
      unfold subrootPowR2; omega
    rw [heq, pow_add, pow_add, pow_add]
    ring
  have hRHS : (∑ d ∈ Sd, ((d.divisors.card : ℝ) ^ J) ^ 2 *
      ablPrimitiveVarianceTerm d I_N (hbMasked b A_c)) ≤
      70 * (N : ℝ) ^ 2 * (Real.log H) ^ subrootPowR2 J := by
    have h1 : 4812 * ((N : ℝ) ^ 4 / U) * (Real.log H) ^ subrootPowR2 J ≤
        (70 * (N : ℝ) ^ 2 * (Real.log H) ^ subrootPowR2 J) ^ 2 := by
      have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hUpos
      have hdiv : (N : ℝ) ^ 4 / U ≤ (N : ℝ) ^ 4 := div_le_self (by positivity) hU1
      have hlp : (Real.log H) ^ subrootPowR2 J ≤ (Real.log H) ^ (subrootPowR2 J * 2) :=
        pow_le_pow_right₀ hL1 (by omega)
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc
        4812 * ((N : ℝ) ^ 4 / U) * (Real.log H) ^ subrootPowR2 J
          ≤ 4900 * (N : ℝ) ^ 4 * (Real.log H) ^ (subrootPowR2 J * 2) := by gcongr; norm_num
        _ = _ := by norm_num
    exact le_of_sq_le_sq (hRHS_sq.trans h1) (by positivity)
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => ablPrimitiveVarianceTerm_nonneg _ _ _)]
  refine (Real.sqrt_le_sqrt (mul_le_mul hLHS hRHS
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ablPrimitiveVarianceTerm_nonneg _ _ _))
    (by positivity))).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hMN2 : (M : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp.upper) 2
  have hlp2 : (Real.log H) ^ subrootPowB2 * (Real.log H) ^ subrootPowR2 J ≤
      (Real.log H) ^ ((subrootPowB2 + subrootPowR2 J) * 2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hinvU : (1 : ℝ) / U ≤ 2 / (Real.log H) ^ (u0 * 2) := by
    rw [one_div, div_eq_mul_inv, Nat.mul_comm u0 2]
    have hpos : (0 : ℝ) < (Real.log H) ^ (2 * u0) / 2 := by positivity
    calc
      (U : ℝ)⁻¹ ≤ ((Real.log H) ^ (2 * u0) / 2)⁻¹ := inv_anti₀ hpos hUlow
      _ = 2 * ((Real.log H) ^ (2 * u0))⁻¹ := by field_simp
  calc
    400 * (M : ℝ) ^ 2 / U * (Real.log H) ^ subrootPowB2 *
      (70 * (N : ℝ) ^ 2 * (Real.log H) ^ subrootPowR2 J)
      = 28000 * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) *
        ((Real.log H) ^ subrootPowB2 * (Real.log H) ^ subrootPowR2 J) * (1 / U) := by ring
    _ ≤ 28000 * (H : ℝ) ^ 2 * (Real.log H) ^ ((subrootPowB2 + subrootPowR2 J) * 2) *
        (2 / (Real.log H) ^ (u0 * 2)) := by gcongr
    _ ≤ 4000000 * (H : ℝ) ^ 2 * (Real.log H) ^ ((subrootPowB2 + subrootPowR2 J) * 2) /
        (Real.log H) ^ (u0 * 2) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hnn : 0 ≤ (H : ℝ) ^ 2 * (Real.log H) ^ ((subrootPowB2 + subrootPowR2 J) * 2) := by positivity
        nlinarith only [hnn]
    _ = _ := by norm_num

theorem subroot_range3_block {H P J M N b D0 : ℕ} {B Awt : ℕ → ℝ} {Sd : Finset ℕ} {Cd : ℝ}
    (hp : R4Physical H P M N B Awt)
    (hL : 2 ≤ Real.log H) (hH1 : (1 : ℝ) < H) (hCd : 0 ≤ Cd)
    (hD0pos : 0 < D0)
    (hD0_up : (D0 : ℝ) ≤ (H : ℝ) ^ (49999 / 100000 : ℝ))
    (hD0_lo : (H : ℝ) ^ (1 / 100 : ℝ) / 2 ≤ D0)
    (hM_up : (M : ℝ) ≤ (H : ℝ) ^ (667 / 1000 : ℝ))
    (hSd_range : ∀ d ∈ Sd, D0 ≤ d ∧ d ≤ 2 * D0)
    (htau : ∀ d ∈ Sd, (d.divisors.card : ℝ) ^ J ≤ Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ)) :
    (∑ d ∈ Sd, subrootTerm J M N B Awt d b) ≤
      ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
      (1200 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
        (Real.log H) ^ (subrootPowB2 + subrootPowA2)) := by
  let I_M := Ioc M (2 * M)
  let I_N := Ioc N (2 * N)
  let B_odd : ℕ → ℂ := fun m => if Odd m then (B m : ℂ) else 0
  let A_c : ℕ → ℂ := fun n => (Awt n : ℂ)
  have hHpos : (0 : ℝ) < H := zero_lt_one.trans hH1
  have hL1 : 1 ≤ Real.log H := by linarith
  have hD0p : (0 : ℝ) < D0 := by exact_mod_cast hD0pos
  have hfactor : (∑ d ∈ Sd, subrootTerm J M N B Awt d b) ≤
      ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) * (Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ)) *
      ∑ d ∈ Sd, (1 / (d.totient : ℝ)) *
        if hd : 0 < d then
          let : NeZero d := ⟨hd.ne'⟩
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            ‖coprimeCharacterMoment χ b I_M B_odd‖ * ‖coprimeCharacterMoment χ b I_N A_c‖
        else 0 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun d hd => ?_
    unfold subrootTerm
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by split <;> positivity)
    have h1 : (d.divisors.card : ℝ) ^ J / (d.totient : ℝ) ≤
        (Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ)) * (1 / (d.totient : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (htau d hd) (Nat.cast_nonneg _)
    calc
      ((d.divisors.card : ℝ) ^ J / (d.totient : ℝ)) * ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ))
        = ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) * ((d.divisors.card : ℝ) ^ J / (d.totient : ℝ)) :=
        mul_comm _ _
      _ ≤ ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
          ((Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ)) * (1 / (d.totient : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  refine hfactor.trans ?_
  have hcs := cs_primitive_sum Sd (fun d hd => hD0pos.trans_le (hSd_range d hd).1)
    (fun _ => 1) (fun _ _ => zero_le_one) b I_M I_N B_odd A_c
  simp only [one_pow, one_mul] at hcs
  have hpi : 1 + (2 * Real.pi) ^ 2 ≤ 45 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have hMpos : 0 < M := by have := hp.short; have := hp.order; omega
  have hNpos : 0 < N := by have := hp.short; omega
  have hM_bound : (∑ d ∈ Sd, ablPrimitiveVarianceTerm d I_M (hbMasked b B_odd)) ≤
      4 * (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) * ((M : ℝ) * (Real.log H) ^ subrootPowB2) := by
    have hs := abl_sum_primitiveVarianceTerm_le hD0pos (Nat.mul_pos (by decide) hD0pos) Sd
      hSd_range (show (0 : ℝ) < 2 * M by positivity) I_M (hbMasked b B_odd)
      (fun m hm => by exact_mod_cast (mem_Ioc.mp hm).2)
    have hfac : 2 * (((2 * D0 : ℕ) : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (M : ℝ))) / (D0 : ℝ) ≤
        2 * (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (2 * (D0 : ℝ)) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (M : ℝ)) ≤
          4 * (D0 : ℝ) ^ 2 + 90 * (M : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      calc
        2 * ((2 * (D0 : ℝ)) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (M : ℝ))) / (D0 : ℝ)
          ≤ 2 * (4 * (D0 : ℝ) ^ 2 + 90 * (M : ℝ)) / (D0 : ℝ) := by gcongr
        _ = 2 * (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) := by field_simp [hD0p.ne']
    refine hs.trans ((mul_le_mul hfac (physical_l2_B hp hL b)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hN_bound : (∑ d ∈ Sd, ablPrimitiveVarianceTerm d I_N (hbMasked b A_c)) ≤
      4 * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) * ((N : ℝ) * (Real.log H) ^ subrootPowA2) := by
    have hs := abl_sum_primitiveVarianceTerm_le hD0pos (Nat.mul_pos (by decide) hD0pos) Sd
      hSd_range (show (0 : ℝ) < 2 * N by positivity) I_N (hbMasked b A_c)
      (fun n hn => by exact_mod_cast (mem_Ioc.mp hn).2)
    have hfac : 2 * (((2 * D0 : ℕ) : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (N : ℝ))) / (D0 : ℝ) ≤
        2 * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (2 * (D0 : ℝ)) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (N : ℝ)) ≤
          4 * (D0 : ℝ) ^ 2 + 90 * (N : ℝ) := by nlinarith only [hpi, Nat.cast_nonneg (α := ℝ) N]
      calc
        2 * ((2 * (D0 : ℝ)) ^ 2 + (1 + (2 * Real.pi) ^ 2) * (2 * (N : ℝ))) / (D0 : ℝ)
          ≤ 2 * (4 * (D0 : ℝ) ^ 2 + 90 * (N : ℝ)) / (D0 : ℝ) := by gcongr
        _ = 2 * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) := by field_simp [hD0p.ne']
    refine hs.trans ((mul_le_mul hfac (physical_l2_A hp hL b)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hMNle : (M : ℝ) * N ≤ H := by exact_mod_cast hp.upper
  have h4terms :
      (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) * ((M : ℝ) * N) ≤
      90000 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
    have hEq : (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) * ((M : ℝ) * N) =
        16 * (D0 : ℝ) ^ 2 * ((M : ℝ) * N) + 360 * (M : ℝ) * ((M : ℝ) * N) +
        360 * (N : ℝ) * ((M : ℝ) * N) + 8100 * ((M : ℝ) * N) ^ 2 / (D0 : ℝ) ^ 2 := by
      field_simp [hD0p.ne']; ring
    rw [hEq]
    have ht1 : 16 * (D0 : ℝ) ^ 2 * ((M : ℝ) * N) ≤ 16 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
      calc
        _ ≤ 16 * ((H : ℝ) ^ (49999 / 100000 : ℝ)) ^ 2 * H := by gcongr
        _ = 16 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_mul_natCast hHpos.le, ← Real.rpow_add_one hHpos.ne']; norm_num
    have ht2 : 360 * (M : ℝ) * ((M : ℝ) * N) ≤ 360 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
      calc
        _ ≤ 360 * (H : ℝ) ^ (667 / 1000 : ℝ) * H := by gcongr
        _ = 360 * (H : ℝ) ^ (1667 / 1000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hHpos.ne']; norm_num
        _ ≤ 360 * (H : ℝ) ^ (199998 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)) (by norm_num)
    have ht3 : 360 * (N : ℝ) * ((M : ℝ) * N) ≤ 360 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
      have hNM : (N : ℝ) ≤ M := by exact_mod_cast hp.order
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM (by norm_num)) (by positivity)).trans ht2
    have ht4 : 8100 * ((M : ℝ) * N) ^ 2 / (D0 : ℝ) ^ 2 ≤ 32400 * (H : ℝ) ^ (199998 / 100000 : ℝ) := by
      have hD0sq : (H : ℝ) ^ (2 / 100 : ℝ) / 4 ≤ (D0 : ℝ) ^ 2 := by
        calc
          (H : ℝ) ^ (2 / 100 : ℝ) / 4 = ((H : ℝ) ^ (1 / 100 : ℝ) / 2) ^ 2 := by
            rw [div_pow, ← Real.rpow_mul_natCast hHpos.le]; norm_num
          _ ≤ (D0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD0_lo 2
      calc
        8100 * ((M : ℝ) * N) ^ 2 / (D0 : ℝ) ^ 2
          ≤ 8100 * (H : ℝ) ^ 2 / ((H : ℝ) ^ (2 / 100 : ℝ) / 4) := by gcongr
        _ = 32400 * ((H : ℝ) ^ (2 : ℝ) / (H : ℝ) ^ (2 / 100 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = 32400 * (H : ℝ) ^ (198 / 100 : ℝ) := by rw [← Real.rpow_sub hHpos]; norm_num
        _ ≤ 32400 * (H : ℝ) ^ (199998 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)) (by norm_num)
    have hHnn : 0 ≤ (H : ℝ) ^ (199998 / 100000 : ℝ) := by positivity
    linarith
  have hsqrt : Real.sqrt (∑ d ∈ Sd, ablPrimitiveVarianceTerm d I_M (hbMasked b B_odd)) *
      Real.sqrt (∑ d ∈ Sd, ablPrimitiveVarianceTerm d I_N (hbMasked b A_c)) ≤
      1200 * (H : ℝ) ^ (99999 / 100000 : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowA2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => ablPrimitiveVarianceTerm_nonneg _ _ _)]
    refine (Real.sqrt_le_sqrt (mul_le_mul hM_bound hN_bound
      (sum_nonneg fun _ _ => ablPrimitiveVarianceTerm_nonneg _ _ _) (by positivity))).trans ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hHpos.le, ← pow_mul]
    have hlp : (Real.log H) ^ subrootPowB2 * (Real.log H) ^ subrootPowA2 ≤
        (Real.log H) ^ ((subrootPowB2 + subrootPowA2) * 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    calc
      4 * (4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) * ((M : ℝ) * (Real.log H) ^ subrootPowB2) *
        (4 * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) * ((N : ℝ) * (Real.log H) ^ subrootPowA2))
        = 16 * ((4 * (D0 : ℝ) + 90 * (M : ℝ) / D0) * (4 * (D0 : ℝ) + 90 * (N : ℝ) / D0) * ((M : ℝ) * N)) *
          ((Real.log H) ^ subrootPowB2 * (Real.log H) ^ subrootPowA2) := by ring
      _ ≤ 16 * (90000 * (H : ℝ) ^ (199998 / 100000 : ℝ)) *
          (Real.log H) ^ ((subrootPowB2 + subrootPowA2) * 2) := by gcongr
      _ = _ := by
        rw [show (199998 / 100000 : ℝ) = (99999 / 100000 : ℝ) * ((2 : ℕ) : ℝ) by norm_num]
        ring
  refine (mul_le_mul_of_nonneg_left (hcs.trans hsqrt) (by positivity)).trans_eq ?_
  calc
    ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) * (Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ)) *
      (1200 * (H : ℝ) ^ (99999 / 100000 : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowA2))
      = ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
        (1200 * Cd ^ J * ((H : ℝ) ^ (1 / 1000000 : ℝ) * (H : ℝ) ^ (99999 / 100000 : ℝ)) *
          (Real.log H) ^ (subrootPowB2 + subrootPowA2)) := by ring
    _ = _ := by rw [← Real.rpow_add hHpos]; norm_num

set_option maxHeartbeats 800000 in
theorem subroot_bilinear_bound (J P A : ℕ) :
    ∃ u K : ℕ, ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbT k)
      ∀ (M N : ℕ) (B Awt : ℕ → ℝ),
        R4Physical H P M N B Awt →
        R4ShortAt H N u 4 K (fun n => (Awt n : ℂ)) →
        ∀ c : ℕ → ℝ,
          (∀ r ∈ S, |c r| ≤ ((J + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) ^ J) →
          |weightedError S c (r4Rect H M N B Awt)| ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
  let u0 : ℕ := subrootPowB2 + subrootPowR2 J + subrootPowTau J + A + 4
  let u : ℕ := 2 * u0
  let K : ℕ := u + 2 * (2 ^ J - 1) + subrootPowTau J + subrootPowB1 + A + 4
  refine ⟨u, K, ?_⟩
  have hεpos : (0 : ℝ) < 1 / (1000000 * ((J + 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨Cd, hCd, hdiv⟩ := divisors_completion_loss hεpos
  let C3 : ℝ := 7200 * ((J + 1 : ℕ) : ℝ) * Cd ^ J + 1
  let p3 : ℕ := subrootPowTau J + 1 + subrootPowB2 + subrootPowA2 + A
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hR : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR
  filter_upwards [eventually_ge_atTop 64,
    hlog.eventually_ge_atTop (12000 * ((J + 1 : ℕ) : ℝ) + 4),
    hR.eventually (abl_eventually_logPower_mul_le_rpow u (C := 1) (η := (1 / 100 : ℝ))
      (by norm_num) (by norm_num)),
    hR.eventually (abl_eventually_logPower_mul_le_rpow p3 (C := C3) (η := (9 / 1000000 : ℝ))
      (by positivity) (by norm_num)),
    hR.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop 8),
    hR.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 313 / 1000 by norm_num)).eventually_ge_atTop 8)]
    with k hk64 hLmax hUleV h3pay hVbig hMgap
  dsimp only
  set H : ℕ := 2 ^ k
  set S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbT k)
  intro M N B Awt hp hsw c hc
  have hHpos : (0 : ℝ) < H := by positivity
  have hH1 : (1 : ℝ) < H := by
    have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (show 1 < H by omega)
  have hL : 2 ≤ Real.log H := by linarith [Nat.cast_nonneg (α := ℝ) (J + 1)]
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hTpos : 0 < hbT k := Nat.floor_pos.mpr (Real.one_le_rpow hH1.le (by norm_num))
  have hTH : hbT k ≤ H := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hH1.le (by norm_num))
  have hTR : (hbT k : ℝ) ≤ (H : ℝ) ^ (49999 / 100000 : ℝ) := Nat.floor_le (by positivity)
  have hSmem : ∀ r ∈ S, 0 < r ∧ r ≤ hbT k ∧ Odd r := by
    intro r hr
    obtain ⟨hIoc, hodd⟩ := mem_filter.mp hr
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    exact ⟨Nat.zero_lt_of_lt hlo, hhi, hodd⟩
  have hNlow : (H : ℝ) ^ (333 / 1000 : ℝ) ≤ N := by
    have hh := Real.rpow_le_rpow_of_exponent_le hH1.le hp.exponent.1
    change (H : ℝ) ^ (333 / 1000 : ℝ) ≤ (H : ℝ) ^ Real.logb H N at hh
    have hNpos : 0 < N := by have := hp.short; omega
    rwa [Real.rpow_logb hHpos hH1.ne' (by positivity)] at hh
  have hMlow : (H : ℝ) ^ (333 / 1000 : ℝ) ≤ M := hNlow.trans (by exact_mod_cast hp.order)
  have hM_up : (M : ℝ) ≤ (H : ℝ) ^ (667 / 1000 : ℝ) := by
    have h1 : (M : ℝ) * (H : ℝ) ^ (333 / 1000 : ℝ) ≤ H :=
      (mul_le_mul_of_nonneg_left hNlow (Nat.cast_nonneg M)).trans (by exact_mod_cast hp.upper)
    have h2 : (H : ℝ) ^ (667 / 1000 : ℝ) * (H : ℝ) ^ (333 / 1000 : ℝ) = H := by
      rw [← Real.rpow_add hHpos]; norm_num
    exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) (Real.rpow_pos_of_pos hHpos _)
  have hsumB : (∑ b ∈ Ioc 0 (hbT k), (b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) ≤
      (Real.log H) ^ subrootPowTau J := by
    have hlogT := one_add_log_le_sq hTpos hTH hL
    calc
      _ ≤ (1 + Real.log (hbT k : ℕ)) ^ (2 * 2 ^ J) := sum_divisorPower_div_totient_le hTpos J
      _ ≤ ((Real.log H) ^ 2) ^ (2 * 2 ^ J) := pow_le_pow_left₀ (by positivity) hlogT _
      _ = (Real.log H) ^ subrootPowTau J := by rw [← pow_mul, subrootPowTau]
  have hklog : (k : ℝ) ≤ 2 * Real.log H := by
    have hHk : Real.log H = (k : ℝ) * Real.log 2 := by
      simp only [H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let U : ℕ := ⌊(Real.log H) ^ u⌋₊
  let V : ℕ := ⌊(H : ℝ) ^ (1 / 100 : ℝ)⌋₊
  have hUreal : (U : ℝ) ≤ (Real.log H) ^ u := Nat.floor_le (by positivity)
  have hUlow : (Real.log H) ^ u / 2 ≤ U := by
    have h1 : (Real.log H) ^ u - 1 < U := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (Real.log H) ^ u := by
      have := pow_le_pow_right₀ hL1 (show 1 ≤ u by omega); linarith
    linarith
  have hUpos : 0 < U := Nat.floor_pos.mpr (one_le_pow₀ hL1)
  have hVreal : (V : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hVlow : (H : ℝ) ^ (1 / 100 : ℝ) / 2 ≤ V := by
    have h1 : (H : ℝ) ^ (1 / 100 : ℝ) - 1 < V := Nat.sub_one_lt_floor _
    change 8 ≤ (H : ℝ) ^ (1 / 100 : ℝ) at hVbig
    linarith
  have hVpos : 0 < V := Nat.floor_pos.mpr (by change 8 ≤ (H : ℝ) ^ (1 / 100 : ℝ) at hVbig; linarith)
  have hUV : U ≤ V := by
    change 1 * (Real.log H) ^ u ≤ (H : ℝ) ^ (1 / 100 : ℝ) at hUleV
    rw [one_mul] at hUleV
    exact Nat.floor_mono hUleV
  have hVT : V ≤ hbT k := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num))
  have hV2H : 2 * V ≤ H := by
    have h1 : (2 : ℝ) * V ≤ 2 * (H : ℝ) ^ (1 / 100 : ℝ) := by linarith
    have h2 : (2 : ℝ) * (H : ℝ) ^ (1 / 100 : ℝ) ≤ (H : ℝ) := by
      change 8 ≤ (H : ℝ) ^ (1 / 100 : ℝ) at hVbig
      have h3 : (H : ℝ) ^ (1 / 100 : ℝ) * (H : ℝ) ^ (1 / 100 : ℝ) ≤ H := by
        rw [← Real.rpow_add hHpos]; exact Real.rpow_le_self_of_one_le hH1.le (by norm_num)
      nlinarith
    exact_mod_cast h1.trans h2
  -- Split weightedError into the 3 conductor ranges
  have hsplit : |weightedError S c (r4Rect H M N B Awt)| ≤
      ((J + 1 : ℕ) : ℝ) *
        ((∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => 1 < d ∧ d ≤ U), subrootTerm J M N B Awt d (r / d)) +
         (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => U < d ∧ d ≤ V), subrootTerm J M N B Awt d (r / d)) +
         (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => V < d ∧ d ≤ hbT k), subrootTerm J M N B Awt d (r / d))) := by
    unfold weightedError
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr0, hrT, hrodd⟩ := hSmem r hr
    have hcop : H.Coprime r := hrodd.coprime_two_left.pow_left k
    rw [abs_mul]
    have hterm := mul_le_mul (hc r hr) (r4Rect_character_bound (M := M) (N := N) hr0 hcop B Awt) (abs_nonneg _) (by positivity)
    refine hterm.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpart : r.divisors.filter (fun d => 1 < d) ⊆
        r.divisors.filter (fun d => 1 < d ∧ d ≤ U) ∪
        r.divisors.filter (fun d => U < d ∧ d ≤ V) ∪
        r.divisors.filter (fun d => V < d ∧ d ≤ hbT k) := by
      intro d hd
      obtain ⟨hdd, hd1⟩ := mem_filter.mp hd
      have hdT : d ≤ hbT k := (Nat.le_of_dvd hr0 (Nat.dvd_of_mem_divisors hdd)).trans hrT
      by_cases h1 : d ≤ U
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hdd, hd1, h1⟩))
      · by_cases h2 : d ≤ V
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hdd, by omega, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hdd, by omega, hdT⟩)
    have hpt : ∀ d ∈ r.divisors.filter (fun d => 1 < d),
        (r.divisors.card : ℝ) ^ J * ((r.totient : ℝ)⁻¹ *
          if hd : 0 < d then
            let : NeZero d := ⟨hd.ne'⟩
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
              ‖coprimeCharacterMoment χ (r / d) (Ioc M (2 * M)) (fun m => if Odd m then (B m : ℂ) else 0)‖ *
              ‖coprimeCharacterMoment χ (r / d) (Ioc N (2 * N)) (fun n => (Awt n : ℂ))‖
          else 0) ≤ subrootTerm J M N B Awt d (r / d) := by
      intro d hd
      obtain ⟨hdd, _⟩ := mem_filter.mp hd
      have hmul : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdd)
      have htau : (r.divisors.card : ℝ) ^ J ≤ (d.divisors.card : ℝ) ^ J * ((r / d).divisors.card : ℝ) ^ J := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ J
        have hcard := card_divisors_mul_le d (r / d)
        rw [hmul] at hcard
        exact_mod_cast hcard
      have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hdd)
      have hq0 : 0 < r / d := by
        by_contra h
        have hz : r / d = 0 := Nat.eq_zero_of_not_pos h
        rw [hz, mul_zero] at hmul
        exact hr0.ne hmul
      have hφq : (0 : ℝ) < (r / d).totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hinv : (r.totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * ((r / d).totient : ℝ)⁻¹ := by
        rw [← mul_inv]
        have hsup := Nat.totient_super_multiplicative d (r / d)
        rw [hmul] at hsup
        exact inv_anti₀ (mul_pos hφd hφq) (by exact_mod_cast hsup)
      unfold subrootTerm
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by split <;> positivity)
      calc
        (r.divisors.card : ℝ) ^ J * (r.totient : ℝ)⁻¹
          ≤ ((d.divisors.card : ℝ) ^ J * ((r / d).divisors.card : ℝ) ^ J) *
            ((d.totient : ℝ)⁻¹ * ((r / d).totient : ℝ)⁻¹) :=
            mul_le_mul htau hinv (by positivity) (by positivity)
        _ = _ := by ring
    refine (sum_le_sum hpt).trans ((sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => subrootTerm_nonneg _ _ _ _ _ _ _)).trans ?_)
    exact (sum_union_le_nonneg (fun d => subrootTerm_nonneg J M N B Awt d (r / d))).trans
      (add_le_add_left (sum_union_le_nonneg (fun d => subrootTerm_nonneg J M N B Awt d (r / d))) _)
  -- Range 1
  have hR1 : ((J + 1 : ℕ) : ℝ) *
      (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => 1 < d ∧ d ≤ U), subrootTerm J M N B Awt d (r / d)) ≤
      (H : ℝ) / (Real.log H) ^ A / 3 := by
    have h1 := subroot_range1_bound (J := J) hp hsw hL hH1 hTpos hTH hUpos (hUV.trans hVT) hUreal
      (fun r hr => ⟨(hSmem r hr).1, (hSmem r hr).2.1⟩)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have hKeq : K = (u + 2 * (2 ^ J - 1) + subrootPowTau J + subrootPowB1) + A + 4 := by omega
    have h6 : 6 * ((J + 1 : ℕ) : ℝ) ≤ Real.log H := by linarith
    calc
      ((J + 1 : ℕ) : ℝ) * (2 * (H : ℝ) *
          (Real.log H) ^ (u + 2 * (2 ^ J - 1) + subrootPowTau J + subrootPowB1) / (Real.log H) ^ K)
        = (6 * ((J + 1 : ℕ) : ℝ) / (Real.log H) ^ 4) * ((H : ℝ) / (Real.log H) ^ A / 3) := by
          rw [hKeq, pow_add, pow_add]; field_simp [hL0.ne']; ring
      _ ≤ 1 * ((H : ℝ) / (Real.log H) ^ A / 3) := by
          gcongr
          rw [div_le_one (by positivity)]
          exact h6.trans (le_self_pow₀ hL1 (by decide))
      _ = _ := one_mul _
  -- Range 2
  have hR2 : ((J + 1 : ℕ) : ℝ) *
      (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => U < d ∧ d ≤ V), subrootTerm J M N B Awt d (r / d)) ≤
      (H : ℝ) / (Real.log H) ^ A / 3 := by
    have hre := reindex_cond_range (S := S) (T := hbT k) (A := U) (B := V)
      (fun r hr => ⟨(hSmem r hr).1, (hSmem r hr).2.1⟩) (subrootTerm J M N B Awt)
      (subrootTerm_nonneg J M N B Awt)
    rw [min_eq_left hVT] at hre
    have hVleUk : V ≤ U * 2 ^ k := (hVT.trans hTH).trans (Nat.le_mul_of_pos_left H hUpos)
    have h4H : 4 * (H : ℝ) ^ (2 / 100 : ℝ) ≤ (H : ℝ) ^ (333 / 1000 : ℝ) := by
      change 8 ≤ (H : ℝ) ^ (313 / 1000 : ℝ) at hMgap
      calc
        4 * (H : ℝ) ^ (2 / 100 : ℝ) ≤ (H : ℝ) ^ (313 / 1000 : ℝ) * (H : ℝ) ^ (2 / 100 : ℝ) := by
          gcongr; linarith
        _ = (H : ℝ) ^ (333 / 1000 : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
    have hinner : ∀ b ∈ Ioc 0 (hbT k),
        (∑ d ∈ (Ioc U V).filter (fun d => d * b ∈ S), subrootTerm J M N B Awt d b) ≤
        ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
        (4000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J + 1) / (Real.log H) ^ u0) := by
      intro b hb
      rw [Finset.sum_filter]
      refine (dyadic_cover_Ioc hUpos hVleUk (fun d => if d * b ∈ S then subrootTerm J M N B Awt d b else 0)
        (fun d => by split_ifs; exact subrootTerm_nonneg _ _ _ _ _ _ _; exact le_rfl)).trans ?_
      have hblk : ∀ ℓ ∈ range k,
          (∑ d ∈ Ioc (U * 2 ^ ℓ) (min V (U * 2 ^ (ℓ + 1))),
            if d * b ∈ S then subrootTerm J M N B Awt d b else 0) ≤
          ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
          (2000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J) / (Real.log H) ^ u0) := by
        intro ℓ _
        rw [← Finset.sum_filter]
        let D0 := U * 2 ^ ℓ
        let Sd := (Ioc D0 (min V (U * 2 ^ (ℓ + 1)))).filter (fun d => d * b ∈ S)
        change ∑ d ∈ Sd, subrootTerm J M N B Awt d b ≤ _
        by_cases hne : Sd.Nonempty
        swap
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity
        obtain ⟨d0, hd0⟩ := hne
        have hD0pos : 0 < D0 := Nat.mul_pos hUpos (pow_pos (by decide) ℓ)
        have hUD0 : U ≤ D0 := Nat.le_mul_of_pos_right U (pow_pos (by decide) ℓ)
        have hD0V : D0 ≤ V := (lt_of_lt_of_le (mem_Ioc.mp (mem_filter.mp hd0).1).1
          ((mem_Ioc.mp (mem_filter.mp hd0).1).2.trans (min_le_left _ _))).le
        have hD0R : (D0 : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := (by exact_mod_cast hD0V : (D0 : ℝ) ≤ V).trans hVreal
        have hUR : (U : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := (by exact_mod_cast hUV : (U : ℝ) ≤ V).trans hVreal
        have hD0sqM : (2 * (D0 : ℝ)) ^ 2 ≤ M := by
          have h1 : (2 * (D0 : ℝ)) ^ 2 ≤ 4 * (H : ℝ) ^ (2 / 100 : ℝ) := by
            calc
              (2 * (D0 : ℝ)) ^ 2 = 4 * (D0 : ℝ) ^ 2 := by ring
              _ ≤ 4 * ((H : ℝ) ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
              _ = 4 * (H : ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_mul_natCast hHpos.le]; norm_num
          exact (h1.trans h4H).trans hMlow
        have hD0UN : 4 * (D0 : ℝ) * U ≤ N := by
          have h1 : 4 * (D0 : ℝ) * U ≤ 4 * (H : ℝ) ^ (2 / 100 : ℝ) := by
            calc
              4 * (D0 : ℝ) * U ≤ 4 * (H : ℝ) ^ (1 / 100 : ℝ) * (H : ℝ) ^ (1 / 100 : ℝ) := by gcongr
              _ = 4 * ((H : ℝ) ^ (1 / 100 : ℝ) * (H : ℝ) ^ (1 / 100 : ℝ)) := by ring
              _ = 4 * (H : ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
          exact (h1.trans h4H).trans hNlow
        exact subroot_range2_block hp hsw hL hHpos hUpos (mem_Ioc.mp hb).1 hD0pos hUD0 hD0V hV2H
          ((mem_Ioc.mp hb).2.trans hTH) hUreal hUlow (by omega) hD0sqM hD0UN
          (fun d hd => by
            obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hd).1
            exact ⟨hlo.le, hhi.trans ((min_le_right _ _).trans_eq (by dsimp only [D0]; rw [pow_succ]; ring))⟩)
          (fun d hd => by have := (mem_Ioc.mp (mem_filter.mp hd).1).1; omega)
      refine (sum_le_sum hblk).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      calc
        (k : ℝ) * (((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
          (2000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J) / (Real.log H) ^ u0))
          ≤ (2 * Real.log H) * (((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
            (2000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J) / (Real.log H) ^ u0)) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    refine (mul_le_mul_of_nonneg_left (hre.trans (sum_le_sum hinner)) (by positivity)).trans ?_
    simp only [← Finset.sum_mul]
    have h12 : 12000 * ((J + 1 : ℕ) : ℝ) ≤ Real.log H := by linarith
    have hu0eq : u0 = (subrootPowB2 + subrootPowR2 J + 1 + subrootPowTau J) + A + 3 := by omega
    calc
      ((J + 1 : ℕ) : ℝ) * ((∑ b ∈ Ioc 0 (hbT k), (b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
        (4000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J + 1) / (Real.log H) ^ u0))
        ≤ ((J + 1 : ℕ) : ℝ) * ((Real.log H) ^ subrootPowTau J *
          (4000 * (H : ℝ) * (Real.log H) ^ (subrootPowB2 + subrootPowR2 J + 1) / (Real.log H) ^ u0)) := by gcongr
      _ = (12000 * ((J + 1 : ℕ) : ℝ) / (Real.log H) ^ 3) * ((H : ℝ) / (Real.log H) ^ A / 3) := by
          rw [hu0eq, pow_add, pow_add, pow_add]; field_simp [hL0.ne']; ring
      _ ≤ 1 * ((H : ℝ) / (Real.log H) ^ A / 3) := by
          gcongr
          rw [div_le_one (by positivity)]
          exact h12.trans (le_self_pow₀ hL1 (by decide))
      _ = _ := one_mul _
  -- Range 3
  have hR3 : ((J + 1 : ℕ) : ℝ) *
      (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => V < d ∧ d ≤ hbT k), subrootTerm J M N B Awt d (r / d)) ≤
      (H : ℝ) / (Real.log H) ^ A / 3 := by
    have hre := reindex_cond_range (S := S) (T := hbT k) (A := V) (B := hbT k)
      (fun r hr => ⟨(hSmem r hr).1, (hSmem r hr).2.1⟩) (subrootTerm J M N B Awt)
      (subrootTerm_nonneg J M N B Awt)
    rw [min_self] at hre
    have hTleVk : hbT k ≤ V * 2 ^ k := hTH.trans (Nat.le_mul_of_pos_left H hVpos)
    have htau_pt : ∀ d ∈ Ioc V (hbT k), (d.divisors.card : ℝ) ^ J ≤ Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ) := by
      intro d hd
      have hd0 : 0 < d := hVpos.trans (mem_Ioc.mp hd).1
      have hdH : (d : ℝ) ≤ H := by exact_mod_cast (mem_Ioc.mp hd).2.trans hTH
      have h1 : (d.divisors.card : ℝ) ≤ Cd * (d : ℝ) ^ (1 / (1000000 * ((J + 1 : ℕ) : ℝ))) := by
        have h3 : (1 : ℝ) ≤ 3 + 2 * Real.log d := by have := Real.log_natCast_nonneg d; linarith
        exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h3).trans (hdiv d hd0)
      calc
        (d.divisors.card : ℝ) ^ J
          ≤ (Cd * (d : ℝ) ^ (1 / (1000000 * ((J + 1 : ℕ) : ℝ)))) ^ J :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 J
        _ = Cd ^ J * (d : ℝ) ^ ((J : ℝ) / (1000000 * ((J + 1 : ℕ) : ℝ))) := by
          rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div_mul_eq_div]
        _ ≤ Cd ^ J * (H : ℝ) ^ ((J : ℝ) / (1000000 * ((J + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ Cd ^ J * (H : ℝ) ^ (1 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1.le (by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast; linarith)) (by positivity)
    have hinner : ∀ b ∈ Ioc 0 (hbT k),
        (∑ d ∈ (Ioc V (hbT k)).filter (fun d => d * b ∈ S), subrootTerm J M N B Awt d b) ≤
        ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
        (2400 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
          (Real.log H) ^ (subrootPowB2 + subrootPowA2 + 1)) := by
      intro b hb
      rw [Finset.sum_filter]
      refine (dyadic_cover_Ioc hVpos hTleVk (fun d => if d * b ∈ S then subrootTerm J M N B Awt d b else 0)
        (fun d => by split_ifs; exact subrootTerm_nonneg _ _ _ _ _ _ _; exact le_rfl)).trans ?_
      have hblk : ∀ ℓ ∈ range k,
          (∑ d ∈ Ioc (V * 2 ^ ℓ) (min (hbT k) (V * 2 ^ (ℓ + 1))),
            if d * b ∈ S then subrootTerm J M N B Awt d b else 0) ≤
          ((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
          (1200 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
            (Real.log H) ^ (subrootPowB2 + subrootPowA2)) := by
        intro ℓ _
        rw [← Finset.sum_filter]
        let D0 := V * 2 ^ ℓ
        let Sd := (Ioc D0 (min (hbT k) (V * 2 ^ (ℓ + 1)))).filter (fun d => d * b ∈ S)
        change ∑ d ∈ Sd, subrootTerm J M N B Awt d b ≤ _
        by_cases hne : Sd.Nonempty
        swap
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity
        obtain ⟨d0, hd0⟩ := hne
        have hD0pos : 0 < D0 := Nat.mul_pos hVpos (pow_pos (by decide) ℓ)
        have hVD0 : V ≤ D0 := Nat.le_mul_of_pos_right V (pow_pos (by decide) ℓ)
        have hD0T : D0 ≤ hbT k := (lt_of_lt_of_le (mem_Ioc.mp (mem_filter.mp hd0).1).1
          ((mem_Ioc.mp (mem_filter.mp hd0).1).2.trans (min_le_left _ _))).le
        exact subroot_range3_block hp hL hH1 hCd.le hD0pos
          ((show (D0 : ℝ) ≤ hbT k by exact_mod_cast hD0T).trans hTR)
          (hVlow.trans (by exact_mod_cast hVD0)) hM_up
          (fun d hd => by
            obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hd).1
            exact ⟨hlo.le, hhi.trans ((min_le_right _ _).trans_eq (by dsimp only [D0]; rw [pow_succ]; ring))⟩)
          (fun d hd => htau_pt d (by
            obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hd).1
            exact mem_Ioc.mpr ⟨lt_of_le_of_lt hVD0 hlo, hhi.trans (min_le_left _ _)⟩))
      refine (sum_le_sum hblk).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      calc
        (k : ℝ) * (((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
          (1200 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
            (Real.log H) ^ (subrootPowB2 + subrootPowA2)))
          ≤ (2 * Real.log H) * (((b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
            (1200 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
              (Real.log H) ^ (subrootPowB2 + subrootPowA2))) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    refine (mul_le_mul_of_nonneg_left (hre.trans (sum_le_sum hinner)) (by positivity)).trans ?_
    simp only [← Finset.sum_mul]
    change C3 * (Real.log H) ^ p3 ≤ (H : ℝ) ^ (9 / 1000000 : ℝ) at h3pay
    have h72 : 7200 * ((J + 1 : ℕ) : ℝ) * Cd ^ J ≤ C3 := by dsimp only [C3]; linarith
    calc
      ((J + 1 : ℕ) : ℝ) * ((∑ b ∈ Ioc 0 (hbT k), (b.divisors.card : ℝ) ^ J / (b.totient : ℝ)) *
        (2400 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
          (Real.log H) ^ (subrootPowB2 + subrootPowA2 + 1)))
        ≤ ((J + 1 : ℕ) : ℝ) * ((Real.log H) ^ subrootPowTau J *
          (2400 * Cd ^ J * (H : ℝ) ^ (999991 / 1000000 : ℝ) *
            (Real.log H) ^ (subrootPowB2 + subrootPowA2 + 1))) := by gcongr
      _ = ((7200 * ((J + 1 : ℕ) : ℝ) * Cd ^ J) * (Real.log H) ^ p3) *
          (H : ℝ) ^ (999991 / 1000000 : ℝ) / ((Real.log H) ^ A * 3) := by
          have hpeq : p3 = subrootPowTau J + (subrootPowB2 + subrootPowA2 + 1) + A := by
            dsimp only [p3]; omega
          rw [hpeq, pow_add, pow_add]
          field_simp [hL0.ne']; ring
      _ ≤ (C3 * (Real.log H) ^ p3) * (H : ℝ) ^ (999991 / 1000000 : ℝ) / ((Real.log H) ^ A * 3) := by gcongr
      _ ≤ (H : ℝ) ^ (9 / 1000000 : ℝ) * (H : ℝ) ^ (999991 / 1000000 : ℝ) / ((Real.log H) ^ A * 3) := by gcongr
      _ = (H : ℝ) / (Real.log H) ^ A / 3 := by
          rw [← Real.rpow_add hHpos]; norm_num; ring
  calc
    |weightedError S c (r4Rect H M N B Awt)|
      ≤ ((J + 1 : ℕ) : ℝ) *
          ((∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => 1 < d ∧ d ≤ U), subrootTerm J M N B Awt d (r / d)) +
           (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => U < d ∧ d ≤ V), subrootTerm J M N B Awt d (r / d)) +
           (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => V < d ∧ d ≤ hbT k), subrootTerm J M N B Awt d (r / d))) := hsplit
    _ = ((J + 1 : ℕ) : ℝ) * (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => 1 < d ∧ d ≤ U), subrootTerm J M N B Awt d (r / d)) +
        ((J + 1 : ℕ) : ℝ) * (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => U < d ∧ d ≤ V), subrootTerm J M N B Awt d (r / d)) +
        ((J + 1 : ℕ) : ℝ) * (∑ r ∈ S, ∑ d ∈ r.divisors.filter (fun d => V < d ∧ d ≤ hbT k), subrootTerm J M N B Awt d (r / d)) := by ring
    _ ≤ (H : ℝ) / (Real.log H) ^ A / 3 + (H : ℝ) / (Real.log H) ^ A / 3 + (H : ℝ) / (Real.log H) ^ A / 3 :=
      (add_le_add (add_le_add hR1 hR2) hR3)
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus.RemFreq

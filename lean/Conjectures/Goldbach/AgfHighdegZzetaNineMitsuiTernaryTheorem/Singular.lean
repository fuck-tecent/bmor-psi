import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SingularLocal
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torus

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

open Finset
variable {K : Type} [Field K] [NumberField K]

namespace Ramanujan

def quotientChar (q : ℕ) (r : Fr K) (hq : q • r = 0) : AddChar (QMod (q:𝓞 K)) ℂ where
  toFun := liftWave r q
  map_zero_eq_one' := by
    rw [← map_zero (qModMk (q:𝓞 K)), liftWave_mk hq, wave_zero]
  map_add_eq_mul' x y := by
    obtain ⟨a,rfl⟩ := qModMk_surjective _ x
    obtain ⟨b,rfl⟩ := qModMk_surjective _ y
    rw [← map_add, liftWave_mk hq, liftWave_mk hq, liftWave_mk hq, wave_add]

lemma quotientChar_mk {q : ℕ} {r : Fr K} (hq : q • r = 0) (x : 𝓞 K) :
    quotientChar q r hq (qModMk (q:𝓞 K) x) = wave r x :=
  liftWave_mk hq x

lemma quotientChar_inj {q : ℕ} {r s : Fr K} (hr : q • r = 0) (hs : q • s = 0)
    (h : quotientChar q r hr = quotientChar q s hs) : r = s := by
  ext x
  have hw : wave r x = wave s x := by rw [← quotientChar_mk hr, ← quotientChar_mk hs, h]
  apply AddCircle.injective_toCircle one_ne_zero
  exact Subtype.ext hw

lemma mean_quotientChar {q : ℕ} (hpos : 0 < q) {r : Fr K} (hq : q • r = 0) :
    unitMean (quotientChar q r hq) = ram r := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq
  have hr := Nat.pos_of_dvd_of_pos hd hpos
  have : Finite (QMod (q:𝓞 K)) := finite_qMod (Nat.cast_ne_zero.mpr hpos.ne')
  have : Finite (QMod (addOrderOf r:𝓞 K)) := finite_qMod (Nat.cast_ne_zero.mpr hr.ne')
  have hd' : (addOrderOf r:𝓞 K) ∣ (q:𝓞 K) := Nat.cast_dvd_cast hd
  rw [ram, ← unitMean_map _ (qModMap_surjective hd')]
  apply congrArg unitMean
  funext x
  obtain ⟨a,rfl⟩ := qModMk_surjective _ x
  rw [quotientChar_mk, qModMap_mk, liftWave_mk (addOrderOf_nsmul_eq_zero r)]

lemma ram_moment_le {q : ℕ} (hq : 0 < q) (S : Finset (Fr K)) (hS : ∀ r ∈ S, q • r = 0) :
    ∑ r ∈ S, ‖ram r‖ ^ 3 ≤ moment (QMod (q:𝓞 K)) := by
  have : Finite (QMod (q:𝓞 K)) := finite_qMod (Nat.cast_ne_zero.mpr hq.ne')
  let e := fun r : S => quotientChar q r.val (hS r.val r.property)
  have hi : Function.Injective e :=
    fun r s he => Subtype.ext (quotientChar_inj (hS r.val r.property) (hS s.val s.property) he)
  rw [moment_eq, ← sum_attach]
  apply sum_injected _ _ _ (fun _ => by positivity) e hi.injOn
  intro r _
  dsimp only [e]
  rw [mean_quotientChar hq]

end Ramanujan

section
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]

/-- Embed every frequency in a common finite quotient. The bound is independent
of the choice of frequencies and of the size of that quotient. -/
theorem ram_cube_sum_le (hp : p % 2 = 1)
    (S : Finset (Fr K)) (hord : ∀ r ∈ S, 0 < addOrderOf r) :
    ∑ r ∈ S, ‖ram r‖^3 ≤ (39/20:ℝ) := by
  let q := ∏ r ∈ S, addOrderOf r
  have hq : 0 < q := prod_pos hord
  have hS (r : Fr K) (hr : r ∈ S) : q • r = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_prod_of_mem addOrderOf hr)
  have hne : spanI (q:𝓞 K) ≠ 0 := mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr hq.ne')
  exact (Ramanujan.ram_moment_le hq S hS).trans (Ramanujan.cyclo_moment hp hne)

/-- The nonprincipal terms have total absolute mass strictly below one. -/
theorem singular_norm_sub_one (hp : p % 2 = 1)
    (S : Finset (Fr K)) (hs : 0 ∈ S) (hord : ∀ r ∈ S, 0 < addOrderOf r) (z : 𝓞 K) :
    ‖(∑ r ∈ S, (ram r)^3 * wave r (-z)) - 1‖ ≤ (19/20:ℝ) := by
  have h := ram_cube_sum_le hp S hord
  rw [← add_sum_erase _ _ hs, ram_zero, norm_one, one_pow] at h
  rw [← add_sum_erase _ _ hs, ram_zero, wave_zero_left, one_pow, one_mul, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul, norm_pow, norm_wave, mul_one]
  linarith

/-- The principal frequency dominates any finite subsum containing it. -/
theorem singular_lower (hp : p % 2 = 1)
    (S : Finset (Fr K)) (hs : 0 ∈ S) (hord : ∀ r ∈ S, 0 < addOrderOf r) (z : 𝓞 K) :
    (1/20:ℝ) ≤ (∑ r ∈ S, (ram r)^3 * wave r (-z)).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (singular_norm_sub_one hp S hs hord z))).1
  rw [Complex.sub_re, Complex.one_re] at h
  linarith

end

end CMGoldNine
end

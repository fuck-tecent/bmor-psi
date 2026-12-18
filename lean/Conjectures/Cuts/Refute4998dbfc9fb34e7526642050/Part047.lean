import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part046

open MvPolynomial
open PowerSeries

namespace Ac322
open Filter MvPolynomial
namespace QValueAux
variable (u : Ultrafilter ℕ) (A : Finset (Ultra u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rep (p : MvPolynomial (A ⊕ Fin 4) ℤ) : Prop :=
  ∃ (P : ℕ → RP) (v : ℕ → Quad → ℤ) (d : ℕ),
    (∀ t : Track, q u (fun i => (v i (t i) : ℚ)) = aeval (valAt u A t) p) ∧
    ∀ᶠ i in u, (P i).totalDegree ≤ d ∧
      ∀ x : Quad, (∀ j, x j ≤ i) → pe (P i) x = (v i x : ℝ) ∧ |v i x| ≤ (i : ℤ)^d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repC (hu : (u : Filter ℕ) ≤ atTop) (z : ℤ) : Rep u A (C z) := by
  refine ⟨fun _ => C (z : ℝ), fun _ _ => z, 1, ?_, ?_⟩
  · intro t
    rw [aeval_C]
    exact map_intCast (q u) z
  · filter_upwards [(eventually_ge_atTop z.natAbs).filter_mono hu] with i hi
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun x _ => ⟨by rw [pe, eval_C], ?_⟩⟩
    rw [pow_one, ← Int.natCast_natAbs]
    exact_mod_cast hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repX (hA : Good u A) (a : A ⊕ Fin 4) : Rep u A (X a) := by
  cases a with
  | inl a =>
    obtain ⟨f, hf, ha⟩ := hA.2 a.val a.property
    refine ⟨fun i => C (f i : ℝ), fun i _ => (f i : ℤ), 1, ?_, ?_⟩
    · intro t
      simp only [aeval_X, Int.cast_natCast]
      exact ha
    · filter_upwards [hf] with i hi
      refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun x _ => ?_⟩
      simp only [pe, eval_C, Int.cast_natCast, pow_one, abs_of_nonneg (Int.natCast_nonneg _)]
      exact ⟨True.intro, by exact_mod_cast hi⟩
  | inr j =>
    refine ⟨fun _ => X j, fun _ x => (x j : ℤ), 1, ?_, ?_⟩
    · intro t
      simp only [aeval_X, Int.cast_natCast]
      rfl
    · filter_upwards with i
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [pe, eval_X, Int.cast_natCast, pow_one, abs_of_nonneg (Int.natCast_nonneg _)]
      exact ⟨True.intro, by exact_mod_cast hx j⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repAdd (hu : (u : Filter ℕ) ≤ atTop) {p r : MvPolynomial (A ⊕ Fin 4) ℤ}
    (hp : Rep u A p) (hr : Rep u A r) : Rep u A (p + r) := by
  obtain ⟨P, v, d, hv, hP⟩ := hp
  obtain ⟨R, w, e, hw, hR⟩ := hr
  refine ⟨fun i => P i + R i, fun i x => v i x + w i x, max d e + 1, ?_, ?_⟩
  · intro t
    rw [map_add, ← hv t, ← hw t, ← map_add]
    simp only [Int.cast_add]
    rfl
  · filter_upwards [hP, hR, (eventually_ge_atTop 2).filter_mono hu] with i hi hj hi2
    refine ⟨(totalDegree_add _ _).trans ((max_le_max hi.1 hj.1).trans (Nat.le_succ _)), ?_⟩
    intro x hx
    obtain ⟨hxv, hvd⟩ := hi.2 x hx
    obtain ⟨hxw, hwe⟩ := hj.2 x hx
    constructor
    · unfold pe at hxv hxw ⊢
      rw [map_add, hxv, hxw, Int.cast_add]
    · have hi1 : (1 : ℤ) ≤ i := by omega
      calc
        _ ≤ |v i x| + |w i x| := abs_add_le _ _
        _ ≤ (i : ℤ)^(max d e) + (i : ℤ)^(max d e) :=
          (add_le_add) (hvd.trans (pow_le_pow_right₀ hi1 (le_max_left _ _)))
            (hwe.trans (pow_le_pow_right₀ hi1 (le_max_right _ _)))
        _ = (i : ℤ)^(max d e) * 2 := (mul_two _).symm
        _ ≤ (i : ℤ)^(max d e + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repMul {p r : MvPolynomial (A ⊕ Fin 4) ℤ}
    (hp : Rep u A p) (hr : Rep u A r) : Rep u A (p * r) := by
  obtain ⟨P, v, d, hv, hP⟩ := hp
  obtain ⟨R, w, e, hw, hR⟩ := hr
  refine ⟨fun i => P i * R i, fun i x => v i x * w i x, d + e, ?_, ?_⟩
  · intro t
    rw [map_mul, ← hv t, ← hw t, ← map_mul]
    simp only [Int.cast_mul]
    rfl
  · filter_upwards [hP, hR] with i hi hj
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hi.1 hj.1), ?_⟩
    intro x hx
    obtain ⟨hxv, hvd⟩ := hi.2 x hx
    obtain ⟨hxw, hwe⟩ := hj.2 x hx
    constructor
    · unfold pe at hxv hxw ⊢
      rw [map_mul, hxv, hxw, Int.cast_mul]
    · rw [abs_mul, pow_add]
      exact mul_le_mul hvd hwe (abs_nonneg _) (by positivity)
end QValueAux
open QValueAux in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem QValue (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (A : Finset (Ultra u)) (hA : Good u A) (p : MvPolynomial (A ⊕ Fin 4) ℤ) :
    ∃ (P : ℕ → RP) (v : ℕ → Quad → ℚ) (d : ℕ),
      (∀ t : Track, q u (fun i => v i (t i)) = aeval (valAt u A t) p) ∧
      ∀ᶠ i in u, (P i).totalDegree ≤ d ∧
        ∀ x : Quad, (∀ j, x j ≤ i) → pe (P i) x = (v i x : ℝ) ∧
          (v i x = 0 ∨ (1 ≤ |v i x| ∧ |v i x| ≤ (i : ℚ)^d)) := by
  have hp : Rep u A p := by
    induction p using MvPolynomial.induction_on with
    | C z => exact repC u A hu z
    | add _ _ h k => exact repAdd u A hu h k
    | mul_X _ a h => exact repMul u A h (repX u A hA a)
  obtain ⟨P, v, d, hv, hP⟩ := hp
  refine ⟨P, fun i x => (v i x : ℚ), d, hv, ?_⟩
  filter_upwards [hP] with i hi
  refine ⟨hi.1, ?_⟩
  intro x hx
  obtain ⟨he, hb⟩ := hi.2 x hx
  refine ⟨by simpa using he, ?_⟩
  by_cases hz : v i x = 0
  · left
    simp [hz]
  · right
    exact ⟨by exact_mod_cast Int.one_le_abs hz, by exact_mod_cast hb⟩
end Ac322
namespace Ac322
open Filter MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cluster (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) : Cluster u := by
  classical
  intro A hA S hv hs
  obtain ⟨m, d, hm, hdm, hcm⟩ := richScale u hu S hs
  choose P v L heq hP using QValue u hu A hA
  let U (n : ℕ) (T : Finset Quad) := T ⊆ S n ∧ m n ≤ T.card
  let W (p : MvPolynomial (A ⊕ Fin 4) ℤ) (n : ℕ) (T : Finset Quad) :=
    ∀ x ∈ T, ∀ y ∈ T, (m n : ℚ) * |v p n x - v p n y| ≤ |v p n x|
  have stage (F : Finset (MvPolynomial (A ⊕ Fin 4) ℤ)) :
      ∀ᶠ n in u, ∃ T, U n T ∧ ∀ p ∈ F, W p n T := by
    let D := F.sup L
    have hps : ∀ᶠ n in u, ∀ p ∈ F, (P p n).totalDegree ≤ L p ∧
        ∀ x : Quad, (∀ j, x j ≤ n) → pe (P p n) x = (v p n x : ℝ) ∧
          (v p n x = 0 ∨ (1 ≤ |v p n x| ∧ |v p n x| ≤ (n : ℚ)^L p)) :=
      (eventually_all_finset F).mpr fun p _ => hP p
    filter_upwards [hv, hps, hcm, hdm, (eventually_ge_atTop 1).filter_mono hu,
      hm.eventually (pack_scaled (↥F) D (d * D))] with n hn hp hc hd hpos hpack
    let R := fun p : F => P p n
    have deg (p : F) : (R p).totalDegree ≤ D :=
      (hp _ p.property).1.trans (Finset.le_sup p.property)
    have lim (x : Quad) (hx : x ∈ S n) (p : F) :
        pe (R p) x = 0 ∨ 1 ≤ |pe (R p) x| ∧ |pe (R p) x| ≤ (m n : ℝ)^(d * D) := by
      obtain ⟨ha, hb⟩ := (hp _ p.property).2 x (hn x hx).1
      dsimp only [R]
      rw [ha]
      rcases hb with hb | ⟨hl, hr⟩
      · exact Or.inl (by simp [hb])
      refine Or.inr ⟨by exact_mod_cast hl, ?_⟩
      have hl' : n ^ L p ≤ m n ^ (d * D) := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_right hpos (show L p ≤ D from Finset.le_sup p.property)).trans
          (Nat.pow_le_pow_left hd D)
      have hx' : |(v p n x : ℝ)| ≤ (n : ℝ)^L p := by exact_mod_cast hr
      exact hx'.trans (by exact_mod_cast hl')
    obtain ⟨T, ht, ht', hx⟩ := hpack (S n) R deg lim hc
    refine ⟨T, ⟨ht, ht'⟩, ?_⟩
    intro p hp' x hx' y hy'
    have hxy := hx x hx' y hy' ⟨p, hp'⟩
    change (m n : ℝ) * |pe (P p n) x - pe (P p n) y| ≤ |pe (P p n) x| at hxy
    rw [((hp p hp').2 _ (hn x (ht hx')).1).1, ((hp p hp').2 _ (hn y (ht hy')).1).1] at hxy
    exact_mod_cast hxy
  obtain ⟨T, hT, hW⟩ := simultaneous u hu U W stage
  refine ⟨T, m, d, hT.mono (fun n hn => hn.1), ?_, hdm, ?_⟩
  · refine ⟨d+1, ?_⟩
    filter_upwards [hT, hdm, hm.eventually (eventually_ge_atTop 2)] with i hi hl hm'
    refine lt_of_le_of_lt (hl.trans (Nat.pow_le_pow_left hi.2 d)) ?_
    rw [pow_succ]
    have htwo := hm'.trans hi.2
    exact lt_mul_of_one_lt_right (pow_pos (show 0 < (T i).card by omega) d) htwo
  · intro t s ht hs' p
    refine ⟨_, _, heq p t, heq p s, ?_⟩
    exact ((hW p).and (ht.and hs')).mono fun i hi => hi.1 _ hi.2.1 _ hi.2.2
end Ac322
namespace Geo322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def QuarticFree (L : Type) [Field L] : Prop :=
    ∀ y : Fin 4 → L, (∑ i, y i ^ 4) = 0 → ∀ i, y i = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SplitsConics {F L : Type} [Field F] [Field L] (φ : F →+* L) : Prop :=
    ∀ a b c d e g : F, ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      φ a * x ^ 2 + φ b * y ^ 2 + φ c * z ^ 2 + φ d * x * y + φ e * x * z + φ g * y * z = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Safe (F : Type) [Field F] : Prop :=
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (φ : F →+* L),
        QuarticFree L ∧ SplitsConics φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.free {F : Type} [Field F] (hf : Safe F) : QuarticFree F := by
  obtain ⟨L, _, _, φ, h, _⟩ := hf
  intro y hy i
  have hm : (∑ j, (φ (y j)) ^ 4) = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg φ hy
  exact (map_eq_zero_iff φ φ.injective).mp (h (φ ∘ y) hm i)
end Geo322
namespace LocalQuartic322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def P {R : Type*} [CommRing R] (a b : R) := a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residues : ∀ a b : ZMod 8,
    (P a b = 0 ∨ P a b = 1 ∨ P a b = 4) ∧
    (P a b ≠ 1 → 4 * (a + b) = 0) ∧
    4 * a * b * (a ^ 2 - b ^ 2) = 0 := by
  decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_residues {x y z : ZMod 8} (hx : x = 0 ∨ x = 1 ∨ x = 4)
    (hy : y = 0 ∨ y = 1 ∨ y = 4) (hz : z = 0 ∨ z = 1 ∨ z = 4) :
    1 + x + y + z ≠ 0 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parity8 (a b : Fin 4 → ZMod 8) (h : ∑ i, P (a i) (b i) = 0) (i : Fin 4) :
    4 * (a i + b i) = 0 := by
  apply (residues _ _).2.1
  intro hi
  let e := Equiv.swap (0 : Fin 4) i
  have he := (Equiv.sum_comp e (fun j => P (a j) (b j))).trans h
  rw [Fin.sum_univ_four, show e 0 = i by exact Equiv.swap_apply_left _ _, hi] at he
  exact three_residues (residues _ _).1 (residues _ _).1 (residues _ _).1 he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_of_parity8 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x)
    (a b : Fin 4 → R) (h : ∑ i, P (f (a i)) (f (b i)) = 0) (i : Fin 4) :
    2 ∣ a i + b i := by
  have he := parity8 (f ∘ a) (f ∘ b) h i
  obtain ⟨c, hc⟩ := hf (4 * (a i + b i)) (by simpa [map_ofNat] using he)
  exact ⟨c, mul_left_cancel₀ (show (4 : R) ≠ 0 by norm_num)
    (hc.trans (by ring))⟩
section Integral
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_of_sum (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x)
    (a b : Fin 4 → R) (h : ∑ i, P (a i) (b i) = 0) (i : Fin 4) :
    2 ∣ a i + b i := by
  refine even_of_parity8 f hf a b ?_ i
  simpa only [map_sum, P, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero]
    using congrArg f h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_pairs (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x)
    (a b : Fin 4 → R) (h : ∑ i, P (a i) (b i) = 0) (i : Fin 4) :
    2 ∣ a i ∧ 2 ∣ b i := by
  choose x hx using even_of_sum f hf a b h
  let y := fun j => b j - x j
  have he (j) : P (a j) (b j) = -4 * P (x j) (y j) := by
    have ha : a j = x j - y j := by
      dsimp [y]
      linear_combination hx j
    have hb : b j = x j + y j := by dsimp [y]; ring
    rw [ha, hb]
    unfold P
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  have hz : ∑ j, P (x j) (y j) = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hb : 2 ∣ b i := by
    have hh := even_of_sum f hf x y hz i
    rwa [show x i + y i = b i by dsimp [y]; ring] at hh
  exact ⟨by simpa using dvd_sub (show 2 ∣ a i + b i from ⟨_, hx i⟩) hb, hb⟩
omit [IsDomain R] [CharZero R] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem P_scale (a b c : R) : P (c * a) (c * b) = c ^ 4 * P a b := by
  unfold P
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_zero [WfDvdMonoid R] (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x)
    (hu : ¬IsUnit (2 : R)) (a b : Fin 4 → R) (h : ∑ i, P (a i) (b i) = 0)
    (i : Fin 4) : a i = 0 ∧ b i = 0 := by
  have hall (n : ℕ) : (2 : R) ^ n ∣ a i ∧ (2 : R) ^ n ∣ b i := by
    induction n generalizing a b with
    | zero => simp
    | succ n ih =>
      choose x hx using fun j => (even_pairs f hf a b h j).1
      choose y hy using fun j => (even_pairs f hf a b h j).2
      simp_rw [hx, hy, P_scale] at h
      rw [← Finset.mul_sum] at h
      have hz : ∑ j, P (x j) (y j) = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      rw [pow_succ', hx, hy]
      exact ⟨mul_dvd_mul_left _ (ih x y hz).1, mul_dvd_mul_left _ (ih x y hz).2⟩
  constructor
  · by_contra ha
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hu ha
    exact hn (hall (n + 1)).1
  · by_contra hb
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hu hb
    exact hn (hall (n + 1)).2
end Integral
section Fractions
variable {R K : Type*} [CommRing R] [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_P (f : R →+* K) (a b : R) : f (P a b) = P (f a) (f b) := by
  simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fraction_zero [IsDomain R] [CharZero R] [WfDvdMonoid R]
    [Algebra R K] [IsFractionRing R K]
    (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x) (hu : ¬IsUnit (2 : R))
    (a b : Fin 4 → K) (h : ∑ i, P (a i) (b i) = 0) (i : Fin 4) :
    a i = 0 ∧ b i = 0 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun j : Bool × Fin 4 => if j.1 then a j.2 else b j.2)
  have hd' : algebraMap R K (d : R) ≠ 0 := by
    intro he
    exact nonZeroDivisors.coe_ne_zero d
      (IsFractionRing.injective R K (he.trans (map_zero _).symm))
  have ex (j) : ∃ x, algebraMap R K x = algebraMap R K (d : R) * a j := by
    obtain ⟨x, hx⟩ := hd (true, j)
    exact ⟨x, by simpa [Algebra.smul_def] using hx⟩
  have ey (j) : ∃ y, algebraMap R K y = algebraMap R K (d : R) * b j := by
    obtain ⟨y, hy⟩ := hd (false, j)
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  choose x hx using ex
  choose y hy using ey
  have hz : ∑ j, P (x j) (y j) = 0 := by
    apply IsFractionRing.injective R K
    rw [map_sum, map_zero]
    simp_rw [map_P, hx, hy, P_scale]
    rw [← Finset.mul_sum, h, mul_zero]
  obtain ⟨ha, hb⟩ := integral_zero f hf hu x y hz i
  have ea := hx i
  have eb := hy i
  rw [ha, map_zero] at ea
  rw [hb, map_zero] at eb
  exact ⟨(mul_eq_zero.mp ea.symm).resolve_left hd', (mul_eq_zero.mp eb.symm).resolve_left hd'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_zero [IsDomain R] [CharZero R] [WfDvdMonoid R]
    [Algebra R K] [IsFractionRing R K]
    (f : R →+* ZMod 8) (hf : ∀ x, f x = 0 → 8 ∣ x) (hu : ¬IsUnit (2 : R))
    (z : Fin 4 → QuadraticAlgebra K (-1) 0) (h : ∑ i, z i ^ 4 = 0) (i : Fin 4) :
    z i = 0 := by
  have re4 (w : QuadraticAlgebra K (-1) 0) : (w ^ 4).re = P w.re w.im := by
    simp only [show 4 = 2 + 2 from rfl, pow_add, sq,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, P]
    ring
  have hs : ∑ j, P (z j).re (z j).im = 0 := by
    have he := congrArg QuadraticAlgebra.re h
    simpa only [Fin.sum_univ_four, QuadraticAlgebra.re_add, re4, QuadraticAlgebra.re_zero] using he
  obtain ⟨ha, hb⟩ := fraction_zero f hf hu (fun j => (z j).re) (fun j => (z j).im) hs i
  exact QuadraticAlgebra.ext ha hb
end Fractions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ker2 (x : ℤ_[2]) (h : PadicInt.toZModPow 3 x = 0) : 8 ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  norm_num at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padic_scalar_zero (a b : Fin 4 → ℚ_[2]) (h : ∑ i, P (a i) (b i) = 0) (i : Fin 4) :
    a i = 0 ∧ b i = 0 := by
  refine fraction_zero (PadicInt.toZModPow (p := 2) 3) ker2 ?_ a b h i
  simpa using (PadicInt.irreducible_p (p := 2)).not_isUnit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padic_no_sq : ¬IsSquare (-1 : ℚ_[2]) := by
  rintro ⟨s, hs⟩
  let a : Fin 4 → ℚ_[2] := ![s, 1, 1, 0]
  let b : Fin 4 → ℚ_[2] := ![1, 1, 1, 0]
  have hs2 : s ^ 2 = -1 := by rw [sq, ← hs]
  have hs4 : s ^ 4 = 1 := by rw [show 4 = 2 + 2 from rfl, pow_add, hs2]; ring
  have hz : ∑ i, P (a i) (b i) = 0 := by
    rw [Fin.sum_univ_four]
    change P s 1 + P (1 : ℚ_[2]) 1 + P 1 1 + P 0 0 = 0
    unfold P
    rw [hs4, hs2]
    ring
  exact one_ne_zero (show (1 : ℚ_[2]) = 0 from (padic_scalar_zero a b hz 0).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padic_zero (z : Fin 4 → QuadraticAlgebra ℚ_[2] (-1) 0)
    (h : ∑ i, z i ^ 4 = 0) (i : Fin 4) : z i = 0 := by
  refine quadratic_zero (PadicInt.toZModPow (p := 2) 3) ker2 ?_ z h i
  simpa using (PadicInt.irreducible_p (p := 2)).not_isUnit
end LocalQuartic322
namespace LocalConic322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_one (x : ℤ_[2]) (hx : PadicInt.toZModPow 3 x = 1) :
    ∃ s : ℤ_[2], s ^ 2 = x := by
  have hd : PadicInt.toZModPow 3 (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hd
  obtain ⟨v, hv⟩ := hd
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C x
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    have hn : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    have hc : ‖1 - x‖ < ‖(2 : ℤ_[2])‖ ^ 2 := by
      rw [hv, norm_mul, norm_pow, PadicInt.norm_p, hn]
      norm_num
      linarith [PadicInt.norm_le_one v]
    simpa [F, one_add_one_eq_two] using hc
  obtain ⟨s, hs, _⟩ := hensels_lemma hnorm
  exact ⟨s, sub_eq_zero.mp (by simpa [F] using hs)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residues8 : ∀ x y : ZMod 8, x * y = 1 →
    x = 1 ∨ x = -1 ∨ x = 3 ∨ x = -3 := by
  decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_scale (u : ℤ_[2]ˣ) :
    ∃ s : ℤ_[2], let c := (u : ℤ_[2]) * s ^ 2
                 c = 1 ∨ c = -1 ∨ c = 3 ∨ c = -3 := by
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have hu : f u * f ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hex : ∃ c : ℤ_[2], f c = f u ∧ (c = 1 ∨ c = -1 ∨ c = 3 ∨ c = -3) := by
    rcases residues8 _ _ hu with h | h | h | h
    · exact ⟨1, by rw [map_one, h], .inl rfl⟩
    · exact ⟨-1, by rw [map_neg, map_one, h], .inr (.inl rfl)⟩
    · exact ⟨3, by rw [map_ofNat, h], .inr (.inr (.inl rfl))⟩
    · exact ⟨-3, by rw [map_neg, map_ofNat, h], .inr (.inr (.inr rfl))⟩
  obtain ⟨c, he, hc⟩ := hex
  have hh : f (↑u⁻¹ * c) = 1 := by rw [map_mul, he, mul_comm, hu]
  obtain ⟨s, hs⟩ := lift_one _ hh
  exact ⟨s, by dsimp; rw [hs, ← mul_assoc, Units.mul_inv, one_mul]; exact hc⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalize {a : ℚ_[2]} (ha : a ≠ 0) :
    ∃ (u : ℤ_[2]ˣ) (t : ℚ_[2]), a * t ^ 2 = (u : ℚ_[2]) ∨
      a * t ^ 2 = 2 * (u : ℚ_[2]) := by
  have h : ‖a * (2 : ℚ_[2]) ^ (-a.valuation)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation ha]
    have hp := Padic.norm_p_zpow (p := 2) (-a.valuation)
    norm_num at hp ⊢
    rw [hp, inv_mul_cancel₀ (by positivity)]
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  refine ⟨PadicInt.mkUnits h, ?_⟩
  rw [PadicInt.mkUnits_eq]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := a.valuation.even_or_odd
  · refine ⟨(2 : ℚ_[2]) ^ (-k), .inl ?_⟩
    rw [hk, neg_add, zpow_add₀ h2, sq]
  · refine ⟨(2 : ℚ_[2]) ^ (-k), .inr ?_⟩
    calc
      _ = a * (2 : ℚ_[2]) ^ (-k + -k) := by rw [zpow_add₀ h2, sq]
      _ = a * (2 : ℚ_[2]) ^ (1 + -a.valuation) := by rw [show -k + -k = 1 + -a.valuation by omega]
      _ = _ := by rw [zpow_add₀ h2, zpow_one]; ring
section Extension
variable {E : Type*} [CommRing E] (f : ℚ_[2] →+* E) (i : E)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unsigned (hi : i ^ 2 = -1) (u : ℤ_[2]ˣ) :
    ∃ x : E, f (u : ℚ_[2]) * x ^ 2 = 1 ∨ f (u : ℚ_[2]) * x ^ 2 = 3 := by
  obtain ⟨s, hs⟩ := unit_scale u
  let g := f.comp (algebraMap ℤ_[2] ℚ_[2])
  have hx : g (↑u * s ^ 2) = f (u : ℚ_[2]) * g s ^ 2 := by
    rw [map_mul, map_pow]; rfl
  rcases hs with h | h | h | h
  · exact ⟨g s, .inl (by rw [← hx, h, map_one])⟩
  · exact ⟨g s * i, .inl (by rw [mul_pow, ← mul_assoc, ← hx, h, map_neg, map_one, hi]; ring)⟩
  · exact ⟨g s, .inr (by rw [← hx, h, map_ofNat])⟩
  · exact ⟨g s * i, .inr (by rw [mul_pow, ← mul_assoc, ← hx, h, map_neg, map_ofNat, hi]; ring)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Label (a : E) : Prop := a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale (hi : i ^ 2 = -1) {a : ℚ_[2]} (ha : a ≠ 0) :
    ∃ x : E, Label (f a * x ^ 2) := by
  obtain ⟨u, t, ht⟩ := normalize ha
  obtain ⟨y, hy⟩ := unsigned f i hi u
  refine ⟨f t * y, ?_⟩
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
  rcases ht with h | h
  · rw [h]
    rcases hy with he | he
    · exact .inl he
    · exact .inr (.inr (.inl he))
  · rw [h, map_mul, map_ofNat, mul_assoc]
    rcases hy with he | he
    · exact .inr (.inl (by rw [he, mul_one]))
    · exact .inr (.inr (.inr (by rw [he]; ring)))
variable [CharZero E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair (hi : i ^ 2 = -1) {b c : E} (hb : Label b) (hc : Label c) :
    ∃ x y z : E, (x ≠ 0 ∨ b * y ^ 2 ≠ 0) ∧ x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  rcases hb with rfl | hb
  · exact ⟨1, i, 0, .inl one_ne_zero, by rw [hi]; ring⟩
  rcases hc with rfl | hc
  · exact ⟨1, 0, i, .inl one_ne_zero, by rw [hi]; ring⟩
  by_cases he : b = c
  · have hn : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> norm_num
    exact ⟨0, 1, i, .inr (by simpa using hn), by rw [hi, he]; ring⟩
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  · exact (he rfl).elim
  · exact ⟨1, 1, i, .inl one_ne_zero, by rw [hi]; ring⟩
  · exact ⟨2, 1, i, .inl (by norm_num), by rw [hi]; ring⟩
  · exact ⟨1, i, 1, .inl one_ne_zero, by rw [hi]; ring⟩
  · exact (he rfl).elim
  · exact ⟨3, i, i, .inl (by norm_num), by rw [hi]; ring⟩
  · exact ⟨2, i, 1, .inl (by norm_num), by rw [hi]; ring⟩
  · exact ⟨3, i, i, .inl (by norm_num), by rw [hi]; ring⟩
  · exact (he rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_one (hi : i ^ 2 = -1) {b c : ℚ_[2]} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ x y z : E, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 + f b * y ^ 2 + f c * z ^ 2 = 0 := by
  obtain ⟨s, hs⟩ := scale f i hi hb
  obtain ⟨t, ht⟩ := scale f i hi hc
  obtain ⟨x, y, z, hn, h⟩ := pair i hi hs ht
  refine ⟨x, s * y, t * z, ?_, by rwa [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]⟩
  refine hn.imp_right fun hy hsy => hy ?_
  rw [mul_assoc, ← mul_pow, hsy]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal (hi : i ^ 2 = -1) (a b c : ℚ_[2]) :
    ∃ x y z : E, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      f a * x ^ 2 + f b * y ^ 2 + f c * z ^ 2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, 0, .inl one_ne_zero, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨0, 1, 0, .inr (.inl one_ne_zero), by simp [hb]⟩
  by_cases hc : c = 0
  · exact ⟨0, 0, 1, .inr (.inr one_ne_zero), by simp [hc]⟩
  obtain ⟨x, y, z, hn, h⟩ := diagonal_one f i hi (div_ne_zero hb ha) (div_ne_zero hc ha)
  refine ⟨x, y, z, hn.imp_right Or.inl, ?_⟩
  have hm (d : ℚ_[2]) : f a * f (d / a) = f d := by rw [← map_mul, mul_div_cancel₀ _ ha]
  have hz := congrArg (f a * ·) h
  rwa [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hm, hm, mul_zero] at hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ternary (a b c d e g x y z : E) : E :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + g * y * z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Soluble (a b c d e g : E) : Prop :=
  ∃ x y z : E, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ ternary a b c d e g x y z = 0
omit [CharZero E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shear (a b c g p q : E)
    (h : Soluble a (b - a * p ^ 2) (c - a * q ^ 2) 0 0 (g - 2 * a * p * q)) :
    Soluble a b c (2 * a * p) (2 * a * q) g := by
  obtain ⟨x, y, z, hn, h⟩ := h
  refine ⟨x - p * y - q * z, y, z, ?_, ?_⟩
  · by_contra! hz
    obtain ⟨hx, rfl, rfl⟩ := hz
    simp_all
  · unfold ternary at *
    linear_combination h
omit [CharZero E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shear_last (a b c r : E) (h : Soluble a b (c - b * r ^ 2) 0 0 0) :
    Soluble a b c 0 0 (2 * b * r) := by
  obtain ⟨x, y, z, hn, h⟩ := h
  refine ⟨x, y - r * z, z, ?_, ?_⟩
  · by_contra! hz
    obtain ⟨rfl, hy, rfl⟩ := hz
    simp_all
  · unfold ternary at *
    linear_combination h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem last_pair (hi : i ^ 2 = -1) (a b c g : ℚ_[2]) :
    Soluble (f a) (f b) (f c) 0 0 (f g) := by
  by_cases hb : b = 0
  · exact ⟨0, 1, 0, .inr (.inl one_ne_zero), by simp [ternary, hb]⟩
  let r := g / (2 * b)
  have hr : 2 * b * r = g := mul_div_cancel₀ g (mul_ne_zero two_ne_zero hb)
  rw [← hr, map_mul, map_mul, map_ofNat]
  apply shear_last
  obtain ⟨x, y, z, hn, h⟩ := diagonal f i hi a b (c - b * r ^ 2)
  exact ⟨x, y, z, hn, by simpa [ternary, map_sub, map_mul, map_pow] using h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic (hi : i ^ 2 = -1) (a b c d e g : ℚ_[2]) :
    Soluble (f a) (f b) (f c) (f d) (f e) (f g) := by
  by_cases ha : a = 0
  · exact ⟨1, 0, 0, .inl one_ne_zero, by simp [ternary, ha]⟩
  let p := d / (2 * a)
  let q := e / (2 * a)
  have hp : 2 * a * p = d := mul_div_cancel₀ d (mul_ne_zero two_ne_zero ha)
  have hq : 2 * a * q = e := mul_div_cancel₀ e (mul_ne_zero two_ne_zero ha)
  rw [← hp, ← hq, map_mul, map_mul, map_ofNat, map_mul, map_mul, map_ofNat]
  apply shear
  have h := last_pair f i hi a (b - a * p ^ 2) (c - a * q ^ 2) (g - 2 * a * p * q)
  rw [map_sub, map_mul, map_pow, map_sub, map_mul, map_pow, map_sub, map_mul, map_mul,
    map_mul, map_ofNat] at h
  exact h
end Extension
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev L := QuadraticAlgebra ℚ_[2] (-1) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem omega_sq : (QuadraticAlgebra.omega : L) ^ 2 = -1 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_diagonal (a b c : ℚ_[2]) :
    ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      algebraMap ℚ_[2] L a * x ^ 2 + algebraMap ℚ_[2] L b * y ^ 2 +
        algebraMap ℚ_[2] L c * z ^ 2 = 0 :=
  diagonal (algebraMap ℚ_[2] L) _ omega_sq a b c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_conic (a b c d e g : ℚ_[2]) :
    ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ternary (algebraMap ℚ_[2] L a) (algebraMap ℚ_[2] L b) (algebraMap ℚ_[2] L c)
        (algebraMap ℚ_[2] L d) (algebraMap ℚ_[2] L e) (algebraMap ℚ_[2] L g) x y z = 0 :=
  conic (algebraMap ℚ_[2] L) _ omega_sq a b c d e g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_conic (a b c d e g : ℚ) :
    ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ternary (algebraMap ℚ L a) (algebraMap ℚ L b) (algebraMap ℚ L c)
        (algebraMap ℚ L d) (algebraMap ℚ L e) (algebraMap ℚ L g) x y z = 0 := by
  let j := algebraMap ℚ ℚ_[2]
  rw [RingHom.ext_rat (algebraMap ℚ L) ((algebraMap ℚ_[2] L).comp j)]
  exact dyadic_conic (j a) (j b) (j c) (j d) (j e) (j g)
end LocalConic322
namespace Geo322
open Filter
section Transfer
variable {K : Type} [Field K] (u : Ultrafilter ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ultraMap (φ : ℚ →+* K) : Ac322.Ultra u →+* Germ (u : Filter ℕ) K where
  toFun := Germ.map φ
  map_zero' := by
    change ((φ 0 : K) : Germ (u : Filter ℕ) K) = ((0 : K) : Germ (u : Filter ℕ) K)
    rw [map_zero]
  map_one' := by
    change ((φ 1 : K) : Germ (u : Filter ℕ) K) = ((1 : K) : Germ (u : Filter ℕ) K)
    rw [map_one]
  map_add' a b := by
    refine Germ.inductionOn₂ a b ?_
    intro f g
    change (↑(fun n => φ (f n + g n)) : Germ (u : Filter ℕ) K) =
      ↑(fun n => φ (f n) + φ (g n))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add φ (f n) (g n))
  map_mul' a b := by
    refine Germ.inductionOn₂ a b ?_
    intro f g
    change (↑(fun n => φ (f n * g n)) : Germ (u : Filter ℕ) K) =
      ↑(fun n => φ (f n) * φ (g n))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul φ (f n) (g n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ultraFree (h : QuarticFree K) : QuarticFree (Germ (u : Filter ℕ) K) := by
  intro y hy j
  let q : (ℕ → K) →+* Germ (u : Filter ℕ) K := Germ.coeRingHom _
  have hs : Function.Surjective q := fun w => Germ.inductionOn w fun f => ⟨f, rfl⟩
  choose f hf using fun i => hs (y i)
  have he : q (∑ i, (f i) ^ 4) = q 0 := by
    rw [map_sum, map_zero]
    simp only [map_pow, hf, hy]
  have ev : ∀ᶠ n in u, (∑ i, (f i) ^ 4) n = 0 := Germ.coe_eq.mp he
  simp only [Finset.sum_apply, Pi.pow_apply] at ev
  rw [← hf j]
  change q (f j) = q 0
  exact Germ.coe_eq.mpr (ev.mono fun n hn => h (fun i => f i n) hn j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ultraSplits (φ : ℚ →+* K) (h : SplitsConics φ) :
    SplitsConics (ultraMap u φ) := by
  intro a b c d e g
  obtain ⟨A, rfl⟩ := Ac322.qs u a
  obtain ⟨B, rfl⟩ := Ac322.qs u b
  obtain ⟨C, rfl⟩ := Ac322.qs u c
  obtain ⟨D, rfl⟩ := Ac322.qs u d
  obtain ⟨E, rfl⟩ := Ac322.qs u e
  obtain ⟨G, rfl⟩ := Ac322.qs u g
  choose X Y Z hw using fun n => h (A n) (B n) (C n) (D n) (E n) (G n)
  refine ⟨↑X, ↑Y, ↑Z, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨hx, hy, hz⟩ := hn
    have ex : ∀ᶠ n in u, X n = 0 := Germ.coe_eq.mp hx
    have ey : ∀ᶠ n in u, Y n = 0 := Germ.coe_eq.mp hy
    have ez : ∀ᶠ n in u, Z n = 0 := Germ.coe_eq.mp hz
    obtain ⟨n, hx, hy, hz⟩ := (ex.and (ey.and ez)).exists
    exact (hw n).1.elim (· hx) fun h' => h'.elim (· hy) (· hz)
  · change (↑(fun n => φ (A n) * X n ^ 2 + φ (B n) * Y n ^ 2 + φ (C n) * Z n ^ 2 +
        φ (D n) * X n * Y n + φ (E n) * X n * Z n + φ (G n) * Y n * Z n) :
        Germ (u : Filter ℕ) K) = ↑(fun _ : ℕ => (0 : K))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (hw n).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safeTransfer [CharZero K] (φ : ℚ →+* K) (hf : QuarticFree K) (hs : SplitsConics φ)
    {F : Type} [Field F] (e : F →+* Ac322.Ultra u) : Safe F := by
  letI : CharZero (Germ (u : Filter ℕ) K) :=
    ⟨fun {m n} h => Nat.cast_injective (show (m : K) = n from Germ.const_inj.mp h)⟩
  refine ⟨Germ (u : Filter ℕ) K, inferInstance, inferInstance, (ultraMap u φ).comp e,
    ultraFree u hf, ?_⟩
  exact fun a b c d g k => ultraSplits u φ hs (e a) (e b) (e c) (e d) (e g) (e k)
end Transfer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe_of_embedding {F : Type} [Field F] (u : Ultrafilter ℕ)
    (e : F →+* Ac322.Ultra u) : Safe F := by
  letI : Fact (¬ IsSquare (-1 : ℚ_[2])) := ⟨LocalQuartic322.padic_no_sq⟩
  exact safeTransfer u (algebraMap ℚ LocalConic322.L)
    LocalQuartic322.padic_zero LocalConic322.rational_conic e
end Geo322
namespace Port322
noncomputable section ArcOne
namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial
noncomputable section
variable {F : Type} [Field F] {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Poly (N r : ℕ) (F : Type) [Field F] := MvPolynomial (Fin N × Fin r) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wt {N r : ℕ} (a : Fin N × Fin r) : ℕ := a.1.val + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Budget (O : V → ValuationSubring F) (h : V → F) : Prop where
  ne (v) : h v ≠ 0
  integral (v) : h v ∈ O v
  big (x : F) : ∃ (e : ℕ) (c : F), c ≠ 0 ∧
    ∀ v, h v ^ e * c ∈ O v ∧ h v ^ e * c * x ∈ O v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Test (O : V → ValuationSubring F) (h : V → F) (N r D : ℕ)
    (diag : V → Fin r → F) where
  images : V → Fin N × Fin r → Poly N r F
  images_hom (v a) : IsWeightedHomogeneous wt (images v a) (wt a)
  images_tri (v ℓ i j) (hji : j < i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0
  images_diag (v ℓ i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) = diag v i
  ι : Type
  boundary : Set ι
  coords : ι → ℕ → Poly N r F
  coords_hom (i n) (hn : n ≤ N) : IsWeightedHomogeneous wt (coords i n) n
  generates (A : Subalgebra F (Poly N r F))
    (gen : ∀ i n, n ≤ N → coords i n ∈ A) (a) : MvPolynomial.X a ∈ A
  coords_cost (i n) (hn : n ≤ N) (v d) :
    h v * (aeval (images v) (coords i n)).coeff d ∈ O v
  coords_local (v) : ∃ i ∈ boundary, ∃ b : F, b ≠ 0 ∧ coords i 0 = MvPolynomial.C b ∧
    ∀ n ≤ N, ∀ d, (aeval (images v) (coords i n)).coeff d / b ∈ O v
  arc (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] (x : Fin N × Fin r → E)
      (hx : x ≠ 0) (high : ∀ i n, n ≤ N → N < D * n → aeval x (coords i n) = 0) :
    ∃ t : E, ∀ i ∈ boundary, ∑ n ∈ Finset.range (N+1), aeval x (coords i n) * t ^ n = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiltrationDeterminantBound : Prop :=
  ∀ {F V : Type} [Field F] (O : V → ValuationSubring F) (h : V → F), Budget O h →
  ∀ (r D : ℕ) (diag : V → Fin r → F),
  (∀ N : ℕ, 0 < N → Nonempty (Test O h N r D diag)) →
  ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ c : F, c ≠ 0 ∧
    ∀ v, (h v * (∏ i, diag v i)^k)^m * c ∈ O v
end
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end ArcOne
end Port322
namespace Port322
noncomputable section ArcTwo
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Flow
open PowerSeries
variable {k F R I : Type} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra F R] [Fintype I]
  (D : I → Derivation k F F) (u : I → R⟦X⟧)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def coeffs : ℕ → F → R
  | 0, z => algebraMap F R z
  | n + 1, z =>
      (∑ i, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (u i) * (if p.2 ≤ n then coeffs p.2 (D i z) else 0)) *
        algebraMap F R ((n : F) + 1)⁻¹
termination_by n _ => n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def f (z : F) : R⟦X⟧ := mk (fun n => coeffs D u n z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_zero (z : F) : coeff 0 (f D u z) = algebraMap F R z := by
  rw [f, PowerSeries.coeff_mk, coeffs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_succ (z : F) (n : ℕ) :
    coeff (n + 1) (f D u z) =
      (∑ i, coeff n (u i * f D u (D i z))) * algebraMap F R ((n : F) + 1)⁻¹ := by
  rw [f, PowerSeries.coeff_mk, coeffs]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [ite_eq_left (by omega), f, PowerSeries.coeff_mk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_mul_congr {u v z w : R⟦X⟧} {n : ℕ}
    (hu : ∀ m ≤ n, coeff m u = coeff m v)
    (hz : ∀ m ≤ n, coeff m z = coeff m w) :
    coeff n (u * z) = coeff n (v * w) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hu _ (by omega), hz _ (by omega)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_add (x y : F) : f D u (x + y) = f D u x + f D u y := by
  ext n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases n with
    | zero => rw [map_add, f_zero, f_zero, f_zero, map_add]
    | succ n =>
      rw [map_add, f_succ, f_succ, f_succ, ← add_mul, ← Finset.sum_add_distrib]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← map_add, ← mul_add, map_add (D i)]
      exact coeff_mul_congr (fun _ _ => rfl) fun m hm => ih m (by omega) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_zero_arg : f D u 0 = 0 := by
  have h : f D u 0 + f D u 0 = f D u 0 + 0 := by
    rw [← f_add, add_zero, add_zero]
  exact add_left_cancel h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_base (a : k) :
    f D u (algebraMap k F a) = PowerSeries.C (algebraMap F R (algebraMap k F a)) := by
  ext n
  cases n with
  | zero => rw [f_zero]; simp
  | succ n =>
    rw [f_succ]
    simp [f_zero_arg]
variable [CharZero F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coeff_shift (F : Type) [Field F] [CharZero F] [Algebra F R]
    (n : ℕ) (x : R⟦X⟧) :
    coeff (n + 1) x = coeff n (d⁄dX x) * algebraMap F R ((n : F) + 1)⁻¹ := by
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := congrArg (algebraMap F R) (mul_inv_cancel₀ hn)
  rw [map_mul, map_add, map_one, map_natCast] at h
  rw [PowerSeries.coeff_derivative, mul_assoc, h, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_deriv (z : F) : d⁄dX (f D u z) = ∑ i, u i * f D u (D i z) := by
  ext n
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := congrArg (algebraMap F R) (inv_mul_cancel₀ hn)
  rw [map_mul, map_add, map_one, map_natCast] at h
  rw [PowerSeries.coeff_derivative, f_succ, map_sum, mul_assoc, h, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma f_mul (x y : F) : f D u (x * y) = f D u x * f D u y := by
  ext n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases n with
    | zero =>
      rw [f_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, f_zero, f_zero]
    | succ n =>
      rw [f_succ, coeff_shift F n, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        f_deriv, f_deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, f_add,
        mul_left_comm (f D u x), mul_left_comm (f D u y), ← mul_add]
      refine coeff_mul_congr (fun _ _ => rfl) fun m hm => ?_
      rw [map_add, map_add, ih m (by omega) x, ih m (by omega) y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def run : F →+* R⟦X⟧ where
  toFun := f D u
  map_one' := by simpa using f_base D u 1
  map_zero' := f_zero_arg D u
  map_add' := f_add D u
  map_mul' := f_mul D u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma start (z : F) : coeff 0 (run D u z) = algebraMap F R z := f_zero D u z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step (z : F) (n : ℕ) :
    coeff (n + 1) (run D u z) =
      (∑ i, coeff n (u i * run D u (D i z))) * algebraMap F R ((n : F) + 1)⁻¹ :=
  f_succ D u z n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base (a : k) :
    run D u (algebraMap k F a) = PowerSeries.C (algebraMap F R (algebraMap k F a)) :=
  f_base D u a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deriv (z : F) : d⁄dX (run D u z) = ∑ i, u i * run D u (D i z) := f_deriv D u z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_run {T : Type} [CommRing T] [Algebra F T] (φ : R →ₐ[F] T) (z : F) :
    map φ.toRingHom (run D u z) = run D (fun i => map φ.toRingHom (u i)) z := by
  ext n
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [PowerSeries.coeff_map, start, start]; exact φ.commutes z
    | succ n =>
      have e a : φ.toRingHom (algebraMap F R a) = algebraMap F T a := φ.commutes a
      rw [PowerSeries.coeff_map, step, step, map_mul, map_sum, e]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← PowerSeries.coeff_map, map_mul]
      exact coeff_mul_congr (fun _ _ => rfl) (fun m hm => ih m (by omega) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma change_frame (E : I → Derivation k F F) (v : I → R⟦X⟧) (b : I → I → F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z) (N : ℕ)
    (hu : ∀ i n, n < N → coeff n (u i) =
      coeff n (∑ j, v j * run E v (b i j))) (z : F)
    (n : ℕ) (hn : n ≤ N) :
    coeff n (run D u z) = coeff n (run E v z) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [start, start]
    | succ n =>
      rw [step, step]
      refine congrArg (· * _) ?_
      calc
        _ = ∑ i, coeff n ((∑ j, v j * run E v (b i j)) * run E v (D i z)) := by
          exact Finset.sum_congr rfl fun i _ =>
            coeff_mul_congr (fun m hm => hu i m (by omega))
              (fun m hm => ih m (by omega) _ (by omega))
        _ = _ := by
          simp only [hE, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul, mul_assoc]
          rw [Finset.sum_comm]
end OAI.NumberTheory.Vojta.Geometry.Arc.Flow
end ArcTwo
noncomputable section ArcThree
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Jet
open HeightFiltration PowerSeries
variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
section
variable (F : Type) [Field F] (N : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slot (i : Fin (r + 1)) : (Poly N (r + 1) F)⟦X⟧ :=
  mk fun n => if h : n < N then MvPolynomial.X (⟨n, h⟩, i) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def input (i : Fin r) := slot F N i.succ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scale (r : ℕ) : (Poly N (r + 1) F)⟦X⟧ := 1 + PowerSeries.X * slot F N 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma slot_coeff (i : Fin (r + 1)) {n : ℕ} (h : n < N) :
    coeff n (slot F N i) = MvPolynomial.X (⟨n, h⟩, i) := by
  rw [slot, PowerSeries.coeff_mk, dite_eq_left h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scale_zero : coeff 0 (scale F N r) = 1 := by
  simp [scale]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scale_succ {n : ℕ} (h : n < N) :
    coeff (n + 1) (scale F N r) = MvPolynomial.X (⟨n, h⟩, 0) := by
  simp [scale, PowerSeries.coeff_succ_X_mul, slot_coeff F N _ h]
end
variable (N : ℕ) (E : Fin r → Derivation k F F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def traj (z : F) := scale F N r * Flow.run E (input F N) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_zero (z : F) : coeff 0 (traj N E z) = MvPolynomial.C z := by
  rw [traj, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    scale_zero, one_mul, Flow.start]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_succ (z : F) (n : ℕ) :
    coeff (n + 1) (traj N E z) =
      coeff (n + 1) (Flow.run E (input F N) z) +
      coeff n (slot F N 0 * Flow.run E (input F N) z) := by
  rw [traj, scale, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_succ_X_mul]
omit [CharZero F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma slot_product_hom (i : Fin (r + 1))
    (f : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, IsWeightedHomogeneous wt (coeff m f) m) :
    IsWeightedHomogeneous wt (coeff n (slot F N i * f)) (n + 1) := by
  rw [PowerSeries.coeff_mul]
  refine .sum _ _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [show n + 1 = (p.1 + 1) + p.2 by omega]
  apply MvPolynomial.IsWeightedHomogeneous.mul _ (h _ (by omega))
  rw [slot, PowerSeries.coeff_mk]
  split
  · exact MvPolynomial.isWeightedHomogeneous_X F wt _
  · exact MvPolynomial.isWeightedHomogeneous_zero ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma run_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (Flow.run E (input F N) z)) n := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Flow.start]
      exact MvPolynomial.isWeightedHomogeneous_C wt _
    | succ n =>
      rw [Flow.step]
      exact (MvPolynomial.IsWeightedHomogeneous.sum _ _ (n + 1) (fun i _ =>
        slot_product_hom _ i.succ _ n fun m hm => ih m (by omega) _)).mul
        (MvPolynomial.isWeightedHomogeneous_C wt _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (traj N E z)) n := by
  cases n with
  | zero => rw [traj_zero]; exact MvPolynomial.isWeightedHomogeneous_C wt _
  | succ n =>
    rw [traj_succ]
    exact (run_hom ..).add (slot_product_hom _ _ _ _ (fun m _ => run_hom ..))
variable (b : Fin r → Fin r → F) (p : F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def image (a : Fin N × Fin (r + 1)) : Poly N (r + 1) F :=
  Fin.cases
    (coeff (a.1.val + 1) (traj N E p⁻¹) * MvPolynomial.C p)
    (fun i => ∑ j, coeff a.1.val (input F N j * Flow.run E (input F N) (b i j)))
    a.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_zero (ℓ : Fin N) :
    image N E b p (ℓ, 0) = coeff (ℓ.val + 1) (traj N E p⁻¹) * MvPolynomial.C p := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_succ (ℓ : Fin N) (i : Fin r) :
    image N E b p (ℓ, i.succ) =
      ∑ j, coeff ℓ.val (input F N j * Flow.run E (input F N) (b i j)) := by
  simp [image]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_hom (a : Fin N × Fin (r + 1)) :
    IsWeightedHomogeneous wt (image N E b p a) (wt a) := by
  obtain ⟨ℓ, i⟩ := a
  induction i using Fin.cases with
  | zero =>
    rw [image_zero]
    exact (traj_hom ..).mul (MvPolynomial.isWeightedHomogeneous_C wt p)
  | succ i =>
    rw [image_succ]
    exact .sum _ _ _ fun j _ => slot_product_hom _ j.succ _ _ fun m _ => run_hom ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma slot_linear (z : F) (i j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (slot F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i = j then z else 0 := by
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single (ℓ.val, 0)]
  · dsimp
    rw [slot_coeff F N i ℓ.isLt, Flow.start, MvPolynomial.coeff_X_mul']
    by_cases hij : i = j
    · subst i
      simp [MvPolynomial.algebraMap_eq]
    · simp [hij]
  · rintro ⟨m, n⟩ h hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    dsimp at *
    have hm : m < N := by omega
    have hml : ℓ ≠ ⟨m, hm⟩ := by
      intro he
      have : ℓ.val = m := congrArg Fin.val he
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [slot_coeff F N i hm, MvPolynomial.coeff_X_mul']
    simp [Ne.symm hml]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma input_linear (z : F) (i : Fin r) (j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (input F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i.succ = j then z else 0 :=
  slot_linear N E z i.succ j ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_diag (hp : p ≠ 0) (ℓ : Fin N) (i : Fin (r + 1)) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) =
      (Fin.cons 1 (fun j => b j j) : Fin _ → F) i := by
  induction i using Fin.cases with
  | zero =>
    rw [image_zero, Fin.cons_zero, mul_comm, MvPolynomial.coeff_C_mul,
      traj_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, slot_linear,
      Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp [input_linear, hp]
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    simp [input_linear]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_tri (hb : ∀ i j, j < i → b i j = 0)
    (ℓ : Fin N) (i j : Fin (r + 1)) (hji : j < i) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0 := by
  induction i using Fin.cases with
  | zero => simp at hji
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    induction j using Fin.cases with
    | zero => simp [input_linear]
    | succ j => simpa [input_linear] using hb i j (by simpa using hji)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma transport (hp : p ≠ 0) (D : Fin r → Derivation k F F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (z : F) (n : ℕ) (hn : n ≤ N) :
    aeval (image N E b p) (coeff n (traj N D z)) =
      MvPolynomial.C p * coeff n (traj N E (z / p)) := by
  let φ : Poly N (r + 1) F →ₐ[F] Poly N (r + 1) F := aeval (image N E b p)
  have hφ a : φ.toRingHom (MvPolynomial.X a) = image N E b p a :=
    MvPolynomial.aeval_X (R := F) ..
  have hs (m : ℕ) (hm : m ≤ n) :
      coeff m (map φ.toRingHom (scale F N r)) =
      coeff m (PowerSeries.C (MvPolynomial.C p) * traj N E p⁻¹) := by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
    cases m with
    | zero =>
      rw [scale_zero, map_one, traj_zero, ← map_mul, mul_inv_cancel₀ hp, map_one]
    | succ m =>
      rw [scale_succ _ _ (by omega), hφ, image_zero, mul_comm]
  change φ.toRingHom _ = _
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_C_mul, traj, traj, div_eq_inv_mul, map_mul,
    map_mul (Flow.run E _), ← mul_assoc (scale F N r), ← traj, ← mul_assoc, Flow.map_run]
  refine Flow.coeff_mul_congr hs fun m hm => ?_
  refine Flow.change_frame _ _ _ _ b hE N ?_ z m (hm.trans hn)
  intro i j hj
  rw [PowerSeries.coeff_map, input, slot_coeff _ _ _ hj, hφ, image_succ, map_sum]
end OAI.NumberTheory.Vojta.Geometry.Arc.Jet
end ArcThree
end Port322
namespace Port322
noncomputable section ArcFour
namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial
variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lattice (v : V) : Subring (Poly N r F) :=
  Subring.comap (MvPolynomial.aeval (T.images v)).toRingHom
    (MvPolynomial.map (O v).subtype).range
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_lattice {v : V} {p} :
    p ∈ T.lattice v ↔ ∀ d, (MvPolynomial.aeval (T.images v) p).coeff d ∈ O v := by
  change MvPolynomial.aeval (T.images v) p ∈ Set.range (MvPolynomial.map (O v).subtype) ↔ _
  generalize (MvPolynomial.aeval (T.images v)) p = q
  constructor
  · rintro ⟨q, rfl⟩ d
    rw [MvPolynomial.coeff_map]
    exact Subtype.property _
  · intro H
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, H d⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma c_mem {v : V} {x : F} (hx : x ∈ O v) : MvPolynomial.C x ∈ T.lattice v := by
  change MvPolynomial.aeval (T.images v) (MvPolynomial.C x) ∈ Set.range (MvPolynomial.map (O v).subtype)
  exact ⟨MvPolynomial.C ⟨x, hx⟩, by rw [MvPolynomial.map_C, aeval_C]; rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bounded (p : Poly N r F) : Prop :=
  ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
    h v ^ e * c ∈ O v ∧ MvPolynomial.C (h v ^ e * c) * p ∈ T.lattice v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma uniformlyBounded (s : Finset (Poly N r F)) (hs : ∀ p ∈ s, T.Bounded p) :
    ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
      h v ^ e * c ∈ O v ∧ ∀ p ∈ s, MvPolynomial.C (h v ^ e * c) * p ∈ T.lattice v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, one_ne_zero, fun v => ⟨by simp, by simp⟩⟩
  | @insert p s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨a, c, nc, hc⟩ := hs.1
    obtain ⟨b, d, nd, hd⟩ := ih hs.2
    refine ⟨a+b, c*d, mul_ne_zero nc nd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, Finset.forall_mem_insert]
    refine ⟨mul_mem (hc v).1 (hd v).1, ?_, ?_⟩
    · rw [mul_comm (MvPolynomial.C _), mul_assoc]
      exact mul_mem (T.c_mem (hd v).1) (hc v).2
    · intro q hq
      rw [mul_assoc]
      exact mul_mem (T.c_mem (hc v).1) ((hd v).2 q hq)
variable (B : Budget O h)
include B in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bounded_c (x : F) : T.Bounded (MvPolynomial.C x) := by
  obtain ⟨e, c, hc, hx⟩ := B.big x
  refine ⟨e, c, hc, fun v => ⟨(hx v).1, ?_⟩⟩
  rw [← map_mul]
  exact T.c_mem (hx v).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def boundedAlgebra (B : Budget O h) : Subalgebra F (Poly N r F) := {
  carrier := {p | T.Bounded p}
  one_mem' := by change T.Bounded _; simpa only [map_one] using T.bounded_c B 1
  zero_mem' := by change T.Bounded _; simpa only [map_zero] using T.bounded_c B 0
  algebraMap_mem' x := T.bounded_c B x
  , add_mem' {x y} hx hy := by
    classical
    obtain ⟨e, c, hc, H⟩ := T.uniformlyBounded {x, y} (by simpa using And.intro hx hy)
    refine ⟨e, c, hc, fun v => ⟨(H v).1, ?_⟩⟩
    rw [mul_add]
    exact add_mem ((H v).2 _ (by simp)) ((H v).2 _ (by simp))
  mul_mem' := by
    rintro x y ⟨a, c, hc, hx⟩ ⟨b, d, hd, hy⟩
    refine ⟨a+b, c*d, mul_ne_zero hc hd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, mul_mul_mul_comm (MvPolynomial.C _)]
    exact ⟨mul_mem (hx v).1 (hy v).1, mul_mem (hx v).2 (hy v).2⟩ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coords_mem (i : T.ι) (n : ℕ) (hn : n ≤ N) (v : V) :
    MvPolynomial.C (h v ^ 1) * T.coords i n ∈ T.lattice v := by
  simpa only [mem_lattice, map_mul, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, pow_one]
    using T.coords_cost i n hn v
include B in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded (p : Poly N r F) : T.Bounded p := by
  change p ∈ T.boundedAlgebra B
  induction p using MvPolynomial.induction_on with
  | C c => exact T.bounded_c B c
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha =>
    refine mul_mem ha (T.generates (T.boundedAlgebra B) (fun j n hn => ?_) i)
    refine ⟨1, 1, one_ne_zero, fun v => ?_⟩
    rw [mul_one]
    exact ⟨pow_mem (B.integral v) _, T.coords_mem _ _ hn v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma arc_hom {E : Type} [Field E] [IsAlgClosed E] (f : Poly N r F →+* E)
    (a : Fin N × Fin r) (ha : f (MvPolynomial.X a) ≠ 0)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : E, ∀ i ∈ T.boundary, ∑ n ∈ Finset.range (N+1), f (T.coords i n) * t ^ n = 0 := by
  let := (f.comp MvPolynomial.C).toAlgebra
  let g : Poly N r F →ₐ[F] E := {f with commutes' := fun _ => rfl}
  have nx : g ∘ MvPolynomial.X ≠ 0 := fun e => ha (congrFun e a)
  have H := T.arc E _ nx
  rw [← aeval_unique g] at H
  exact H high
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma component_mul {i : ℕ} {p : (Poly N r F)} (hp : p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) i) (q : (Poly N r F)) (n : ℕ) :
    weightedHomogeneousComponent wt n (p * q) = p * (if i ≤ n then weightedHomogeneousComponent wt (n-i) q else 0) := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  rw [mul_ite, mul_zero]
  simp only [← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lattice_component {v : V} {p} (hp : p ∈ T.lattice v) (n : ℕ) :
    weightedHomogeneousComponent wt n p ∈ T.lattice v := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  have comm (q : (Poly N r F)) : MvPolynomial.aeval (T.images v) (weightedHomogeneousComponent wt n q) = weightedHomogeneousComponent wt n (MvPolynomial.aeval (T.images v) q) := by
    let g : (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) →+*ᵍ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) := ⟨(MvPolynomial.aeval (T.images v)).toRingHom,
      fun h => OAI.NumberTheory.ABC.Homogeneous.aeval h (T.images_hom v)⟩
    simp only [← weightedDecomposition.decompose'_apply]
    exact g.map_directSumDecompose (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) (weightedHomogeneousSubmodule F (wt (N := N) (r := r)))
  rw [T.mem_lattice] at *
  intro d
  rw [comm, MvPolynomial.coeff_weightedHomogeneousComponent]
  split_ifs
  · exact hp d
  · exact zero_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma projected_powers {K L : Type} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : IsAlgebraic K u) (nu : u ≠ 0) :
    ∃ π : L →ₗ[K] K, ∀ b : ℕ, ∃ m ≥ b, π (u^m) ≠ 0 := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨π, fun b => ?_⟩
  by_contra! z
  have mem : (u^b)⁻¹ ∈ Algebra.adjoin K {u} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu]
    exact show (u^b)⁻¹ ∈ IntermediateField.adjoin K {u}
      from inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self K u) _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨p, hp⟩ := mem
  have vanish (q : Polynomial K) : π (Polynomial.aeval u q * u^b) = 0 := by
    induction q using Polynomial.induction_on' with
    | add _ _ ih jh => rw [map_add, add_mul, map_add, ih, jh, zero_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_assoc, ← pow_add, ← Algebra.smul_def, map_smul,
        z _ (Nat.le_add_left ..), smul_zero]
  specialize vanish p
  have e : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  change Polynomial.aeval u p = _ at hp
  rw [hp, inv_mul_cancel₀ (pow_ne_zero _ nu), e] at vanish
  exact one_ne_zero vanish
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma root_data {K : Type} [Field K]
    (f : (Poly N r F) →+* K) (a : Fin N × Fin r) (ha : f (MvPolynomial.X a) ≠ 0) (v₀ : V)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : AlgebraicClosure K, t ≠ 0 ∧ ∀ v : V,
      ∃ p : ℕ → (Poly N r F), (∀ i < N, p i ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) (i+1) ∧ p i ∈ T.lattice v) ∧
        ∑ i ∈ Finset.range N, algebraMap K (AlgebraicClosure K) (f (p i)) * t^(i+1) = 1 := by
  let g := (algebraMap K (AlgebraicClosure K)).comp f
  obtain ⟨t, ht⟩ := T.arc_hom g a ((map_ne_zero (algebraMap K _)).mpr ha)
    (fun i n hn pn => by simp [g, high i n hn pn])
  refine ⟨t, ?_, ?_⟩
  · rintro rfl
    obtain ⟨i, hi, b, hb, eq, -⟩ := T.coords_local v₀
    have e := ht i hi
    rw [Finset.sum_range_succ', pow_zero, mul_one, eq,
      Finset.sum_eq_zero (by simp), zero_add] at e
    exact (map_ne_zero (g.comp MvPolynomial.C)).mpr hb e
  intro v
  obtain ⟨i, hi, b, hb, eq, L⟩ := T.coords_local v
  refine ⟨fun j => -(MvPolynomial.C b⁻¹ * T.coords i (j+1)), fun j hj => ⟨?_, ?_⟩, ?_⟩
  · exact ((T.coords_hom i _ hj).C_mul _).neg
  · apply neg_mem
    rw [T.mem_lattice, map_mul, aeval_C]
    change ∀ _, (MvPolynomial.C _ * _).coeff _ ∈ _
    intro d
    rw [MvPolynomial.coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact L _ hj d
  change (∑ j ∈ _, g _ * _) = _
  specialize ht i hi
  rw [Finset.sum_range_succ', eq, pow_zero, mul_one] at ht
  simp only [map_neg, map_mul, neg_mul, mul_assoc, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left ht, mul_neg, neg_neg, ← map_mul, ← map_mul,
    inv_mul_cancel₀ hb, map_one, map_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma power_rec {K L : Type} [Field K] [Field L] [Algebra K L]
    (π : L →ₗ[K] K) {t : L} (ht : t ≠ 0) (u : ℕ → K)
    (hu : ∑ i ∈ Finset.range N, algebraMap K L (u i) * t^(i+1) = 1)
    {m : ℕ} (hm : N ≤ m) :
    π (t⁻¹ ^ m) = ∑ i ∈ Finset.range N, u i * π (t⁻¹ ^ (m-(i+1))) := by
  calc
    _ = π (1 * t⁻¹ ^ m) := by rw [one_mul]
    _ = _ := by
      rw [← hu, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      congr 2
      have hi' : i+1 ≤ m := (Finset.mem_range.mp hi).trans_le hm
      exact (calc
        _ = t^(i+1) * t⁻¹ ^ ((i+1)+(m-(i+1))) := by rw [Nat.add_sub_cancel' hi']
        _ = _ := by rw [pow_add t⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma propagate {K : Type} [Field K] (f : (Poly N r F) →+* K) (a : ℕ → K)
    (v : V) (w : (Poly N r F))
    (p : ℕ → (Poly N r F)) (hp : ∀ i < N, p i ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) (i+1) ∧ p i ∈ T.lattice v)
    (recurr : ∀ m ≥ N, a m = ∑ i ∈ Finset.range N, f (p i) * a (m-(i+1)))
    (seed : ∀ m < N, ∃ q, f q = a m ∧ w*q ∈ T.lattice v)
    (m : ℕ) :
    ∃ q, f q = a m ∧ w*q ∈ T.lattice v ∧ ∀ n, n+N ≤ m → weightedHomogeneousComponent wt n q = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m N with hm | hm
    · obtain ⟨q, hq, hq'⟩ := seed m hm
      exact ⟨q, hq, hq', fun _ h => by omega⟩
    choose! q hq using ih
    refine ⟨∑ i ∈ Finset.range N, p i * q (m-(i+1)), ?_, ?_, ?_⟩
    · rw [map_sum, recurr m hm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [map_mul, (hq _ (by simp at hi; omega)).1]
    · rw [Finset.mul_sum]
      refine sum_mem (fun i hi => ?_)
      rw [mul_left_comm]
      exact mul_mem (hp i (Finset.mem_range.mp hi)).2
        (hq _ (by simp at hi; omega)).2.1
    · intro n hn
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi := Finset.mem_range.mp hi
      rw [component_mul (hp i hi).1]
      split
      · rw [(hq _ (by omega)).2.2 _ (by omega), mul_zero]
      · exact mul_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma c_mul_notMem {I : Ideal (Poly N r F)} {p : (Poly N r F)} {c : F}
    (hc : c ≠ 0) (hp : p ∉ I) : MvPolynomial.C c * p ∉ I := by
  intro hc'
  have t := I.mul_mem_left (MvPolynomial.C c⁻¹) hc'
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at t
  exact hp t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma c_mul_hom {p : (Poly N r F)} {n : ℕ} (hp : p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n) (c : F) : MvPolynomial.C c * p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n :=
  IsWeightedHomogeneous.C_mul hp c
include B in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cut [Nonempty V] (I : Ideal (Poly N r F)) (hom : let _gr := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r));
      I.IsHomogeneous (weightedHomogeneousSubmodule F (wt (N := N) (r := r))))
    (prime : I.IsPrime) (a : Fin N × Fin r) (ha : MvPolynomial.X a ∉ I) :
    ∃ (n e : ℕ) (p : (Poly N r F)), 0 < n ∧ N * e ≤ (D+1) * n ∧ p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n ∧ p ∉ I ∧
      ∀ v, ∃ q ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, q-p ∈ I ∧ MvPolynomial.C (h v ^ e) * q ∈ T.lattice v := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  classical
  by_cases hi : ∃ i n, n ≤ N ∧ N < D*n ∧ T.coords i n ∉ I
  · obtain ⟨i, n, hn, hn', hn''⟩ := hi
    have m := T.coords_hom i n hn
    refine ⟨n, 1, _, Nat.pos_of_ne_zero ?_, by rw [add_mul]; omega, m, hn'',
      fun v => ⟨_, m, by rw [sub_self]; exact zero_mem _, T.coords_mem _ _ hn v⟩⟩
    rintro rfl; simp at hn'
  push Not at hi
  let v₀ : V := Classical.ofNonempty
  let K := FractionRing ((Poly N r F) ⧸ I)
  let f := (algebraMap _ K).comp (Ideal.Quotient.mk I)
  have ker (p : (Poly N r F)) : f p = 0 ↔ p ∈ I := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ K),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨t, nt, pv⟩ := T.root_data f a (by exact fun h => ha ((ker _).mp h)) v₀
    (fun i n h h' => (ker _).mpr (hi i n h h'))
  obtain ⟨π, hπ⟩ := projected_powers (Algebra.IsAlgebraic.isAlgebraic (R := K) t⁻¹)
    (inv_ne_zero nt)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ((Poly N r F) ⧸ I)) (fun m : Fin N => π (t⁻¹ ^ m.val))
  let z := algebraMap _ K b.val
  have nz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr
    (nonZeroDivisors.ne_zero b.property)
  let u (m : ℕ) := π (t⁻¹ ^ m) * z
  have seed (m : Fin N) : ∃ q, f q = u m := by
    obtain ⟨q, hq⟩ := hb m
    rw [Algebra.smul_def, mul_comm] at hq
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨q, hq⟩
  choose seedPoly hseed using seed
  obtain ⟨e, c, nc, hc⟩ := T.uniformlyBounded (Finset.univ.image seedPoly)
    (fun p _ => T.bounded B p)
  obtain ⟨m, bm, hm⟩ := hπ (N*e+N)
  have loc (v : V) : ∃ q, f q = u m ∧ MvPolynomial.C (h v ^ e * c) * q ∈ T.lattice v ∧
      ∀ n, n + N ≤ m → weightedHomogeneousComponent wt n q = 0 := by
    obtain ⟨p, hp, hp'⟩ := pv v
    refine T.propagate f u v _ p hp ?_ ?_ m
    · intro j hj
      dsimp only [u]
      rw [power_rec π nt _ hp' hj, Finset.sum_mul]
      simp only [mul_assoc]
    · intro j hj
      exact ⟨_, hseed ⟨j, hj⟩, (hc v).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  obtain ⟨p, hp, -, low⟩ := loc v₀
  have nn : p ∉ I := by
    rw [← ker, hp]; exact mul_ne_zero hm nz
  rw [mem_iff_weightedHomogeneousComponent_mem _ _ hom] at nn
  obtain ⟨n, hn⟩ := not_forall.mp nn
  have bn : N*e < n := by
    by_contra! h
    exact hn ((low n (by omega)).symm ▸ zero_mem I)
  refine ⟨n, e, MvPolynomial.C c * weightedHomogeneousComponent wt n p, by omega, by rw [add_mul, one_mul]; omega,
    c_mul_hom (weightedHomogeneousComponent_mem ..) c, c_mul_notMem nc hn, fun v => ?_⟩
  obtain ⟨q, hq, L, -⟩ := loc v
  refine ⟨MvPolynomial.C c * weightedHomogeneousComponent wt n q, c_mul_hom (weightedHomogeneousComponent_mem ..) c, ?_, ?_⟩
  · rw [← mul_sub, ← map_sub]
    apply I.mul_mem_left
    apply weightedHomogeneousComponent_mem_of_mem _ _ hom
    rw [← ker, map_sub, hq, hp, sub_self]
  · rw [← mul_assoc, ← map_mul, ← weightedHomogeneousComponent_C_mul]
    exact T.lattice_component L _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Enough (I : Ideal (Poly N r F)) (n b : ℕ) : Prop :=
  ∀ U : Submodule F (Poly N r F), (∀ x ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, x ∈ I → x ∈ U) → ¬ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n ≤ U →
    ∃ p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, p ∉ U ∧
      ∃ e, N*e ≤ (D+1)*n + b ∧
        ∀ v, ∃ q ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, q-p ∈ U ∧ MvPolynomial.C (h v ^ e) * q ∈ T.lattice v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma step (I J : Ideal (Poly N r F)) (hom : let _gr := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r));
      I.IsHomogeneous (weightedHomogeneousSubmodule F (wt (N := N) (r := r)))) {p : (Poly N r F)} {m : ℕ}
    (hp : p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) m) (e : ℕ)
    (L : ∀ v, ∃ q ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) m, q-p ∈ I ∧ MvPolynomial.C (h v ^ e) * q ∈ T.lattice v)
    (ann : ∀ x ∈ J, p*x ∈ I) (n : ℕ) (b b₁ b₂ : ℕ)
    (hyp₁ : T.Enough (I ⊔ Ideal.span {p}) n b₁)
    (hyp₂ : ∀ k, n = m + k → T.Enough J k b₂)
    (hb₁ : b₁ ≤ b) (hb₂ : N*e + b₂ ≤ (D+1)*m + b) :
    T.Enough I n b := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  intro U hU hn
  by_cases h : ∀ x ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, x ∈ I ⊔ Ideal.span {p} → x ∈ U
  · obtain ⟨x, g, nx, a, ha, Lx⟩ := hyp₁ U h hn
    exact ⟨x, g, nx, a, by omega, Lx⟩
  push Not at h
  obtain ⟨x, hx, hx', nx⟩ := h
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  let k := n-m
  have ny := hU _ (weightedHomogeneousComponent_mem ..)
    (weightedHomogeneousComponent_mem_of_mem _ _ hom hy n)
  have nw : weightedHomogeneousComponent wt n (p*w) ∉ U := by
    intro hw
    have g := U.add_mem ny hw
    rw [← map_add, h, weightedHomogeneousComponent_eq_self hx] at g
    exact nx g
  rw [component_mul hp] at nw
  split at nw
  case isFalse => simp at nw
  have nk : n = m+k := by dsimp [k]; omega
  let W := U.comap (LinearMap.mulLeft F p)
  have gr {a b : (Poly N r F)} (ha : a ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) m) (hb : b ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) k) : a*b ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n :=
    nk.symm ▸ SetLike.mul_mem_graded ha hb
  obtain ⟨s, gs, ns, d, hd, Ls⟩ := hyp₂ k nk W
    (fun t gt ht => hU _ (gr hp gt) (ann t ht))
    (fun le => nw (le (show weightedHomogeneousComponent wt k w ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) k from weightedHomogeneousComponent_mem ..)))
  refine ⟨p*s, gr hp gs, ns, e+d, ?_, fun v => ?_⟩
  · conv_rhs => rw [nk, mul_add]
    rw [mul_add]; omega
  obtain ⟨p', gp', hp', lp'⟩ := L v
  obtain ⟨s', gs', hs', ls'⟩ := Ls v
  refine ⟨p'*s', gr gp' gs', ?_, ?_⟩
  · have z := U.add_mem
      (hU _ (gr (sub_mem gp' hp) gs') (I.mul_mem_right _ hp'))
      (show p*(s'-s) ∈ U from hs')
    rw [sub_mul, mul_sub, sub_add_sub_cancel] at z
    exact z
  · rw [pow_add, map_mul, mul_mul_mul_comm]
    exact mul_mem lp' ls'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma base (I : Ideal (Poly N r F)) (hx : ∀ a, MvPolynomial.X a ∈ I) (n : ℕ) :
    T.Enough I n 0 := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  intro U hU hn
  have pos (m : ℕ) (p : (Poly N r F)) (hp : IsWeightedHomogeneous wt p m) : m ≠ 0 → p ∈ I := by
    induction hp using OAI.NumberTheory.ABC.Homogeneous.induction_on_C_add_X with
    | zero => simp
    | C => simp
    | add _ _ _ _ _ i j => exact fun h => add_mem (i h) (j h)
    | mul_X => exact fun _ => I.mul_mem_left _ (hx _)
  have zn : n = 0 := by
    by_contra h
    exact hn (fun _ hp => hU _ hp (pos _ _ hp h))
  subst n
  have g : 1 ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) 0 := SetLike.one_mem_graded _
  have ne : 1 ∉ U := by
    intro one
    apply hn
    intro p hp
    rw [← weightedHomogeneousComponent_eq_self hp,
      weightedHomogeneousComponent_zero (w := wt) p (fun _ => Nat.succ_ne_zero _)]
    simpa only [Algebra.smul_def, mul_one] using! U.smul_mem (p.coeff 0) one
  exact ⟨1, g, ne, 0, by simp, fun v => ⟨1, g, by simp, by simp⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma enough [Nonempty V] (B : Budget O h)
    (I : Ideal (Poly N r F)) (hom : let _gr := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r));
      I.IsHomogeneous (weightedHomogeneousSubmodule F (wt (N := N) (r := r)))) :
    ∃ b, ∀ n, T.Enough I n b := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (Poly N r F))) with
  | h I ih =>
    by_cases Xs : ∀ a, MvPolynomial.X a ∈ I
    · exact ⟨0, T.base I Xs⟩
    obtain ⟨a, ha⟩ := not_forall.mp Xs
    have nt : I ≠ ⊤ := fun e => ha (e.symm ▸ Submodule.mem_top)
    have recCut (m : ℕ) (p : (Poly N r F)) (gp : p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) m) (np : p ∉ I) :
        ∃ b, ∀ n, T.Enough (I ⊔ Ideal.span {p}) n b := by
      apply ih
      · refine lt_of_le_not_ge le_sup_left (fun le => ?_)
        exact np ((le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton _)))
      · refine hom.sup (Ideal.homogeneous_span _ _ ?_)
        rintro q rfl
        exact ⟨m, gp⟩
    by_cases prI : I.IsPrime
    · obtain ⟨m, e, p, pm, he, gp, np, L⟩ := T.cut B I hom prI a ha
      obtain ⟨b, hb⟩ := recCut m p gp np
      refine ⟨b, fun n => ?_⟩
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        exact T.step I I hom gp e L (fun _ => I.mul_mem_left p) n b b b
          (hb n) (fun k h => ih k (by omega)) le_rfl (by omega)
    rw [hom.isPrime_iff, and_iff_right nt] at prI
    push Not at prI
    obtain ⟨p, q, ⟨m, gp⟩, ⟨j, gq⟩, pq, np, nq⟩ := prI
    obtain ⟨e, c, nc, L⟩ := T.bounded B p
    obtain ⟨b, hb⟩ := recCut m (MvPolynomial.C c*p) (c_mul_hom gp c) (c_mul_notMem nc np)
    obtain ⟨d, hd⟩ := recCut j q gq nq
    refine ⟨b+d+N*e, fun n => T.step I (I ⊔ Ideal.span {q}) hom (c_mul_hom gp c)
      e ?_ ?_ n _ b d (hb n) (fun k _ => hd k) (by omega) (by omega)⟩
    · intro v
      exact ⟨_, c_mul_hom gp c, by rw [sub_self]; exact zero_mem _,
        by rw [← mul_assoc, ← map_mul]; exact (L v).2⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [mul_add, mul_assoc (MvPolynomial.C c) p (q*w), ← mul_assoc p q w]
      exact add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ (I.mul_mem_right w pq))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma vector [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    ∃ b : ℕ, ∀ (n e : ℕ), (D+1)*n + b ≤ N*e → ∀ U : Submodule F (Poly N r F), ¬ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n ≤ U →
      ∃ p ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, p ∉ U ∧
        ∀ v, ∃ q ∈ (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) n, q-p ∈ U ∧ MvPolynomial.C (h v ^ e) * q ∈ T.lattice v := by
  letI := MvPolynomial.weightedGradedAlgebra F (wt (N := N) (r := r))
  have hom : (⊥ : Ideal (Poly N r F)).IsHomogeneous (weightedHomogeneousSubmodule F (wt (N := N) (r := r))) := by
    rw [← Ideal.span_empty]
    exact Ideal.homogeneous_span _ _ (by simp)
  obtain ⟨b, hb⟩ := T.enough B ⊥ hom
  refine ⟨b, fun n e ge U hU => ?_⟩
  obtain ⟨p, gp, np, d, gd, L⟩ := hb n U (by simp +contextual) hU
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (gd.trans ge) hN)
  refine ⟨p, gp, np, fun v => ?_⟩
  obtain ⟨q, gq, dq, lq⟩ := L v
  refine ⟨q, gq, dq, ?_⟩
  rw [add_comm, pow_add, map_mul, mul_assoc]
  exact mul_mem (T.c_mem (pow_mem (B.integral v) _)) lq
end Test
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end ArcFour
noncomputable section ArcFive
namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial
variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)
open Function in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completion {E I : Type} [AddCommGroup E] [Module F E]
    (H : Submodule F E) (ok : V → E → Prop)
    (vec : ∀ U : Submodule F E, ¬ H ≤ U →
      ∃ p ∈ H, p ∉ U ∧ ∀ v, ∃ q ∈ H, q-p ∈ U ∧ ok v q)
    (f : MultilinearMap (RingHom.id F) (fun _ : I => E) F)
    (s : Finset I) (x : I → E) (hx : ∀ i, x i ∈ H) (nx : f x ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, ∃ y : I → E, f y = c ∧ (∀ i, y i ∈ H) ∧
      (∀ i ∉ s, y i = x i) ∧ ∀ i ∈ s, ok v (y i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨_, nx, fun _ => ⟨_, rfl, hx, fun _ _ => rfl, by simp⟩⟩
  | @insert i s hi ih =>
    let U := ⨅ y : I → E, ⨅ (_ : ∀ j, y j ∈ H) (_ : ∀ j ∉ insert i s, y j = x j),
      LinearMap.ker (f.toLinearMap y i)
    have mem (z : E) : z ∈ U ↔ ∀ y : I → E, (∀ j, y j ∈ H) →
        (∀ j ∉ insert i s, y j = x j) → f.toLinearMap y i z = 0 := by
      simp only [U, Submodule.mem_iInf, LinearMap.mem_ker]
    have ne : ¬ H ≤ U := fun le => nx (by
      simpa using (mem (x i)).mp (le (hx i)) x hx (fun _ _ => rfl))
    obtain ⟨p, hp, np, lp⟩ := vec U ne
    rw [mem] at np
    push Not at np
    obtain ⟨y, hy, ey, ny⟩ := np
    obtain ⟨c, nc, L⟩ := ih (update y i p) (by
      intro j
      rw [update_apply]
      split
      · exact hp
      · apply hy) ny
    refine ⟨c, nc, fun v => ?_⟩
    obtain ⟨z, fz, hz, ez, lz⟩ := L v
    obtain ⟨q, hq, dq, lq⟩ := lp v
    have zi : z i = p := by simpa using ez i hi
    have zx : ∀ j ∉ insert i s, z j = x j := by
      intro j hj
      obtain ⟨ji, js⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [ez j js, update_of_ne ji, ey j hj]
    refine ⟨update z i q, ?_, ?_, ?_, ?_⟩
    · have eq := (mem _).mp dq z hz zx
      rw [← zi, map_sub, sub_eq_zero] at eq
      exact eq.trans (by simp [fz])
    · intro j
      rw [update_apply]
      split
      · exact hq
      · apply hz
    · intro j hj; rw [update_of_ne (not_or.mp (mt Finset.mem_insert.mpr hj)).1, zx j hj]
    · intro j hj
      rw [update_apply]
      split
      · exact lq
      · apply lz
        exact (Finset.mem_insert.mp hj).resolve_left (by assumption)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma split {d : ((Fin N × Fin r) →₀ ℕ)} (hd : d ≠ 0) :
    ∃ (a : (Fin N × Fin r)) (e : ((Fin N × Fin r) →₀ ℕ)), d = Finsupp.single a 1 + e := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hd
  exact ⟨a, exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pot : ((Fin N × Fin r) →₀ ℕ) →+ ℕ := Finsupp.weight fun a : (Fin N × Fin r) => r + a.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pot_single (a : (Fin N × Fin r)) : pot (Finsupp.single a 1) = r + a.2.val := by
  rw [pot, Finsupp.weight_single, one_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Tri (p : (Poly N r F)) (d : ((Fin N × Fin r) →₀ ℕ)) (x : F) : Prop where
  lead : p.coeff d = x
  up (i : ((Fin N × Fin r) →₀ ℕ)) (h : p.coeff i ≠ 0) : i = d ∨ pot d < pot i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tri.mul {p q : (Poly N r F)} {d e : ((Fin N × Fin r) →₀ ℕ)} {x y : F}
    (hp : Tri p d x) (hq : Tri q e y) : Tri (p*q) (d+e) (x*y) := by
  have unique (i j : ((Fin N × Fin r) →₀ ℕ)) (low : pot (i+j) ≤ pot (d+e))
      (nz : p.coeff i * q.coeff j ≠ 0) : i = d ∧ j = e := by
    rw [map_add, map_add] at low
    rcases hp.up i (left_ne_zero_of_mul nz) with rfl|h <;>
      rcases hq.up j (right_ne_zero_of_mul nz) with rfl|h' <;> first | exact ⟨rfl, rfl⟩ | omega
  constructor
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d, e), hp.lead, hq.lead]
    · rintro ⟨i, j⟩ hij ne
      have sum : i+j = d+e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_contra nz
      obtain ⟨rfl, rfl⟩ := unique i j (by rw [sum]) nz
      exact ne rfl
    · simp
  · intro k nz
    refine or_iff_not_imp_right.mpr fun low => ?_
    rw [MvPolynomial.coeff_mul] at nz
    obtain ⟨⟨i, j⟩, hij, nz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have sum : i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    subst k
    obtain ⟨rfl, rfl⟩ := unique i j (le_of_not_gt low) nz'
    rfl
variable (v : V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tri_images (a : (Fin N × Fin r)) :
    Tri (T.images v a) (Finsupp.single a 1) (diag v a.2) := by
  refine ⟨T.images_diag v a.1 a.2, fun i nz => ?_⟩
  have wt_i := T.images_hom v a nz
  obtain ⟨⟨ℓ, j⟩, e, rfl⟩ := split (d := i) (by rintro rfl; simp [wt] at wt_i)
  rw [pot_single, map_add, pot_single]
  by_cases ze : e = 0
  · subst e
    simp only [add_zero] at nz wt_i
    obtain ⟨k, l⟩ := a
    have eq : ℓ = k := by simpa [Finsupp.weight_single, wt, Fin.val_inj] using wt_i
    subst k
    rcases lt_trichotomy j l with h | rfl | h
    · exact False.elim (nz (T.images_tri _ _ _ _ h))
    · left; simp
    · right; simpa using Fin.lt_def.mp h
  obtain ⟨b, f, rfl⟩ := split ze
  right
  rw [map_add, pot_single]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tri_mono (d : ((Fin N × Fin r) →₀ ℕ)) :
    Tri (MvPolynomial.aeval (T.images v) (MvPolynomial.monomial d (1 : F))) d (∏ a : (Fin N × Fin r), diag v a.2 ^ d a) := by
  induction d using WellFounded.induction (measure (pot (N := N) (r := r))).wf with
  | h d ih =>
    by_cases zd : d = 0
    · subst d
      simp only [monomial_zero', map_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one]
      refine ⟨by simp, fun i nz => Or.inl ?_⟩
      simpa [MvPolynomial.coeff_one, eq_comm] using nz
    obtain ⟨a, e, rfl⟩ := split zd
    have low : pot e < pot (Finsupp.single a 1 + e) := by
      rw [map_add, pot_single]
      omega
    rw [show MvPolynomial.monomial (Finsupp.single a 1 + e) (1 : F) = MvPolynomial.X a * MvPolynomial.monomial e 1 by
      simp [MvPolynomial.X], map_mul, aeval_X]
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a, Finsupp.single_eq_same, pow_one]
    · exact (T.tri_images v a).mul (ih e low)
    · intro b _ ne
      rw [Finsupp.single_eq_of_ne ne, pow_zero]
    · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Mons (N r n : ℕ) := {d : Fin N × Fin r →₀ ℕ // Finsupp.weight wt d = n}
variable {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def Mons.enum : Fintype (Mons N r n) :=
  (Finsupp.finite_of_nat_weight_eq wt (fun _ => Nat.succ_ne_zero _) n).fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mat (n : ℕ) : Matrix (Mons N r n) (Mons N r n) F :=
  Matrix.of fun i j => (MvPolynomial.aeval (T.images v) (MvPolynomial.monomial i.1 (1 : F))).coeff j.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_tri {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I F)
    (f : I → ℕ) (hg : ∀ i j, g i j ≠ 0 → j = i ∨ f i < f j) :
    g.det = ∏ i, g i i := by
  let e := Fintype.equivFin I
  let := LinearOrder.lift' (fun i => toLex (f i, e i))
    (fun _ _ h => e.injective (congrArg (fun x => (ofLex x).2) h))
  refine Matrix.det_of_isUpperTriangular fun i j h => ?_
  by_contra nz
  exact h.not_gt (show i < j from Prod.Lex.left _ _ ((hg i j nz).resolve_left h.ne))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_mat :
    let _fm := @Mons.enum
    (T.mat v n).det = ∏ a : (Fin N × Fin r), diag v a.2 ^ (∑ d : (Mons N r n), d.1 a) := by
  intro _fm
  rw [det_tri _ (fun i => pot i.1)]
  · have lead (i : (Mons N r n)) :
        T.mat v n i i = ∏ a : (Fin N × Fin r), diag v a.2 ^ i.1 a := (T.tri_mono v i.1).lead
    simp_rw [lead, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm
  · exact fun i j => (Or.imp_left Subtype.ext) ∘ (T.tri_mono v i.1).up j.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mat_image (p : (Poly N r F)) (hp : IsWeightedHomogeneous wt p n) (j : (Mons N r n)) :
    let _fm := @Mons.enum
    (∑ i : (Mons N r n), p.coeff i.1 * T.mat v n i j) =
    (MvPolynomial.aeval (T.images v) p).coeff j.1 := by
  intro _fm
  have expand : (∑ i : (Mons N r n), p.coeff i.1 • MvPolynomial.monomial i.1 (1 : F)) = p := by
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q _ _ hp hq => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hp, hq]
    | monomial d x hr =>
      let i : (Mons N r n) := ⟨d, hr⟩
      simp [show d = i.1 from rfl, MvPolynomial.coeff_monomial, Subtype.val_inj,
        apply_ite (MvPolynomial.monomial _), ← map_smul]
  conv_rhs =>
    rw [← expand, map_sum, MvPolynomial.coeff_sum]
  simp_rw [map_smul, MvPolynomial.coeff_smul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeffsMat (x : (Mons N r n) → (Poly N r F)) : Matrix (Mons N r n) (Mons N r n) F := Matrix.of fun i j => (x i).coeff j.1
include T in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_bound [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    let _fm := @Mons.enum
    ∃ b, ∀ n e, (D+1)*n + b ≤ N*e →
    ∃ c : F, c ≠ 0 ∧ ∀ v,
      h v ^ (e * Fintype.card (Mons N r n)) *
        (c * ∏ a : (Fin N × Fin r), diag v a.2 ^ (∑ d : Mons N r n, d.1 a)) ∈ O v := by
  intro _fm
  obtain ⟨b, hb⟩ := T.vector B hN
  refine ⟨b, fun n e le => ?_⟩
  let I := Mons N r n
  let f : MultilinearMap (RingHom.id F) (fun _ : I => (Poly N r F)) F :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap
      (fun _ => LinearMap.pi fun i : I => lcoeff F i.1)
  let x (i : I) : (Poly N r F) := MvPolynomial.monomial i.1 1
  have nx : f x ≠ 0 := by
    change (coeffsMat x).det ≠ 0
    have eq : coeffsMat x = 1 := by
      ext i j
      simp [coeffsMat, x, MvPolynomial.coeff_monomial, Matrix.one_apply, Subtype.val_inj]
    rw [eq, Matrix.det_one]; exact one_ne_zero
  obtain ⟨c, nc, L⟩ := completion _ (fun v q => MvPolynomial.C (h v ^ e) * q ∈ T.lattice v)
    (hb n e le) f Finset.univ x (fun i => isWeightedHomogeneous_monomial _ _ _ i.2) nx
  refine ⟨c, nc, fun v => ?_⟩
  obtain ⟨y, dy, hy, -, ly⟩ := L v
  change (coeffsMat y).det = c at dy
  rw [pow_mul, ← dy, ← T.det_mat v, ← Matrix.det_mul, ← Matrix.det_smul, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [coeffsMat, Matrix.of_apply]
  rw [T.mat_image v _ (hy (σ j))]
  have z := T.mem_lattice.mp (ly (σ j) (Finset.mem_univ _)) j.1
  rwa [map_mul, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul] at z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (N r n k : ℕ) : ℕ :=
  Nat.card { z : ℕ × (Fin N × Fin r →₀ ℕ) //
      (z.1 + 1) * k + Finsupp.weight wt z.2 = n }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_exps_div (a : (Fin N × Fin r)) (q : ℕ) (hq : 0 < q) :
    let _fm := @Mons.enum
    (∑ d : (Mons N r n), d.1 a / q) = count N r n (q * wt a) := by
  intro _fm
  let MvPolynomial.X' := { z : ℕ × (((Fin N × Fin r) →₀ ℕ)) // (z.1 + 1) * (q*wt a) + Finsupp.weight wt z.2 = n }
  let f : MvPolynomial.X' → Σ d : (Mons N r n), Fin (d.1 a / q) := fun z =>
    ⟨⟨Finsupp.single a ((z.1.1 + 1)*q) + z.1.2, by
        rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc]
        exact z.2⟩, ⟨z.1.1, by
        apply Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr _)
        simp⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, d⟩, hd⟩ ⟨⟨j, e⟩, he⟩ h
      have eq : i = j := congrArg (fun z => z.2.val) h
      subst j
      have de : d = e := add_left_cancel (congrArg (fun z => z.1.val) h)
      subst e; rfl
    · rintro ⟨⟨d, hd⟩, i, hi⟩
      change i+1 ≤ d a / q at hi
      obtain ⟨e, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
        ((Nat.le_div_iff_mul_le hq).mp hi))
      rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc] at hd
      exact ⟨⟨⟨i, e⟩, hd⟩, rfl⟩
  change _ = Nat.card MvPolynomial.X'
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_exps (a : (Fin N × Fin r)) :
    let _fm := @Mons.enum
    (∑ d : (Mons N r n), d.1 a) = count N r n (wt a) := by
  intro _fm
  simpa using sum_exps_div (n := n) a 1 one_pos
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma floor_gain (k : ℕ) :
    ∃ N > 0, ∀ x : ℕ, k*x ≤ (∑ i : Fin N, x / (i.val+1)) + N := by
  obtain ⟨N, hN, g⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop (k : ℝ)))).exists
  rw [← Fin.sum_univ_eq_sum_range] at g
  refine ⟨N, hN, fun x => ?_⟩
  have le : (k : ℝ)*x ≤ ∑ i : Fin N, ((x / (i.val+1) : ℕ) + (1 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg x)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < i.val+1)]
    exact_mod_cast (Nat.lt_mul_div_succ x (Nat.succ_pos i.val)).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at le
  exact_mod_cast le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma total_bound (a : (Fin N × Fin r)) (ha : wt a = 1) :
    let _fm := @Mons.enum
    Fintype.card (Mons N r n) * n ≤ N * r * (∑ d : (Mons N r n), d.1 a) := by
  intro _fm
  calc
    _ = ∑ d : (Mons N r n), ∑ b : (Fin N × Fin r), d.1 b * wt b := by
      symm
      have weight (d : (Mons N r n)) : (∑ b : (Fin N × Fin r), d.1 b * wt b) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using d.property
      simp [weight]
    _ ≤ ∑ _b : (Fin N × Fin r), (∑ d : (Mons N r n), d.1 a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      have de := sum_exps_div (n := n) a (wt b) (Nat.succ_pos _)
      rw [ha, mul_one] at de
      rw [← Finset.sum_mul, sum_exps, ← de, Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gain (N r n : ℕ) : ℕ := ∑ i : Fin N, count N r n (i.val+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma gain_large (r k : ℕ) (hr : 0 < r) :
    let _fm := @Mons.enum
    ∃ N > 0, ∀ p > N, k*p*Fintype.card (Mons N r (N*p)) < gain N r (N*p) := by
  intro _fm
  obtain ⟨N, hN, g⟩ := floor_gain ((k+1)*r)
  refine ⟨N, hN, fun p hp => ?_⟩
  let a : Fin N × Fin r := (⟨0, hN⟩, ⟨0, hr⟩)
  let I := Mons N r (N*p)
  have card : 0 < Fintype.card I := Fintype.card_pos_iff.mpr
    ⟨⟨Finsupp.single a (N*p), by rw [Finsupp.weight_single, show wt a = 1 from rfl,
      smul_eq_mul, mul_one]⟩⟩
  apply lt_of_add_lt_add_right (a := Fintype.card I * N)
  calc
    _ < k*p*Fintype.card I + Fintype.card I * p :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp card) _
    _ = (k+1) * (Fintype.card I * p) := by ring
    _ ≤ (k+1) * (r * ∑ d : I, d.1 a) := by
      apply Nat.mul_le_mul_left
      apply Nat.le_of_mul_le_mul_left _ hN
      rw [mul_left_comm N, ← mul_assoc N r]
      exact total_bound a rfl
    _ ≤ ∑ d : I, ((∑ i : Fin N, d.1 a / (i.val+1)) + N) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => g _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Finset.sum_comm]
      simp_rw [I, sum_exps_div a _ (Nat.succ_pos _), show wt a = 1 from rfl, mul_one]
      rfl
end Test
open Test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cheapDeterminant : FiltrationDeterminantBound := by
  intro F V _ O h B r D diag tests k
  letI := @Mons.enum
  cases isEmpty_or_nonempty V
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => isEmptyElim v⟩
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => by simpa using B.integral v⟩
  obtain ⟨N, hN, g⟩ := gain_large r (k*(D+2)) hr
  obtain ⟨T⟩ := tests N hN
  obtain ⟨b, hb⟩ := T.det_bound B hN
  let p := b + N + 1
  let n := N * p
  let e := (D+2)*p
  have le : (D+1)*n + b ≤ N*e := calc
    _ ≤ (D+1)*n + n := by
      have bp : b ≤ p := by omega
      exact Nat.add_le_add_left (bp.trans (Nat.le_mul_of_pos_left p hN)) _
    _ = _ := by unfold n e; ring
  let w := e * Fintype.card (Mons N r n)
  let m := gain N r n
  have wm : w * k < m := by
    have : w*k = k*(D+2)*p*Fintype.card (Mons N r n) := by unfold w e; ring
    exact this.trans_lt (g p (by omega))
  obtain ⟨c, nc, L⟩ := hb n e le
  refine ⟨m, Nat.zero_le _ |>.trans_lt wm, c^k, pow_ne_zero _ nc, fun v => ?_⟩
  let z := ∏ i, diag v i
  specialize L v
  simp_rw [sum_exps, Fintype.prod_prod_type_right] at L
  have local_bound : h v ^ w * (c * z ^ m) ∈ O v := by
    simp only [wt, Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at L
    exact L
  have bound := mul_mem (pow_mem (B.integral v) (m-w*k)) (pow_mem local_bound k)
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.sub_add_cancel wm.le,
    mul_pow, ← pow_mul, mul_comm m k, pow_mul, mul_comm (c^k), ← mul_assoc, ← mul_pow] at bound
  exact bound
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end ArcFive
end Port322
namespace Port322
noncomputable section ArcSix
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Affine
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NoTrajectory (k : Type) [Field k] {F : Type} [Field F] [Algebra k F]
    (x : Fin 4 → F) : Prop :=
  ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] [Algebra k E]
    [IsScalarTower k F E] (P : Fin 4 → Polynomial E),
    (∀ i, (P i).eval 0 = algebraMap F E (x i)) →
    (∀ q : MvPolynomial (Fin 4) k, MvPolynomial.aeval x q = 0 →
      MvPolynomial.aeval P q = 0) →
    ∀ i, P i = Polynomial.C (algebraMap F E (x i))
end OAI.NumberTheory.Vojta.Geometry.Arc.Affine
end ArcSix
end Port322
namespace Port322
noncomputable section ArcSeven
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Affine
open PowerSeries
open HeightFiltration Jet
variable {k F : Type} [Field k] [Field F] [Algebra k F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma substitutionBound (f : MvPolynomial (Fin 4) k) :
    ∃ m : ℕ, ∀ (E : Type) [Field E] [Algebra k E] (P : Fin 4 → Polynomial E)
      (d : ℕ), (∀ i, (P i).natDegree ≤ d) → (MvPolynomial.aeval P f).natDegree ≤ m * d := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    intro E _ _ P d hd
    rw [MvPolynomial.aeval_C]
    change (Polynomial.C (algebraMap k E a)).natDegree ≤ _
    simp
  | add f g hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨max m n, ?_⟩
    intro E _ _ P d hd
    rw [map_add]
    exact Polynomial.natDegree_add_le_of_degree_le
      ((hm E P d hd).trans (Nat.mul_le_mul_right d (le_max_left _ _)))
      ((hn E P d hd).trans (Nat.mul_le_mul_right d (le_max_right _ _)))
  | mul_X f i hf =>
    obtain ⟨m, hm⟩ := hf
    refine ⟨m + 1, ?_⟩
    intro E _ _ P d hd
    rw [map_mul, MvPolynomial.aeval_X, add_mul, one_mul]
    exact Polynomial.natDegree_mul_le_of_le (hm E P d hd) (hd i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma liftRelations (x : Fin 4 → F) :
    ∃ L : ℕ, 0 < L ∧
    ∀ (E : Type) [Field E] [Algebra k E] (A : Type) [CommRing A] [Algebra k A]
      (q : Polynomial E →ₐ[k] A) (H : F →ₐ[k] A) (P : Fin 4 → Polynomial E)
      (d : ℕ), (∀ i, (P i).natDegree ≤ d) →
      (∀ g, Polynomial.natDegree g ≤ L * d → q g = 0 → g = 0) →
      (∀ i, q (P i) = H (x i)) →
      ∀ f : MvPolynomial (Fin 4) k, MvPolynomial.aeval x f = 0 → MvPolynomial.aeval P f = 0 := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval (R := k) x))
  choose m hm using fun f : MvPolynomial (Fin 4) k => substitutionBound f
  refine ⟨t.sup m + 1, Nat.succ_pos _, ?_⟩
  intro E _ _ A _ _ q H P d hd hi hc
  have eq : q.comp (MvPolynomial.aeval (R := k) P) = H.comp (MvPolynomial.aeval (R := k) x) := by
    rw [MvPolynomial.comp_aeval, MvPolynomial.comp_aeval, funext hc]
  have hker : RingHom.ker (MvPolynomial.aeval (R := k) x) ≤ RingHom.ker (MvPolynomial.aeval (R := k) P) := by
    rw [← ht, Submodule.span_le]
    intro f hf
    have fg : f ∈ RingHom.ker (MvPolynomial.aeval (R := k) x) := ht ▸ Submodule.subset_span hf
    change MvPolynomial.aeval x f = 0 at fg
    have le := (Finset.le_sup (f := m) (show f ∈ t from hf)).trans (Nat.le_succ _)
    apply hi _ ((hm f E P d hd).trans (Nat.mul_le_mul_right d le))
    change (q.comp (MvPolynomial.aeval (R := k) P)) f = 0
    rw [eq, AlgHom.comp_apply, fg, map_zero]
  exact fun _ h => hker h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma unscaled (x : Fin 4 → F) (h : NoTrajectory k x) :
    ∃ L : ℕ, 0 < L ∧
    ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] [Algebra k E]
      [IsScalarTower k F E] (H : F →ₐ[k] E⟦X⟧)
      (_ : ∀ y, PowerSeries.constantCoeff (H y) = algebraMap F E y) (N : ℕ),
      (∀ i j, j ≤ N → N < L * j → PowerSeries.coeff j (H (x i)) = 0) →
      ∀ i j, 0 < j → j ≤ N → PowerSeries.coeff j (H (x i)) = 0 := by
  obtain ⟨L, hl, lift⟩ := liftRelations (k := k) x
  refine ⟨L, hl, ?_⟩
  intro E _ _ _ _ _ H start N high
  let P (i : Fin 4) := PowerSeries.trunc (N + 1) (H (x i))
  have h0 i : (P i).eval 0 = algebraMap F E (x i) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, ite_eq_left (Nat.succ_pos _),
      PowerSeries.coeff_zero_eq_constantCoeff, start]
  have hd i : (P i).natDegree ≤ N / L := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Nat.div_lt_iff_lt_mul hl, mul_comm] at hj
    rw [PowerSeries.coeff_trunc]
    split
    · exact high i j (by omega) hj
    · rfl
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : E⟦X⟧) ^ (N+1)})
  have hq (z) : q z = 0 ↔ ∀ j < N+1, PowerSeries.coeff j z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans PowerSeries.X_pow_dvd_iff)
  let toPS : Polynomial E →ₐ[k] E⟦X⟧ :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        exact Polynomial.coe_C (algebraMap k E a) }
  have hi (g : Polynomial E) (dg : g.natDegree ≤ L * (N / L)) (hg : q g = 0) : g = 0 := by
    have le : g.natDegree ≤ N := dg.trans (Nat.mul_div_le _ _)
    ext j
    rw [Polynomial.coeff_zero]
    rcases le_or_gt j N with hj | hj
    · rw [← Polynomial.coeff_coe]
      exact (hq _).mp hg j (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (le.trans_lt hj)
  have hP i : q (P i) = q (H (x i)) := by
    rw [← sub_eq_zero, ← map_sub, hq]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj, sub_self]
  have rel := lift E _ (q.comp toPS) (q.comp H) P _ hd hi hP
  intro i j hj hj'
  have eq := congrArg (fun p : Polynomial E => p.coeff j) (h E P h0 rel i)
  simpa [P, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hj', Polynomial.coeff_C, hj.ne, hj.ne'] using eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma scale_or_root (E : Type) [Field E] [IsAlgClosed E] (s : E⟦X⟧)
    (hs : PowerSeries.coeff 0 s = 1) (N : ℕ) :
    (∀ m ≤ N, PowerSeries.coeff m s = PowerSeries.coeff m (1 : E⟦X⟧)) ∨
    ∃ a : E, ∑ j ∈ Finset.range (N+1), PowerSeries.coeff j s * a^j = 0 := by
  by_cases h : (PowerSeries.trunc (N+1) s).degree = 0
  · left
    have eq : PowerSeries.trunc (N+1) s = PowerSeries.trunc (N+1) (1:E⟦X⟧) := by
      rw [PowerSeries.trunc_one, Polynomial.eq_C_of_degree_eq_zero h, PowerSeries.coeff_trunc,
        ite_eq_left (Nat.succ_pos _), hs, map_one]
    intro m hm
    have z := congrArg (fun p : Polynomial E => p.coeff m) eq
    simpa only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hm)] using z
  · right
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ h
    refine ⟨a, ?_⟩
    change (PowerSeries.trunc (N+1) s).eval a = 0 at ha
    simpa only [PowerSeries.trunc_apply, Finset.range_eq_Ico, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem barrier [CharZero F] {r : ℕ}
    (x : Fin 4 → F) (D : Fin r → Derivation k F F) (h : NoTrajectory k x) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ,
      (∀ A : Subalgebra F (Poly N (r + 1) F),
        (∀ i n, n ≤ N → PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i)) ∈ A) →
        ∀ a, MvPolynomial.X a ∈ A) →
      ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] (y : Fin N × Fin (r+1) → E),
        y ≠ 0 →
        (∀ i n, n ≤ N → N < L * n →
          MvPolynomial.aeval y (PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i))) = 0) →
        ∃ a : E, ∀ i ∈ ({0} : Set (Fin 5)),
          ∑ n ∈ Finset.range (N+1),
            MvPolynomial.aeval y (PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i))) * a ^ n = 0 := by
  obtain ⟨L, hL, small⟩ := unscaled x h
  refine ⟨L, hL, ?_⟩
  intro N gen E _ _ _ y hy high
  let := Algebra.compHom E (algebraMap k F)
  let : IsScalarTower k F E := .of_algebraMap_eq (fun _ => rfl)
  let φ := (MvPolynomial.aeval (R := F) y).toRingHom
  let u j := PowerSeries.map φ (input F N j)
  let s := PowerSeries.map φ (scale F N r)
  have hs : PowerSeries.coeff 0 s = 1 := by rw [PowerSeries.coeff_map, scale_zero, map_one]
  let H : F →ₐ[k] E⟦X⟧ :=
    { Flow.run D u with
      commutes' := fun a => by
        change Flow.run D u _ = _
        rw [Flow.base, PowerSeries.algebraMap_apply]
        rfl }
  have start z : PowerSeries.constantCoeff (H z) = algebraMap F E z := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact Flow.start ..
  have map_traj z n :
      MvPolynomial.aeval y (PowerSeries.coeff n (traj N D z)) = PowerSeries.coeff n (s * H z) := by
    change φ _ = _
    rw [← PowerSeries.coeff_map, traj, map_mul, Flow.map_run]
    rfl
  simp only [map_traj] at high ⊢
  rcases scale_or_root E s hs N with short | ⟨a, ha⟩
  · have erase (z : F) (j : ℕ) (hj : j ≤ N) :
        PowerSeries.coeff j (s * H z) = PowerSeries.coeff j (H z) := by
      have t : PowerSeries.coeff j (s * H z) = PowerSeries.coeff j ((1:E⟦X⟧) * H z) :=
        Flow.coeff_mul_congr (fun m hm => short m (hm.trans hj)) (fun _ _ => rfl)
      rwa [one_mul] at t
    have hu (i : Fin 4) (n : ℕ) (hn : n ≤ N) (hn' : N < L * n) :
        PowerSeries.coeff n (H (x i)) = 0 := by
      rw [← erase (x i) n hn]
      simpa only [Fin.cons_succ] using high i.succ n hn hn'
    have vanish := small E H start N hu
    have allvan (i : Fin 5) (n : ℕ) (hn : 0 < n) (hn' : n ≤ N) :
        PowerSeries.coeff n (s * H ((Fin.cons 1 x : Fin 5 → F) i)) = 0 := by
      rw [erase _ _ hn']
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, map_one]
        simp [PowerSeries.coeff_one, hn.ne, hn.ne']
      | succ j =>
        rw [Fin.cons_succ]
        exact vanish j n hn hn'
    apply (hy _).elim
    funext a
    rw [← MvPolynomial.aeval_X (R := F) y,
      ← MvPolynomial.aeval_X (R := F) (0 : Fin N × Fin (r + 1) → E) a]
    refine gen (AlgHom.equalizer (MvPolynomial.aeval y) (MvPolynomial.aeval 0)) (fun i n hn => ?_) a
    rw [AlgHom.mem_equalizer]
    cases n with
    | zero => rw [traj_zero, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    | succ n =>
      rw [map_traj, allvan i _ (Nat.succ_pos _) hn, MvPolynomial.aeval_zero,
        MvPolynomial.constantCoeff_eq]
      have hc : (PowerSeries.coeff (n+1) (traj N D ((Fin.cons 1 x : Fin 5 → F) i))).coeff 0 = 0 := by
        by_contra he
        simpa using traj_hom N D _ _ he
      rw [hc, map_zero]
  · refine ⟨a, ?_⟩
    intro i hi
    obtain rfl : i = 0 := hi
    simpa only [Fin.cons_zero, map_one, mul_one] using ha
end OAI.NumberTheory.Vojta.Geometry.Arc.Affine
end ArcSeven
end Port322
namespace Port322
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Affine
open HeightFiltration PowerSeries
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generates {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F]
    {r : ℕ} (x : Fin 4 → F) (z : Fin r → Fin 4) (D : Fin r → Derivation k F F)
    (hz : ∀ i j, D i (x (z j)) = if i = j then 1 else 0)
    (N : ℕ) (A : Subalgebra F (Poly N (r + 1) F))
    (gen : ∀ i n, n ≤ N →
      PowerSeries.coeff n (Jet.traj N D ((Fin.cons 1 x : Fin 5 → F) i)) ∈ A)
    (a : Fin N × Fin (r + 1)) : MvPolynomial.X a ∈ A := by
  have scale_mem (n : ℕ) (hn : n < N) : MvPolynomial.X (⟨n, hn⟩, 0) ∈ A := by
    have hs := gen 0 (n + 1) hn
    rw [Fin.cons_zero, Jet.traj, map_one, mul_one, Jet.scale_succ F N hn] at hs
    exact hs
  have run_mem (i : Fin 4) (n : ℕ) (hn : n ≤ N) :
      PowerSeries.coeff n (Flow.run D (Jet.input F N) (x i)) ∈ A := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        rw [Flow.start]
        exact A.algebraMap_mem _
      | succ n =>
        have ht := gen i.succ (n + 1) hn
        rw [Fin.cons_succ, Jet.traj_succ] at ht
        have hp : PowerSeries.coeff n (Jet.slot F N (0 : Fin (r + 1)) *
            Flow.run D (Jet.input F N) (x i)) ∈ A := by
          rw [PowerSeries.coeff_mul]
          refine A.sum_mem fun p h => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
          rw [Jet.slot_coeff F N _ (show p.1 < N by omega)]
          exact A.mul_mem (scale_mem p.1 (by omega)) (ih p.2 (by omega) (by omega))
        simpa only [add_sub_cancel_right] using A.sub_mem ht hp
  obtain ⟨ℓ, j⟩ := a
  induction j using Fin.cases with
  | zero => exact scale_mem ℓ.val ℓ.isLt
  | succ i =>
    have hd : d⁄dX (Flow.run D (Jet.input F N) (x (z i))) = Jet.input F N i := by
      rw [Flow.deriv, Finset.sum_eq_single i]
      · rw [hz, if_pos rfl, map_one, mul_one]
      · intro j _ hji
        rw [hz, if_neg hji, map_zero, mul_zero]
      · simp
    have hu : PowerSeries.coeff ℓ.val (Jet.input F N i) ∈ A := by
      rw [← hd, PowerSeries.coeff_derivative]
      exact A.mul_mem (run_mem (z i) (ℓ.val + 1) ℓ.isLt)
        (A.add_mem (A.natCast_mem _) A.one_mem)
    rw [Jet.input, Jet.slot_coeff F N _ ℓ.isLt] at hu
    exact hu
end OAI.NumberTheory.Vojta.Geometry.Arc.Affine
end Port322
namespace Port322
noncomputable section ArcCost
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Affine
open HeightFiltration Jet PowerSeries
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma slot_cost (N : ℕ) (O : ValuationSubring F) (h : F) (i : Fin (r + 1))
    (g : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (hg : ∀ m ≤ n, ∀ d, h * (PowerSeries.coeff m g).coeff d ∈ O) (d) :
    h * (PowerSeries.coeff n (slot F N i * g)).coeff d ∈ O := by
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine sum_mem fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [slot, PowerSeries.coeff_mk]
  split
  · rw [MvPolynomial.coeff_X_mul']
    split
    · exact hg _ (by omega) _
    · rw [mul_zero]
      exact zero_mem _
  · rw [zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]
    exact zero_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma stable_fixed (E : Fin r → Derivation k F F) (O : ValuationSubring F) (h : F)
    (hO : ∀ j z, z ∈ O → E j z ∈ O) (hf : ∀ j, E j h = 0) :
    ∀ j z, h * z ∈ O → h * E j z ∈ O := by
  intro j z hz
  have h' := hO j _ hz
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf j, mul_zero, add_zero] at h'
  exact h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma stable_dlog (E : Fin r → Derivation k F F) (O : ValuationSubring F) (h : F)
    (hlog : ∀ j z, z ≠ 0 → E j z / z ∈ O) :
    ∀ j z, h * z ∈ O → h * E j z ∈ O := by
  intro j z hz
  by_cases hz' : z = 0
  · rw [hz', map_zero, mul_zero]
    exact zero_mem _
  have h' := mul_mem hz (hlog j z hz')
  rw [mul_assoc, mul_div_cancel₀ _ hz'] at h'
  exact h'
variable [CharZero F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma flow_cost (N : ℕ) (E : Fin r → Derivation k F F) (O : ValuationSubring F) (h : F)
    (hQ : ∀ m : ℕ, ((m : F) + 1)⁻¹ ∈ O)
    (hs : ∀ j z, h * z ∈ O → h * E j z ∈ O)
    (z : F) (hz : h * z ∈ O) (n : ℕ) (d) :
    h * (PowerSeries.coeff n (Flow.run E (input F N) z)).coeff d ∈ O := by
  induction n using Nat.strongRecOn generalizing z d with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Flow.start, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
      split
      · exact hz
      · rw [mul_zero]
        exact zero_mem _
    | succ n =>
      rw [Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, mul_left_comm h ((n : F) + 1)⁻¹,
        MvPolynomial.coeff_sum, Finset.mul_sum]
      exact mul_mem (hQ n) (sum_mem fun j _ =>
        slot_cost N O h j.succ _ _ (fun m hm => ih m (by omega) _ (hs j z hz)) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_cost (N : ℕ) (E : Fin r → Derivation k F F) (O : ValuationSubring F) (h : F)
    (hQ : ∀ m : ℕ, ((m : F) + 1)⁻¹ ∈ O)
    (hs : ∀ j z, h * z ∈ O → h * E j z ∈ O)
    (z : F) (hz : h * z ∈ O) (n : ℕ) (d) :
    h * (PowerSeries.coeff n (traj N E z)).coeff d ∈ O := by
  have hrun := flow_cost N E O h hQ hs z hz
  cases n with
  | zero =>
    rw [traj_zero]
    simpa only [Flow.start, MvPolynomial.algebraMap_eq] using hrun 0 d
  | succ n =>
    rw [traj_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    exact add_mem (hrun _ d) (slot_cost N O h 0 _ _ (fun m _ => hrun m) d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coords_cost (N : ℕ) (x : Fin 4 → F) (D E : Fin r → Derivation k F F)
    (b : Fin r → Fin r → F) (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (O : ValuationSubring F) (h : F) (hQ : ∀ m : ℕ, ((m : F) + 1)⁻¹ ∈ O)
    (hh : h ∈ O) (hx : ∀ i, h * x i ∈ O)
    (hs : ∀ j z, h * z ∈ O → h * E j z ∈ O)
    (i : Fin 5) (n : ℕ) (hn : n ≤ N) (d) :
    h * (MvPolynomial.aeval (image N E b 1)
      (PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i)))).coeff d ∈ O := by
  rw [transport N E b 1 one_ne_zero D hE _ n hn, div_one, map_one, one_mul]
  apply traj_cost N E O h hQ hs
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero, mul_one]; exact hh
  | succ j => rw [Fin.cons_succ]; exact hx j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coords_local (N : ℕ) (x : Fin 4 → F) (D E : Fin r → Derivation k F F)
    (b : Fin r → Fin r → F) (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (O : ValuationSubring F) :
    ∃ i ∈ ({0} : Set (Fin 5)), ∃ c : F, c ≠ 0 ∧
      PowerSeries.coeff 0 (traj N D ((Fin.cons 1 x : Fin 5 → F) i)) = MvPolynomial.C c ∧
      ∀ n ≤ N, ∀ d, (MvPolynomial.aeval (image N E b 1)
        (PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i)))).coeff d / c ∈ O := by
  refine ⟨0, Set.mem_singleton _, 1, one_ne_zero, ?_, ?_⟩
  · rw [Fin.cons_zero, traj_zero]
  intro n hn d
  rw [Fin.cons_zero, transport N E b 1 one_ne_zero D hE _ n hn,
    div_one, map_one, one_mul, div_one, traj, map_one, mul_one]
  cases n with
  | zero =>
    rw [scale_zero, MvPolynomial.coeff_one]
    split
    · exact one_mem _
    · exact zero_mem _
  | succ n =>
    rw [scale_succ F N hn, MvPolynomial.coeff_X]
    split
    · exact one_mem _
    · exact zero_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coords_cost_cases (N : ℕ) (x : Fin 4 → F) (D E : Fin r → Derivation k F F)
    (b : Fin r → Fin r → F) (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (O : ValuationSubring F) (h : F) (hQ : ∀ m : ℕ, ((m : F) + 1)⁻¹ ∈ O)
    (hc : (h = 1 ∧ (∀ i, x i ∈ O) ∧ (∀ j z, z ∈ O → E j z ∈ O)) ∨
          (∃ t : F, h = t⁻¹ ∧ t⁻¹ ∈ O ∧ (∀ i, x i / t ∈ O) ∧
            (∀ j z, z ≠ 0 → E j z / z ∈ O)))
    (i : Fin 5) (n : ℕ) (hn : n ≤ N) (d) :
    h * (MvPolynomial.aeval (image N E b 1)
      (PowerSeries.coeff n (traj N D ((Fin.cons 1 x : Fin 5 → F) i)))).coeff d ∈ O := by
  rcases hc with ⟨rfl, hx, hO⟩ | ⟨t, rfl, ht, hx, hlog⟩
  · exact coords_cost N x D E b hE O 1 hQ (one_mem _) (by simpa using hx)
      (by simpa using hO) i n hn d
  · exact coords_cost N x D E b hE O t⁻¹ hQ ht
      (fun j => by rw [mul_comm, ← div_eq_mul_inv]; exact hx j)
      (stable_dlog E O _ hlog) i n hn d
end OAI.NumberTheory.Vojta.Geometry.Arc.Affine
end ArcCost
end Port322
namespace Port322
namespace OAI.NumberTheory.Vojta.Geometry.Arc.Affine
section AffineBudget
variable {F V : Type} [Field F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem QBudget (O : V → ValuationSubring F) (h : V → F)
    (hne : ∀ v, h v ≠ 0) (hint : ∀ v, h v ∈ O v)
    (S : Set F) (hS : Subfield.closure S = ⊤)
    (hgen : ∀ v, ∀ x ∈ S, h v * x ∈ O v) :
    HeightFiltration.Budget O h := by
  let B : F → Prop := fun x => ∃ (e : ℕ) (c : F), c ≠ 0 ∧
    ∀ v, h v ^ e * c ∈ O v ∧ h v ^ e * c * x ∈ O v
  refine ⟨hne, hint, ?_⟩
  intro x
  have hx : x ∈ Subfield.closure S := by rw [hS]; exact Subfield.mem_top _
  change B x
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    refine ⟨1, 1, one_ne_zero, fun v => ?_⟩
    simpa only [pow_one, mul_one] using And.intro (hint v) (hgen v x hx)
  | one =>
    refine ⟨0, 1, one_ne_zero, fun v => ?_⟩
    simp only [pow_zero, mul_one, one_mem, and_self]
  | add x y _ _ bx by' =>
    obtain ⟨m, c, hc, hcx⟩ := bx
    obtain ⟨n, d, hd, hdy⟩ := by'
    refine ⟨m + n, c * d, mul_ne_zero hc hd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    refine ⟨mul_mem (hcx v).1 (hdy v).1, ?_⟩
    rw [mul_add, mul_right_comm _ _ x, mul_assoc _ _ y]
    exact add_mem (mul_mem (hcx v).2 (hdy v).1) (mul_mem (hcx v).1 (hdy v).2)
  | neg x _ bx =>
    obtain ⟨m, c, hc, hcx⟩ := bx
    refine ⟨m, c, hc, fun v => ⟨(hcx v).1, ?_⟩⟩
    rw [mul_neg]
    exact neg_mem (hcx v).2
  | inv x _ bx =>
    by_cases hz : x = 0
    · simpa only [hz, inv_zero] using bx
    obtain ⟨m, c, hc, hcx⟩ := bx
    refine ⟨m, c * x, mul_ne_zero hc hz, fun v => ?_⟩
    rw [← mul_assoc, mul_inv_cancel_right₀ hz]
    exact ⟨(hcx v).2, (hcx v).1⟩
  | mul x y _ _ bx by' =>
    obtain ⟨m, c, hc, hcx⟩ := bx
    obtain ⟨n, d, hd, hdy⟩ := by'
    refine ⟨m + n, c * d, mul_ne_zero hc hd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    refine ⟨mul_mem (hcx v).1 (hdy v).1, ?_⟩
    rw [mul_mul_mul_comm _ _ x y]
    exact mul_mem (hcx v).2 (hdy v).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem QBudget_of_adjoin [CharZero F] (O : V → ValuationSubring F) (h : V → F)
    (hne : ∀ v, h v ≠ 0) (hint : ∀ v, h v ∈ O v)
    (S : Set F) (hS : IntermediateField.adjoin ℚ S = ⊤)
    (hgen : ∀ v, ∀ x ∈ S, h v * x ∈ O v) :
    HeightFiltration.Budget O h := by
  refine QBudget O h hne hint S ?_ hgen
  apply top_unique
  have hle : (IntermediateField.adjoin ℚ S).toSubfield ≤ Subfield.closure S := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ Subfield.subset_closure)
    rintro _ ⟨q, rfl⟩
    exact SubfieldClass.ratCast_mem _ q
  rwa [hS, IntermediateField.top_toSubfield] at hle
end AffineBudget
end OAI.NumberTheory.Vojta.Geometry.Arc.Affine
end Port322


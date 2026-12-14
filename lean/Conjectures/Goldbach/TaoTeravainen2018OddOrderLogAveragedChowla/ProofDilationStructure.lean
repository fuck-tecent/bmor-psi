import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationComparison
import Mathlib
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CsStrongLf
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofGoodWindows
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests

section

namespace OddLogChowla

open Finset Filter Tao2016Chowla
open scoped Topology

noncomputable section

/-- The first coordinate stays in the short interval and its translate in a
second interval. This prevents a wrapped progression from entering the test. -/
def leftWindow {N : ℕ} (L : ℕ) (z : ZMod N) : ℝ := if z.val < L then 1 else 0

def rightWindow {N : ℕ} (L : ℕ) (z : ZMod N) : ℝ :=
  if L ≤ z.val ∧ z.val < 10*L then 1 else 0

theorem abs_leftWindow {N : ℕ} (L : ℕ) (z : ZMod N) : |leftWindow L z| ≤ 1 := by
  unfold leftWindow
  split <;> norm_num

theorem abs_rightWindow {N : ℕ} (L : ℕ) (z : ZMod N) : |rightWindow L z| ≤ 1 := by
  unfold rightWindow
  split <;> norm_num

theorem window_no_wrap {N L : ℕ} [NeZero N] {z d : ZMod N}
    (hz : z.val < L) (hzd : L ≤ (z+d).val ∧ (z+d).val < 10*L) :
    z.val+d.val < 10*L := by
  by_cases h : z.val+d.val < N
  · simpa only [ZMod.val_add_of_lt h] using hzd.2
  · have he := ZMod.val_add_val_of_le (le_of_not_gt h)
    have hd := ZMod.val_lt d
    omega

/-- Before reducing modulo the prime cycle, all the observed positions agree
with their ordinary natural-number representatives on the two windows. -/
theorem window_coordinate {N L H : ℕ} [NeZero N] {z d : ZMod N}
    (hN : (10*H+1)*L ≤ N) (hz : z.val < L)
    (hzd : L ≤ (z+d).val ∧ (z+d).val < 10*L) {v : ℕ} (hv : v ≤ H) :
    (z + (v : ZMod N)*d).val = z.val + v*d.val := by
  have hd := window_no_wrap hz hzd
  have hvd := Nat.mul_le_mul hv (show d.val ≤ 10*L by omega)
  have hlt : z.val + v*d.val < N := by nlinarith
  have he : z + (v : ZMod N)*d = ((z.val + v*d.val : ℕ) : ZMod N) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast_of_lt hlt]

/-- A pair of translated Liouville correlations uses a single test function
per slope, even when the two positive dilation factors differ. -/
def pairObservable {N : ℕ} (a a' W b n m v : ℕ) (t : ZMod N) : ℝ :=
  liou (n + a*(b*v + W*t.val)) * liou (m + a'*(b*v + W*t.val))

theorem abs_pairObservable {N : ℕ} (a a' W b n m v : ℕ) (t : ZMod N) :
    |pairObservable a a' W b n m v t| ≤ 1 := by
  rw [pairObservable, abs_mul]
  simpa using mul_le_mul (abs_liou _) (abs_liou _) (abs_nonneg _) zero_le_one

theorem window_pair_identity {k N L H : ℕ} [NeZero N] (h : Fin (2*k+1) → ℕ)
    (hh : ∀ i, h i ≤ H) (hN : (10*H+1)*L ≤ N) (a a' W b n m : ℕ) (d z : ZMod N) :
    leftWindow L z * rightWindow L (z+d) *
        (∏ i, pairObservable a a' W b n m (h i) (z + (h i : ZMod N)*d)) =
      leftWindow L z * rightWindow L (z+d) *
        (blockProd h (a*(W*d.val+b)) (n+a*W*z.val) *
          blockProd h (a'*(W*d.val+b)) (m+a'*W*z.val)) := by
  by_cases hz : z.val < L
  · by_cases hzd : L ≤ (z+d).val ∧ (z+d).val < 10*L
    · congr 1
      unfold pairObservable blockProd
      rw [prod_mul_distrib]
      congr 1 <;> apply prod_congr rfl <;> intro i _ <;>
        rw [window_coordinate hN hz hzd (hh i)] <;> congr 1 <;> ring
    · simp [rightWindow,hzd]
  · simp [leftWindow,hz]

/-- Logarithmic averaging of a fixed additive translate has the same limit. -/
def shiftedCorrelation {k : ℕ} (h : Fin (2*k+1) → ℕ) (a r T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, logW T n * blockProd h a (n+r)

theorem tendsto_shiftedCorrelation {k : ℕ} {h : Fin (2*k+1) → ℕ} {u : ℕ → ℕ}
    (hu : StrictMono u) {a : ℕ} {v : ℝ}
    (hv : Tendsto (fun j => scaledCorr h a (u j)) atTop (𝓝 v)) (r : ℕ) :
    Tendsto (fun j => shiftedCorrelation h a r (u j)) atTop (𝓝 v) := by
  have hsmall : Tendsto (fun j => shiftedCorrelation h a r (u j) - scaledCorr h a (u j))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop 1)] with j hj
      exact log_shift_diff hj (blockProd h a) (abs_blockProd h a)
    · exact (logH_tendsto.const_div_atTop (3*(r : ℝ))).comp hu.tendsto_atTop
  simpa only [sub_add_cancel, zero_add] using hsmall.add hv

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset

noncomputable section

/-- Both orders of averaging a translate give the same double sum. -/
theorem mean_comp_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (π : A →+ B) (hs : Function.Surjective π) (f : B → ℝ) :
    (∑ x : A, f (π x)) / (Fintype.card A : ℝ) = (∑ y : B, f y) / (Fintype.card B : ℝ) := by
  classical
  have hb (b : B) : (∑ x : A, f (π x + b)) = ∑ x : A, f (π x) := by
    obtain ⟨a,rfl⟩ := hs b
    simpa only [Equiv.coe_addRight, map_add] using Equiv.sum_comp (Equiv.addRight a) (fun x => f (π x))
  have ha (x : A) : (∑ b : B, f (π x + b)) = ∑ b : B, f b :=
    Equiv.sum_comp (Equiv.addLeft (π x)) f
  have hsum : (Fintype.card B : ℝ)*(∑ x : A, f (π x)) =
      (Fintype.card A : ℝ)*(∑ b : B, f b) := by
    calc
      _ = ∑ _b : B, ∑ x : A, f (π x) := by simp
      _ = ∑ b : B, ∑ x : A, f (π x + b) := sum_congr rfl fun b _ => (hb b).symm
      _ = ∑ x : A, ∑ b : B, f (π x + b) := sum_comm
      _ = _ := by simp only [ha, sum_const, card_univ, nsmul_eq_mul]
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by linarith only [hsum])

/-- The difference and origin of the progression encoded by the coordinates x. -/
def progressionMap {ι K : Type*} [Fintype ι] [Field K] (c s : ι → K) :
    (ι → K) →+ (K × K) where
  toFun x := (∑ i, c i*x i, ∑ i, -(s i)*(c i*x i))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, sum_add_distrib]

private theorem progressionMap_single {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (c s : ι → K) (i : ι) (v : K) :
    progressionMap c s (Pi.single i v) = (c i*v, -(s i)*(c i*v)) := by
  apply Prod.ext
  · change (∑ j, c j*((Pi.single i v : ι → K) j)) = _
    rw [Finset.sum_eq_single i] <;> simp_all
  · change (∑ j, -(s j)*(c j*((Pi.single i v : ι → K) j))) = _
    rw [Finset.sum_eq_single i] <;> simp_all

/-- Two distinct slopes give independent origin and difference coordinates. -/
theorem progressionMap_surjective_of_ne {ι K : Type*} [Fintype ι] [Field K]
    (c s : ι → K) (i₀ i₁ : ι) (hc₀ : c i₀ ≠ 0) (hc₁ : c i₁ ≠ 0)
    (hs : s i₀ ≠ s i₁) : Function.Surjective (progressionMap c s) := by
  classical
  rintro ⟨d,z⟩
  let x := (z+s i₁*d)/(s i₁ - s i₀)
  refine ⟨Pi.single i₀ (x/c i₀) + Pi.single i₁ ((d-x)/c i₁), ?_⟩
  rw [map_add, progressionMap_single, progressionMap_single, mul_div_cancel₀ _ hc₀,
    mul_div_cancel₀ _ hc₁]
  apply Prod.ext
  · change x + (d-x) = d
    ring
  · change -(s i₀)*x + -(s i₁)*(d-x) = z
    dsimp [x]
    field_simp [sub_ne_zero.mpr hs.symm]
    ring

/-- Two test slopes at zero and one suffice for uniform distribution of the
progression parameters, regardless of all the other slopes. -/
theorem progressionMap_surjective {ι K : Type*} [Fintype ι] [Field K]
    (c s : ι → K) (i₀ i₁ : ι) (hc₀ : c i₀ ≠ 0) (hc₁ : c i₁ ≠ 0)
    (hs₀ : s i₀ = 0) (hs₁ : s i₁ = 1) : Function.Surjective (progressionMap c s) := by
  exact progressionMap_surjective_of_ne c s i₀ i₁ hc₀ hc₁ (by rw [hs₀,hs₁]; exact zero_ne_one)

theorem progression_entry {ι K : Type*} [Fintype ι] [Field K] (c s : ι → K)
    (i : ι) (x : ι → K) :
    (progressionMap c s x).2 + s i*(progressionMap c s x).1 =
      ∑ j, (s i - s j)*(c j*x j) := by
  change (∑ j, -s j*(c j*x j)) + s i*(∑ j, c j*x j) = _
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset GreenTao

noncomputable section

private theorem gtForm_independent {k N : ℕ} (j : Fin k) (f : ZMod N → ℝ) :
    IndepOf j (fun x => f (gtForm k j x)) := by
  intro x y hxy
  apply congrArg f
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · simp [hi]
  · rw [hxy i hi]

/-- A two-variable von Neumann estimate for an arbitrary real weight. Its
right side is the box moment of the weight alone. -/
theorem slope_box_bound {k N : ℕ} [NeZero N] [Fact N.Prime] (hkN : k ≤ N)
    (j i₀ i₁ : Fin k) (h₀ : i₀ ≠ j) (h₁ : i₁ ≠ j) (s : Fin k → ZMod N)
    (hs : s i₀ ≠ s i₁) (φ : Fin k → ZMod N → ℝ) (hφ : ∀ i z, |φ i z| ≤ 1) (w : ZMod N → ℝ) :
    ((∑ d : ZMod N, ∑ z : ZMod N, w d * ∏ i ∈ univ.erase j, φ i (z + s i*d)) /
      (N : ℝ)^2) ^ (2^(k-1)) ≤ boxPow k N j (fun x => w (gtForm k j x)) := by
  let c (i : Fin k) : ZMod N := (j.val : ZMod N) - (i.val : ZMod N)
  let π := progressionMap c s
  have hcoeff (i : Fin k) (hi : i ≠ j) : c i ≠ 0 := by
    intro hz
    have e := congrArg ZMod.val (sub_eq_zero.mp hz)
    rw [ZMod.val_cast_of_lt (j.isLt.trans_le hkN), ZMod.val_cast_of_lt (i.isLt.trans_le hkN)] at e
    exact hi (Fin.ext e.symm)
  have hsurj := progressionMap_surjective_of_ne c s i₀ i₁ (hcoeff i₀ h₀) (hcoeff i₁ h₁) hs
  let u (i : Fin k) (x : Fin k → ZMod N) := φ i ((π x).2 + s i*(π x).1)
  have hui (i : Fin k) : IndepOf i (u i) := by
    intro x y hxy
    apply congrArg (φ i)
    rw [progression_entry, progression_entry]
    refine sum_congr rfl fun l _ => ?_
    by_cases hh : l = i
    · simp [hh]
    · rw [hxy l hh]
  have huj (i : Fin k) : IndepOf j (u i) := by
    intro x y hxy
    apply congrArg (φ i)
    rw [progression_entry, progression_entry]
    refine sum_congr rfl fun l _ => ?_
    by_cases hh : l = j
    · simp [hh,c]
    · rw [hxy l hh]
  let f (dz : ZMod N × ZMod N) := (w dz.1)*∏ i ∈ univ.erase j, φ i (dz.2+s i*dz.1)
  have hmean : (∑ x, f (π x))/(N : ℝ)^k =
      (∑ d : ZMod N, ∑ z : ZMod N, f (d,z))/(N : ℝ)^2 := by
    have he := mean_comp_surjective π hsurj f
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Fintype.card_prod,
      Nat.cast_mul, Fintype.sum_prod_type, sq] using he
  have hcs := gowers_cs k N j (fun x => w (gtForm k j x))
    (gtForm_independent j w) u (fun i x => hφ i _) hui huj
  change ((∑ x, f (π x))/(N : ℝ)^k) ^ (2^(k-1)) ≤ _ at hcs
  rw [hmean] at hcs
  exact hcs

/-- A signed, two-variable von Neumann estimate. The two distinguished slopes
0 and 1 make the linear projection surjective. Remaining slopes may coincide. -/
theorem signed_slope_test {k N : ℕ} [NeZero N] [Fact N.Prime] (hkN : k ≤ N)
    (j i₀ i₁ : Fin k) (h₀ : i₀ ≠ j) (h₁ : i₁ ≠ j) (s : Fin k → ZMod N)
    (hs₀ : s i₀ = 0) (hs₁ : s i₁ = 1) (φ : Fin k → ZMod N → ℝ) (hφ : ∀ i z, |φ i z| ≤ 1)
    (ν : ZMod N → ℝ) (η : ℝ) (hν : LinearForms k N ν η) :
    ((∑ d : ZMod N, ∑ z : ZMod N, (ν d - 1) * ∏ i ∈ univ.erase j, φ i (z + s i*d)) /
       (N : ℝ)^2) ^ (2^(k-1)) ≤ 2^(2^(k-1))*η := by
  have hcs := slope_box_bound hkN j i₀ i₁ h₀ h₁ s (by rw [hs₀,hs₁]; exact zero_ne_one) φ hφ
    (fun d => ν d-1)
  have hlf : HLinearForms k N (fun l x => ν (gtForm k l x)) η :=
    ⟨fun l x => hν.1 _, fun l => gtForm_independent l ν, hν.2⟩
  exact hcs.trans ((le_abs_self _).trans (hlf_boxPow_le k N _ η hlf j))

/-- Uniform testing of the actual Selberg upper weight on long prime cycles. -/
theorem selberg_signed_slope_test (k : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] [Fact N.Prime], N₀ ≤ N →
      ∀ b : ℕ, b < gtW w → b.Coprime (gtW w) →
      ∀ (j i₀ i₁ : Fin k), i₀ ≠ j → i₁ ≠ j → ∀ s : Fin k → ZMod N,
        s i₀ = 0 → s i₁ = 1 → ∀ φ : Fin k → ZMod N → ℝ, (∀ i z, |φ i z| ≤ 1) →
        |(∑ d : ZMod N, ∑ z : ZMod N, (gtNu k w N b d - 1) * ∏ i ∈ univ.erase j, φ i (z+s i*d))
          /(N : ℝ)^2| ≤ ε := by
  let e := 2^(k-1)
  let η := ε^e / (2:ℝ)^e
  obtain ⟨w₀, hw₀⟩ := gtNu_linear_forms k hk η (by dsimp [η]; positivity)
  refine ⟨w₀,fun w hw => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hw₀ w hw
  refine ⟨max k N₀, ?_⟩
  intro N _ hp hN b hb hb' j i₀ i₁ hi₀ hi₁ s hs₀ hs₁ φ hφ
  have h := signed_slope_test ((le_max_left ..).trans hN) j i₀ i₁ hi₀ hi₁ s hs₀ hs₁ φ hφ _
    η (hN₀ N hp.out ((le_max_right ..).trans hN) b hb hb')
  have he : Even e := Even.pow_of_ne_zero (by decide : Even 2) (by dsimp [e]; omega)
  apply le_of_pow_le_pow_left₀ (n := e) (by positivity) (by positivity)
  rw [he.pow_abs]
  exact h.trans_eq (mul_div_cancel₀ _ (by positivity : (2 : ℝ)^e ≠ 0))

/-- Insert window functions at slopes zero and one. The other slopes are free
and the tolerance is uniform over all test functions. -/
theorem selberg_window_test (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] [Fact N.Prime], N₀ ≤ N →
      ∀ b : ℕ, b < gtW w → b.Coprime (gtW w) →
      ∀ (s : Fin r → ZMod N) (l t : ZMod N → ℝ) (φ : Fin r → ZMod N → ℝ),
        (∀ z, |l z| ≤ 1) → (∀ z, |t z| ≤ 1) → (∀ i z, |φ i z| ≤ 1) →
        |(∑ d : ZMod N, ∑ z : ZMod N, (gtNu (r+3) w N b d - 1) *
          (l z * t (z+d) * ∏ i, φ i (z+s i*d))) / (N : ℝ)^2| ≤ ε := by
  obtain ⟨w₀,hw₀⟩ := selberg_signed_slope_test (r+3) (by omega) hε
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hw₀ w hw
  refine ⟨N₀, ?_⟩
  intro N _ _ hN b hb hb' s l t φ hl ht hφ
  let S : Fin (r+3) → ZMod N := Fin.cons 0 (Fin.cons 0 (Fin.cons 1 s))
  let Φ : Fin (r+3) → ZMod N → ℝ := Fin.cons (fun _ => 1) (Fin.cons l (Fin.cons t φ))
  have hΦ : ∀ i z, |Φ i z| ≤ 1 := by
    refine Fin.cases (by simp [Φ]) (fun i => ?_)
    refine Fin.cases (by simpa only [Φ, Fin.cons_succ, Fin.cons_zero] using hl) (fun i => ?_) i
    exact Fin.cases (by simpa only [Φ, Fin.cons_succ, Fin.cons_zero] using ht)
      (fun j => by simpa only [Φ, Fin.cons_succ] using hφ j) i
  have h := hN₀ N hN b hb hb' 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
    (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) S
    (by simp only [S, Fin.cons_succ, Fin.cons_zero]) (by simp only [S, Fin.cons_succ, Fin.cons_zero]) Φ hΦ
  have he (d z : ZMod N) :
      (∏ i ∈ univ.erase (0 : Fin (r+3)), Φ i (z+S i*d)) =
        l z * t (z+d) * ∏ i, φ i (z+s i*d) := by
    have ha := mul_prod_erase univ (fun i => Φ i (z+S i*d)) (mem_univ (0 : Fin (r+3)))
    rw [show Φ 0 (z+S 0*d) = 1 by rfl, one_mul] at ha
    rw [ha, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Φ,S,Fin.cons_succ,Fin.cons_zero,zero_mul,one_mul,add_zero,mul_assoc]
  simpa only [he] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter GreenTao Tao2016Chowla
open scoped Topology

noncomputable section

/-- Test against the difference between a weight and the constant weight. -/
def sieveTest {N : ℕ} [NeZero N] (ν : ZMod N → ℝ) :
    (ZMod N → ZMod N → ℝ) →ₗ[ℝ] ℝ where
  toFun K := (∑ d : ZMod N, ∑ z : ZMod N, (ν d - 1) * K d z) / (N : ℝ)^2
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' s x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ s,
      ← mul_sum, mul_div_assoc]

private def logMix {V : Type*} [AddCommMonoid V] [Module ℝ V] (T : ℕ) (f : ℕ → V) : V :=
  ∑ n ∈ Icc 1 T, logW T n • f n

private theorem logMix_apply {X V : Type*} [AddCommMonoid V] [Module ℝ V]
    (T : ℕ) (f : ℕ → X → V) (x : X) :
    logMix T f x = logMix T (fun n => f n x) := by
  simp only [logMix, Finset.sum_apply, Pi.smul_apply]

private theorem logMix_map {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (T : ℕ) (f : ℕ → V) (g : V →ₗ[ℝ] ℝ) :
    g (logMix T f) = logMix T (fun n => g (f n)) := by simp [logMix]

private theorem logMix_bound {T : ℕ} (hT : 1 ≤ T) (f : ℕ → ℝ) {ε : ℝ}
    (hf : ∀ n, |f n| ≤ ε) : |logMix T f| ≤ ε := by
  calc
    _ ≤ ∑ n ∈ Icc 1 T, |logW T n * f n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 T, logW T n * ε := sum_le_sum fun n _ => by
      rw [abs_mul, abs_of_nonneg (logW_nonneg T n hT)]
      exact mul_le_mul_of_nonneg_left (hf n) (logW_nonneg T n hT)
    _ = ε := by rw [← sum_mul, sum_logW hT, one_mul]

private theorem logMix_const_mul (T : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    logMix T (fun n => c*f n) = c * logMix T f := by
  simp only [logMix, smul_eq_mul, mul_left_comm _ c, mul_sum]

private theorem logMix_pair (T : ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    logMix T (fun n => logMix T (fun m => c*(f n*g m))) =
      c*(logMix T f * logMix T g) := by
  calc
    _ = logMix T (fun n => (c * logMix T g) * f n) := by
      congr 1
      funext n
      simp only [← mul_assoc, logMix_const_mul]
      ring
    _ = _ := by rw [logMix_const_mul]; ring

/-- A Selberg weight may be replaced by one when testing a product of two
dilates of a fixed limiting correlation on the indicated windows. All bounds
are uniform in the dilation factors. -/
theorem IsCorrelationLimit.selberg_pair_test {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] [Fact N.Prime], N₀ ≤ N →
      ∀ b : ℕ, b < gtW w → b.Coprime (gtW w) → ∀ L H : ℕ, (∀ i, h i ≤ H) →
      (10*H+1)*L ≤ N → ∀ a a' : ℕ, |sieveTest (gtNu ((2*k+1)+3) w N b) (fun d z =>
        leftWindow L z * rightWindow L (z+d) *
          (F (a*(gtW w*d.val+b))*F (a'*(gtW w*d.val+b))))| ≤ ε := by
  obtain ⟨u, hu, hlim⟩ := hF
  obtain ⟨w₀,hw₀⟩ := selberg_window_test (2*k+1) hε
  refine ⟨w₀,fun w hw => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hw₀ w hw
  refine ⟨N₀, ?_⟩
  intro N _ _ hN b hb hb' L H hh hcyc a a'
  let W := gtW w
  let ν := gtNu ((2*k+1)+3) w N b
  let M (d z : ZMod N) := leftWindow L z * rightWindow L (z+d)
  let D (d : ZMod N) := W*d.val+b
  let K (n m : ℕ) (d z : ZMod N) := M d z *
    (blockProd h (a*D d) (n + a*W*z.val) * blockProd h (a'*D d) (m + a'*W*z.val))
  have hbasic (n m : ℕ) : |sieveTest ν (K n m)| ≤ ε := by
    have he := hN₀ N hN b hb hb' (fun i => (h i : ZMod N)) (leftWindow L) (rightWindow L)
      (fun i => pairObservable a a' W b n m (h i)) (abs_leftWindow L) (abs_rightWindow L)
      (fun i => abs_pairObservable a a' W b n m (h i))
    change |(∑ d : ZMod N, ∑ z : ZMod N, (ν d-1) * K n m d z) / (N : ℝ)^2| ≤ ε
    simpa only [K, M, D, ν, window_pair_identity h hh hcyc a a' W b n m] using he
  let G (T : ℕ) := logMix T (fun n => logMix T (K n))
  have hbound (T : ℕ) (hT : 1 ≤ T) : |sieveTest ν (G T)| ≤ ε := by
    change |sieveTest ν (logMix T _)| ≤ ε
    rw [logMix_map]
    apply logMix_bound hT
    intro n
    rw [logMix_map]
    exact logMix_bound hT _ (hbasic n)
  have heval (T : ℕ) (d z : ZMod N) : G T d z = M d z *
      (shiftedCorrelation h (a*D d) (a*W*z.val) T *
       shiftedCorrelation h (a'*D d) (a'*W*z.val) T) := by
    simp only [G, logMix_apply, K]
    exact logMix_pair T (M d z) _ _
  let B (d z : ZMod N) := M d z * (F (a*D d) * F (a'*D d))
  have hpoint (d z : ZMod N) : Tendsto (fun j => G (u j) d z) atTop (𝓝 (B d z)) := by
    simp only [heval, B]
    exact ((tendsto_shiftedCorrelation hu (hlim _) _).mul
      (tendsto_shiftedCorrelation hu (hlim _) _)).const_mul _
  have htest : Tendsto (fun j => sieveTest ν (G (u j))) atTop (𝓝 (sieveTest ν B)) := by
    exact (tendsto_finsetSum univ fun d _ => tendsto_finsetSum univ fun z _ =>
      (hpoint d z).const_mul (ν d-1)).div_const _
  apply le_of_tendsto htest.abs
  filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop 1)] with j hj
  exact hbound _ hj

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset GreenTao

noncomputable section

/-- Testing the discrepancy squared costs at most four pair tests, irrespective
of the cardinality of the prime family. -/
theorem square_test_of_pair {X : Type*} (f : ℕ → X → ℝ) (M : X → ℝ)
    (A : (X → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ)
    (hpairs : ∀ a b : ℕ, |A (fun x => M x * (f a x * f b x))| ≤ ε)
    (p : ℕ) (Q : Finset Nat.Primes) (hQ : 0 < Q.card) :
    |A (fun x => M x * (((∑ q ∈ Q, (f q x - f (p*q) x))/(Q.card : ℝ))^2))| ≤ 4*ε := by
  let P (a b : ℕ) (x : X) := M x * (f a x * f b x)
  let v (q : Nat.Primes) (x : X) := f q x - f (p*q) x
  let G (q r : Nat.Primes) (x : X) := M x * (v q x * v r x)
  have hg (q r : Nat.Primes) : |A (G q r)| ≤ 4*ε := by
    have hid : G q r = P q r - P q (p*r) - P (p*q) r + P (p*q) (p*r) := by
      funext x
      simp only [G, v, P, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hid, map_add, map_sub, map_sub]
    calc
      _ ≤ |A (P q r) - A (P q (p*r)) - A (P (p*q) r)| + |A (P (p*q) (p*r))| := abs_add_le ..
      _ ≤ 4*ε := by
        linarith only [abs_sub (A (P q r)) (A (P q (p*r))),
          abs_sub (A (P q r) - A (P q (p*r))) (A (P (p*q) r)),
          hpairs q r, hpairs q (p*r), hpairs (p*q) r, hpairs (p*q) (p*r)]
  have hall : (fun x => M x * (((∑ q ∈ Q, v q x)/(Q.card : ℝ))^2)) =
      ((Q.card : ℝ)^2)⁻¹ • (∑ q ∈ Q, ∑ r ∈ Q, G q r) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have he : ∑ q ∈ Q, ∑ r ∈ Q, G q r x = M x * ((∑ q ∈ Q, v q x)*(∑ r ∈ Q, v r x)) := by
      simp only [G, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [he, div_pow, sq (∑ q ∈ Q, v q x)]
    ring
  have hs : |∑ q ∈ Q, ∑ r ∈ Q, A (G q r)| ≤ (Q.card : ℝ)^2 * (4*ε) := by
    calc
      _ ≤ ∑ q ∈ Q, |∑ r ∈ Q, A (G q r)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ q ∈ Q, ∑ r ∈ Q, |A (G q r)| := sum_le_sum fun q _ => abs_sum_le_sum_abs ..
      _ ≤ ∑ _q ∈ Q, ∑ _r ∈ Q, (4*ε) := sum_le_sum fun q _ => sum_le_sum fun r _ => hg q r
      _ = _ := by simp [sq, mul_assoc]
  have hc : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  change |A (fun x => M x * (((∑ q ∈ Q, v q x)/(Q.card : ℝ))^2))| ≤ _
  rw [hall, map_smul, smul_eq_mul, map_sum]
  simp only [map_sum, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (Q.card : ℝ))]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (pow_ne_zero _ hc) _)

private def uncurryTest {N : ℕ} [NeZero N] (ν : ZMod N → ℝ) :
    (ZMod N × ZMod N → ℝ) →ₗ[ℝ] ℝ where
  toFun f := sieveTest ν (fun d z => f (d,z))
  map_add' f g := (sieveTest ν).map_add (fun d z => f (d,z)) (fun d z => g (d,z))
  map_smul' s f := (sieveTest ν).map_smul s (fun d z => f (d,z))

theorem IsCorrelationLimit.selberg_square_test {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] [Fact N.Prime], N₀ ≤ N →
      ∀ b : ℕ, b < gtW w → b.Coprime (gtW w) → ∀ L H : ℕ, (∀ i, h i ≤ H) →
      (10*H+1)*L ≤ N → ∀ p Q, 0 < Q.card →
      |sieveTest (gtNu ((2*k+1)+3) w N b) (fun d z =>
        leftWindow L z * rightWindow L (z+d) * (dilationDifference F p Q (gtW w*d.val+b))^2)| ≤ ε := by
  obtain ⟨w₀, hw₀⟩ := hF.selberg_pair_test (show 0 < ε/4 by positivity)
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hw₀ w hw
  refine ⟨N₀, ?_⟩
  intro N _ _ hN b hb hb' L H hh hcyc p Q hQ
  let f (a : ℕ) (x : ZMod N × ZMod N) := F (a*(gtW w*x.1.val+b))
  let M (x : ZMod N × ZMod N) := leftWindow L x.2 * rightWindow L (x.2+x.1)
  let ν := gtNu ((2*k+1)+3) w N b
  have hpair (a a' : ℕ) : |uncurryTest ν (fun x => M x * (f a x * f a' x))| ≤ ε/4 :=
    hN₀ N hN b hb hb' L H hh hcyc a a'
  exact (square_test_of_pair f M (uncurryTest ν) _ hpair p Q hQ).trans_eq (by ring)

end

end OddLogChowla

end

section

namespace OddLogChowla

open GreenTao Finset

noncomputable section

def windowSum {N : ℕ} [NeZero N] (L : ℕ) (f : ZMod N → ℝ) : ℝ :=
  ∑ d, ∑ z, (leftWindow L z * rightWindow L (z+d)) * f d

private theorem window_nonneg {N : ℕ} (L : ℕ) (d z : ZMod N) :
    0 ≤ leftWindow L z * rightWindow L (z+d) := by
  unfold leftWindow rightWindow
  split <;> split <;> norm_num

theorem sieveTest_windowSum {N : ℕ} [NeZero N] (L : ℕ) (ν f : ZMod N → ℝ) :
    sieveTest ν (fun d z => leftWindow L z * rightWindow L (z+d) * f d) =
      (windowSum L (fun d => ν d * f d) - windowSum L f)/(N:ℝ)^2 := by
  change (∑ d : ZMod N, ∑ z : ZMod N, (ν d-1)*(leftWindow L z * rightWindow L (z+d)*f d))/(N:ℝ)^2 = _
  unfold windowSum
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

/-- The ordinary positive square on a single class is bounded by the integer
square mean on the full interval of length W N. -/
theorem windowSum_upper {N W : ℕ} [NeZero N] (hW : 0 < W) (D : ℕ → ℝ) (L : ℕ) :
    windowSum L (fun d : ZMod N => (D (W*d.val+1))^2) ≤
      (N:ℝ)^2 * ((W:ℝ)*integerSquareMean D (W*N)) := by
  have hm (d z : ZMod N) : leftWindow L z * rightWindow L (z+d) ≤ 1 := by
    unfold leftWindow rightWindow
    split <;> split <;> norm_num
  have hsum : (∑ d : ZMod N, (D (W*d.val+1))^2) ≤ ∑ n ∈ Icc 1 (W*N), (D n)^2 := by
    apply sum_le_sum_of_injOn (fun d : ZMod N => W*d.val+1)
    · intro d _ d' _ he
      exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel he))
    · intro n hn
      obtain ⟨d,_,rfl⟩ := mem_image.mp hn
      have hlt := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt d) hW
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  have hw : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  calc
    _ ≤ ∑ d : ZMod N, ∑ _z : ZMod N, (D (W*d.val+1))^2 := by
      exact sum_le_sum fun d _ => sum_le_sum fun z _ => mul_le_of_le_one_left (sq_nonneg _) (hm d z)
    _ = (N:ℝ)*(∑ d : ZMod N, (D (W*d.val+1))^2) := by simp [mul_sum]
    _ ≤ (N:ℝ)*(∑ n ∈ Icc 1 (W*N), (D n)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold integerSquareMean; push_cast; field_simp

/-- Lower bound obtained by restricting the two averages to good primes and
to the L unwrapped origin coordinates. -/
theorem windowSum_good_lower {k w N t : ℕ} [NeZero N] (hw : 1 < gtW w)
    (hN : 3*2^t < N) (hR : gtR k N < 2^t) (S : Finset ℕ)
    (hS : S ⊆ primeClassBlock (gtW w) t) (D : ℕ → ℝ) (v : ℝ)
    (hv : ∀ p ∈ S, v ≤ (D p)^2) :
    ((2^t : ℕ):ℝ) * (S.card:ℝ) * selbergG (gtW w) (gtR k N) * v ≤
      windowSum (2^t) (fun d : ZMod N => gtNu k w N 1 d * (D (gtW w*d.val+1))^2) := by
  let W := gtW w
  let L := 2^t
  let G := selbergG W (gtR k N)
  let z (n : ℕ) := (n : ZMod N)
  let d (p : ℕ) := z (p/W)
  let U (d' z' : ZMod N) := (leftWindow L z' * rightWindow L (z'+d')) *
    (gtNu k w N 1 d' * (D (W*d'.val+1))^2)
  have hW : 0 < W := by dsimp [W]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hloN : 3*L < N := hN
  have hu0 (d' z' : ZMod N) : 0 ≤ U d' z' := mul_nonneg (window_nonneg ..)
    (mul_nonneg (selbergNu_nonneg ..) (sq_nonneg _))
  have hpinfo (p : ℕ) (hp : p ∈ S) : W*(p/W)+1=p ∧ L ≤ p/W ∧ p/W ≤ 2*L ∧
      (d p).val=p/W ∧ selbergNu W (gtR k N) 1 (p/W) = G := by
    have hb := mem_primeClassBlock.mp (hS hp)
    have hmod : p % W = 1 := Nat.mod_eq_of_modEq hb.2.2.2 hw
    have hid : W*(p/W)+1=p := by simpa only [hmod] using Nat.div_add_mod p W
    have hlow : L ≤ p/W := (Nat.le_div_iff_mul_le hW).mpr
      (by simpa only [Nat.mul_comm L W] using hb.1.le)
    have hupp : p/W ≤ 2*L := by
      have hu := Nat.div_le_div_right (c := W) hb.2.1
      rw [Nat.mul_div_cancel_left _ hW] at hu
      simpa only [L, pow_succ, Nat.mul_comm (2^t) 2] using hu
    have hWL : L ≤ W*L := by nlinarith
    have hp' : gtR k N < p := hR.trans_le (hWL.trans hb.1.le)
    have he := selbergNu_of_prime W (gtR k N) 1 (p/W) (by rw [hid]; exact hb.2.2.1)
      (by rw [hid]; exact hp')
    exact ⟨hid,hlow,hupp,ZMod.val_natCast_of_lt (by omega : p/W < N),he⟩
  have hinner (p : ℕ) (hp : p ∈ S) : ((L:ℝ) * (G*v)) ≤ ∑ zz, U (d p) zz := by
    obtain ⟨hid,hlo,hhi,hd,hν⟩ := hpinfo p hp
    calc
      _ = ∑ _n ∈ range L, G*v := by simp
      _ ≤ _ := by
        apply sum_le_sum_of_injOn z
        · intro a ha b hb hab
          have he := congrArg ZMod.val hab
          simpa only [z,ZMod.val_natCast_of_lt ((mem_range.mp ha).trans (by omega : L < N)),
            ZMod.val_natCast_of_lt ((mem_range.mp hb).trans (by omega : L < N))] using he
        · exact subset_univ _
        · intro n hn
          have hnl := mem_range.mp hn
          have hnz : (z n).val = n := ZMod.val_natCast_of_lt (by omega)
          have hnzd : (z n+d p).val = n+p/W := by rw [ZMod.val_add_of_lt (by omega),hnz,hd]
          have hwindow : L ≤ n+p/W ∧ n+p/W < 10*L := by omega
          change selbergNu (gtW w) (gtR k N) 1 (p/W) = G at hν
          simp only [U,leftWindow,rightWindow,hnz,hnzd,hnl,hwindow,and_self,ite_true,one_mul,gtNu,hd,hν,hid]
          exact mul_le_mul_of_nonneg_left (hv p hp) (selbergG_nonneg ..)
        · exact fun zz _ _ => hu0 _ zz
  calc
    _ = ∑ _p ∈ S, (L:ℝ)*(G*v) := by simp [L,G,W]; ring
    _ ≤ ∑ dd : ZMod N, ∑ zz, U dd zz := by
      apply sum_le_sum_of_injOn d
      · intro p hp q hq he
        have h1 := hpinfo p hp
        have h2 := hpinfo q hq
        have eq' : p/W=q/W := by simpa only [h1.2.2.2.1,h2.2.2.2.1] using congrArg ZMod.val he
        rw [← h1.1, ← h2.1,eq']
      · exact subset_univ _
      · exact hinner
      · exact fun dd _ _ => sum_nonneg fun zz _ => hu0 dd zz

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter GreenTao

noncomputable section

private theorem prime_window_mass {W φ L E s t G : ℝ} (hW : 0 < W) (hφ : 0 < φ)
    (hL : 0 < L) (hE : 0 < E) (hs : 0 ≤ s)
    (hc : (φ*Real.log 2)⁻¹/4 ≤ s*t/(W*L))
    (hG : (φ/W)*(Real.log 2/(2*E))*t ≤ G) : L/(8*E) ≤ s*G := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod := (le_div_iff₀ (mul_pos hW hL)).mp hc
  have hfac : 0 ≤ (φ/W)*(Real.log 2/(2*E)) := by positivity
  calc
    _ = (((φ*Real.log 2)⁻¹/4)*(W*L))*((φ/W)*(Real.log 2/(2*E))) := by
      field_simp
      ring
    _ ≤ (s*t)*((φ/W)*(Real.log 2/(2*E))) := mul_le_mul_of_nonneg_right hprod hfac
    _ = s*((φ/W)*(Real.log 2/(2*E))*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hs

/-- The normalized integer square controls the value at dilation one. The
ordinary integer coefficient can depend on the chosen error through the
W-trick modulus. The additive error is independent of the prime family. -/
theorem IsCorrelationLimit.squareComparison {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) : SquareComparison F := by
  intro η hη
  let m := (2*k+1)+3
  let H := univ.sup h
  let K := 10*H+5
  let E : ℝ := gtExpo m
  let B : ℝ := 128*E*(K:ℝ)^2
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hK : 0 < K := by dsimp [K]; omega
  have hE : 0 < E := by dsimp [E,gtExpo]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := η/B
  have hε : 0 < ε := div_pos hη hB
  obtain ⟨w₀,hw₀⟩ := hF.selberg_square_test hε
  let w := max w₀ 2
  let W := gtW w
  have hW : 1 < W := Nat.le_of_dvd (TZPS.primorial_pos w)
    ((TZPS.prime_dvd_primorial_iff Nat.prime_two).mpr (le_max_right w₀ 2))
  have hWp : 0 < W := by omega
  let : NeZero W := ⟨hWp.ne'⟩
  obtain ⟨N₀,hN₀⟩ := hw₀ w (le_max_left w₀ 2)
  refine ⟨B*W,by positivity,?_⟩
  intro p Q hQ b hb
  let D := dilationDifference F p Q
  have hb₀ : 0 ≤ b := by
    obtain ⟨n,hn⟩ := hb.exists
    exact (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)).trans hn
  by_cases hd : D 1 = 0
  · change (D 1)^2 ≤ _
    rw [hd, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hb
  have hi := hF.frequent_prime_square W p Q hQ hd
  have hlev := eventually_sieve_level m hm W (2*K) hWp
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  obtain ⟨t, ⟨⟨S,hS,hs,hpr⟩, ht⟩, ht₀⟩ := ((hi.and_eventually hlev).and_eventually
    (hpow.eventually (eventually_ge_atTop (max N₀ T₀)))).exists
  let L := 2^t
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨N,hNp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (K*L) (Nat.mul_pos hK hL).ne'
  let : Fact N.Prime := ⟨hNp⟩
  let : NeZero N := ⟨hNp.ne_zero⟩
  have hLN : L ≤ N := (show L ≤ K*L by nlinarith).trans hlo.le
  have hNN : N₀ ≤ N := (le_max_left _ _).trans (ht₀.trans hLN)
  have hWN : T₀ ≤ W*N :=
    ((le_max_right _ _).trans (ht₀.trans hLN)).trans (show N ≤ W*N by nlinarith)
  have hNL : N ≤ (2*K)*2^t := by simpa only [Nat.mul_assoc] using hhi
  obtain ⟨hR,hG⟩ := ht N hLN hNL
  let G := selbergG W (gtR m N)
  have hφ : 0 < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hWp
  have hmass : (L:ℝ)/(8*E) ≤ (S.card:ℝ)*G :=
    prime_window_mass (by exact_mod_cast hWp) hφ (by exact_mod_cast hL) hE (Nat.cast_nonneg _)
      (by simpa only [Nat.cast_mul] using hs) hG
  let ν := gtNu m w N 1
  let f (d : ZMod N) := (D (W*d.val+1))^2
  have hcyc : (10*H+1)*L ≤ N :=
    (Nat.mul_le_mul_right L (show 10*H+1 ≤ K by dsimp [K]; omega)).trans hlo.le
  have h3 : 3*L < N :=
    (Nat.mul_le_mul_right L (show 3 ≤ K by dsimp [K]; omega)).trans_lt hlo
  have hupper := hN₀ N hNN 1 hW (by simp) L H (fun i => le_sup (mem_univ i)) hcyc p Q hQ
  change |sieveTest ν (fun d z => leftWindow L z * rightWindow L (z+d)*f d)| ≤ ε at hupper
  rw [sieveTest_windowSum] at hupper
  have hn : 0 < (N:ℝ) := by exact_mod_cast hNp.pos
  have hdiff := (div_le_iff₀ (sq_pos_of_pos hn)).mp ((abs_le.mp hupper).2)
  have hplain : windowSum L f ≤ (N:ℝ)^2*((W:ℝ)*b) :=
    (windowSum_upper hWp D L).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hT₀ _ hWN) (by positivity)) (sq_nonneg _))
  have hlow : (L:ℝ)^2*(D 1)^2/(32*E) ≤ windowSum L (fun d => ν d * f d) := by
    calc
      _ = (L:ℝ)*((L:ℝ)/(8*E))*((D 1)^2/4) := by ring
      _ ≤ (L:ℝ)*((S.card:ℝ)*G)*((D 1)^2/4) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass (by positivity)) (by positivity)
      _ = (L:ℝ)*(S.card:ℝ)*G*((D 1)^2/4) := by ring
      _ ≤ _ := windowSum_good_lower hW h3 hR S hS D _ hpr
  have hscaled : (L:ℝ)^2*(D 1)^2/(32*E) ≤ (N:ℝ)^2*((W:ℝ)*b+ε) := by
    linarith only [hlow,hdiff,hplain]
  have hNsize : (N:ℝ) ≤ 2*(K:ℝ)*(L:ℝ) := by
    exact_mod_cast (show N ≤ 2*K*L by simpa only [Nat.mul_assoc] using hhi)
  have hprod := hscaled.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hn.le hNsize 2) (show 0 ≤ (W:ℝ)*b+ε by positivity))
  have hraw := (div_le_iff₀ (show (0:ℝ) < 32*E by positivity)).mp hprod
  have hfin : (D 1)^2 ≤ B*((W:ℝ)*b+ε) := by
    apply le_of_mul_le_mul_left (a := (L:ℝ)^2) _ (by positivity)
    convert hraw using 1
    dsimp [B]
    ring
  have hBε : B*ε = η := mul_div_cancel₀ _ hB.ne'
  change (D 1)^2 ≤ _
  linarith only [hfin,hBε]

/-- The frozen estimate follows from one suitable prime family for each
limiting correlation and each pair of error tolerances. -/
theorem estimate_of_signed_dilation {k : ℕ} (h : Fin (2*k+1) → ℕ)
    (hI : ∀ F, IsCorrelationLimit h F → HasSignedDilationWitness F) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤
        ε * Real.log x :=
  estimate_of_limit_zero h (fun F hF => limit_zero_of_signed_dilation hF.squareComparison (hI F hF)) ε hε

/-- After the unconditional entropy and sieve estimates, only the ordinary
integer-dilation cancellation remains in this reduction of the frozen target. -/
theorem estimate_of_integer_cancellation {k : ℕ} (h : Fin (2*k+1) → ℕ)
    (hI : ∀ F, IsCorrelationLimit h F → IntegerDilationCancellation F) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤
        ε * Real.log x :=
  estimate_of_signed_dilation h (fun F hF => hF.signed_witness_of_integer_cancellation (hI F hF)) hε

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter

noncomputable section

theorem dilationDifference_add (f g : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes) :
    dilationDifference (f+g) p Q = dilationDifference f p Q + dilationDifference g p Q := by
  funext n
  simp only [dilationDifference,Pi.add_apply,← add_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun q _ => by ring

theorem dilationDifference_abs_le (f : ℕ → ℝ) {σ : ℝ} (hf : ∀ n, |f n| ≤ σ)
    (p : Nat.Primes) (Q : Finset Nat.Primes) (hQ : 0 < Q.card) (n : ℕ) :
    |dilationDifference f p Q n| ≤ 2*σ := by
  have hc : (0:ℝ) < Q.card := by exact_mod_cast hQ
  rw [dilationDifference, abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ q ∈ Q, |f ((q:ℕ)*n) - f (((p:ℕ)*q)*n)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _q ∈ Q, (2*σ) := sum_le_sum fun q _ => (abs_sub _ _).trans
      (by linarith only [hf ((q:ℕ)*n), hf (((p:ℕ)*q)*n)])
    _ = _ := by simp [mul_comm]

theorem dilation_cast_one_of_dvd {u v p : ℕ} (hu : u ∣ v) (hp : (p : ZMod v) = 1) :
    (p : ZMod u) = 1 := by
  have he : p ≡ 1 [MOD v] := (ZMod.natCast_eq_natCast_iff p 1 v).mp (by simpa using hp)
  simpa using (ZMod.natCast_eq_natCast_iff p 1 u).mpr (he.of_dvd hu)

theorem IntegerDilationCancellation.add {f g : ℕ → ℝ}
    (hf : IntegerDilationCancellation f) (hg : IntegerDilationCancellation g) :
    IntegerDilationCancellation (f+g) := by
  intro δ hδ
  obtain ⟨m,hm,j,hf'⟩ := hf (δ/4) (by positivity)
  obtain ⟨m',hm',j',hg'⟩ := hg (δ/4) (by positivity)
  refine ⟨m*m', Nat.mul_pos hm hm', max j j', ?_⟩
  intro p hp Q hQ
  have hp₁ := dilation_cast_one_of_dvd (dvd_mul_right m m') hp
  have hp₂ := dilation_cast_one_of_dvd (dvd_mul_left m' m) hp
  filter_upwards [hf' p hp₁ Q ((le_max_left ..).trans hQ),
    hg' p hp₂ Q ((le_max_right ..).trans hQ)] with L h1 h2
  rw [dilationDifference_add]
  apply (integerSquareMean_add_le _ _ L).trans
  linarith only [h1,h2]

theorem periodic_integer_cancellation (M : ℕ) (hM : 0 < M) (P : ZMod M → ℝ) :
    IntegerDilationCancellation (fun n : ℕ => P n) := by
  intro δ hδ
  refine ⟨M,hM,0,?_⟩
  intro p hp Q _
  exact Eventually.of_forall fun L => by
    simpa [integerSquareMean,dilationDifference,Nat.cast_mul,hp] using hδ.le

theorem finite_sum_integer_cancellation {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ S, IntegerDilationCancellation (f i)) : IntegerDilationCancellation (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using integerMeanNull_zero.integer_cancellation
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (hf _ (mem_insert_self ..)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

/-- Uniform errors can be taken before the modulus and the size of the prime
family are chosen. -/
theorem integer_cancellation_of_uniform_approx (F : ℕ → ℝ)
    (h : ∀ σ : ℝ, 0 < σ → ∃ g : ℕ → ℝ, IntegerDilationCancellation g ∧ ∀ n, |F n-g n| ≤ σ) :
    IntegerDilationCancellation F := by
  intro δ hδ
  let σ := Real.sqrt δ/4
  have hσ : 0 < σ := div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)
  obtain ⟨g, hg,hclose⟩ := h σ hσ
  obtain ⟨m,hm,j,hg'⟩ := hg (δ/4) (by positivity)
  refine ⟨m,hm,max 1 j,?_⟩
  intro p hp Q hQ
  let u := F-g
  have he : F = u+g := by dsimp [u]; abel
  have hD (n : ℕ) : (dilationDifference u p Q n)^2 ≤ (2*σ)^2 := by
    have hr := dilationDifference_abs_le u hclose p Q (by omega) n
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  filter_upwards [hg' p hp Q (by omega), eventually_ge_atTop 1] with L hL hL'
  have hu : integerSquareMean (dilationDifference u p Q) L ≤ (2*σ)^2 :=
    (integerMean_mono L hD).trans_eq (integerMean_const hL' _)
  rw [he,dilationDifference_add]
  apply (integerSquareMean_add_le _ _ L).trans
  dsimp [σ] at hu
  nlinarith only [hu,hL,Real.sq_sqrt hδ.le]

/-- An explicit sufficient structural input for the integer step: periodic
and finitely many dilation-orthogonal components, an exactly null remainder,
and a uniformly small error. -/
def HasDilationDecomposition (F : ℕ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ (M : ℕ), 0 < M ∧ ∃ (P : ZMod M → ℝ) (r : ℕ)
    (g : Fin r → ℕ → ℝ) (v : ℕ → ℝ), IntegerMeanNull v ∧
      (∀ i, DilationOrthogonal (g i) ∧ ∃ B : ℝ, ∀ n, |g i n| ≤ B) ∧
      ∀ n : ℕ, |F n-((P n + ∑ i, g i n)+v n)| ≤ σ

theorem HasDilationDecomposition.integer_cancellation {F : ℕ → ℝ} (h : HasDilationDecomposition F) :
    IntegerDilationCancellation F := by
  apply integer_cancellation_of_uniform_approx
  intro σ hσ
  obtain ⟨M,hM,P,r,g,v,hv,hg,hfit⟩ := h σ hσ
  have hparts := finite_sum_integer_cancellation univ g (fun i _ => by
    obtain ⟨hi,B,hB⟩ := hg i
    exact hi.integer_cancellation B hB)
  refine ⟨((fun n : ℕ => P n) + ∑ i, g i) + v,
    ((periodic_integer_cancellation M hM P).add hparts).add hv.integer_cancellation,?_⟩
  simpa only [Pi.add_apply,Finset.sum_apply] using hfit

end

end OddLogChowla

end

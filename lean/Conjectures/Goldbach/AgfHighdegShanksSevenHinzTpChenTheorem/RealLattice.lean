import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart5
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.RealShape

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.RealLattice
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Totally-real lattice counting and cancellation engine (combines `WeightSupport`,
`WeightRegular`, `Desmooth`, `LatticeOrbit`, `LatticePure`, `LatticeShift`, `LatticeCancel`)
for any `[Field K] [NumberField K] [IsTotallyReal K] [IsPrincipalIdealRing (𝓞 K)]`. -/

open NumberField Filter Topology Finset CMGold
open scoped Classical

noncomputable section

namespace Shanks7

variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K]

/-- Triviality of an archimedean mode on real nonzero vectors `ArchR K`. -/
def TrivialModeR (ψ : Arch K → ℂ) : Prop :=
  ∀ x : ArchR K, (∀ v, x v ≠ 0) → ψ (ofRealArch x) = 1

/-- Smoothed lattice weight using `shapeR`. -/
def smWeightR (ψ : Arch K → ℂ) (N : ℕ) (x : 𝓞 K) : ℂ :=
  (tri N (nrm x) : ℂ) * (shapeR (emb x) : ℂ) * ψ (emb x)

def GridBoundR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (δ C : ℝ) (k : ℕ) : Prop :=
  ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    ∀ {a t : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
      (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H * r) → ht t ≤ H * r →
    ∀ N : ℕ, 1 ≤ N →
      (∑ᶠ y : 𝓞 K, ‖smWeightR ψ (nrm a * N) (a * y + t) - smWeightR ψ (nrm a * N) (a * y)‖) ≤
        C * L * H ^ k * (N : ℝ) ^ (1 - δ)

def LatticeBoundR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (δ C : ℝ) (k : ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card : ℝ) - (N : ℝ) * dedekindZeta_residue K| ≤
    C * (N : ℝ) ^ (1 - δ)) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    (χ ≠ 1 ∨ ¬ TrivialModeR ψ) →
    ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ), (∀ I, ‖ξ I‖ ≤ 1) →
      (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      DirBound ξ δ (C * L * (nrm d : ℝ) ^ k)

/-- Sign-twisted Dirichlet sum bound for real ray characters `(d, χ, e)` with `χ ≠ 1`. -/
def RayBoundR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d}, χ ≠ 1 → ∀ (e : InfinitePlace K → Bool),
    ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ),
      (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * sgnChar e (emb x)) →
      DirBound ξ δ (C * (nrm d : ℝ) ^ M)

private lemma smWeightR_support (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a t y : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
      (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H * r) → ht t ≤ H * r →
      ∀ {ψ : Arch K → ℂ} {N : ℕ}, 1 ≤ N →
      smWeightR ψ (nrm a * N) (a * y + t) ≠ 0 →
      ht y ≤ C * H * (N : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨D, hD, hs⟩ := shapeR_support K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨geoConst K ^ 2 * (geoConst K * D + 1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro a t y r H hr hH ha ht0 ψ N hN hw
  let R := (N : ℝ) ^ (1 / (deg K : ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hRpow : R ^ deg K = (N : ℝ) := by
    unfold R; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hH0 := zero_lt_one.trans_le hH
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let x := a * y + t
  have hx : shapeR (emb x) ≠ 0 := by
    intro h; exact hw (by rw [smWeightR, show a * y + t = x from rfl, h]; simp)
  have hn : nrm x ≤ nrm a * N := by
    by_contra! h
    exact hw (by rw [smWeightR, show a * y + t = x from rfl, tri_of_lt (Nat.mul_pos han hN) h]; simp)
  have he : ‖emb x‖ ≤ D * (H * r * R) := by
    rw [mul_comm D, ← div_le_iff₀ hD0]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    calc
      _ ≤ (nrm x : ℝ) := nrm_lower_of_le_emb (by positivity) fun v =>
        (div_le_iff₀ hD0).mpr (by rw [mul_comm]; exact hs _ hx v)
      _ ≤ (nrm a : ℝ) * N := by exact_mod_cast hn
      _ ≤ (H * r) ^ deg K * N := mul_le_mul_of_nonneg_right
        (nrm_upper_of_emb_le (by positivity) (fun v => (ha v).2)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow (H * r), hRpow]
  have hxy : ht (a * y) ≤ ht x + ht t := by
    simpa only [x, add_sub_cancel_right] using ht_sub_le x t
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ geoConst K ^ 2 * ht (a * y) := ht_mul_inverse hr.le (fun v => (ha v).1)
    _ ≤ geoConst K ^ 2 * (ht x + ht t) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
    _ ≤ geoConst K ^ 2 * (geoConst K * (D * (H * r * R)) + H * r * R) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
      · exact (ht_le_norm_emb x).trans (mul_le_mul_of_nonneg_left he hg0.le)
      · exact ht0.trans (le_mul_of_one_le_right (by positivity) hR)
    _ = _ := by unfold R; ring

private lemma tri_sub_le_logR {N a b : ℕ} (hN : 1 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) :
    tri N a - tri N b ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hlog : 1 - (a : ℝ) / b ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at h
    exact (show _ ≤ -(Real.log (a : ℝ) - Real.log (b : ℝ)) by linarith only [h]).trans (neg_le_abs _)
  by_cases haN : a ≤ N
  · rw [tri_of_le haN]
    by_cases hbN : b ≤ N
    · rw [tri_of_le hbN]
      have hdiv : (b : ℝ) / N ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hbN)
      calc 1 - (a : ℝ) / N - (1 - (b : ℝ) / N)
          = ((b : ℝ) / N) * (1 - (a : ℝ) / b) := by field_simp; ring
        _ ≤ ((b : ℝ) / N) * |Real.log (a : ℝ) - Real.log (b : ℝ)| :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hdiv
    · have hNb := lt_of_not_ge hbN
      rw [tri_of_lt hN hNb, sub_zero]
      exact (sub_le_sub_left (div_le_div_of_nonneg_left ha'.le hN'
        (by exact_mod_cast hNb.le)) 1).trans hlog
  rw [tri_of_lt hN (lt_of_not_ge haN)]
  exact (sub_nonpos.mpr (tri_nonneg N b)).trans (abs_nonneg _)

private lemma abs_tri_sub_le_logR {N a b : ℕ} (hN : 1 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) :
    |tri N a - tri N b| ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| :=
  abs_sub_le_iff.mpr ⟨tri_sub_le_logR hN ha hb, by rw [abs_sub_comm]; exact tri_sub_le_logR hN hb ha⟩

private lemma norm_smWeightR_le_shape {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) (N : ℕ) (x : 𝓞 K) :
    ‖smWeightR ψ N x‖ ≤ shapeR (emb x) := by
  by_cases hx : x = 0
  · rw [hx, smWeightR, emb_zero, shapeR_zero, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
  rw [smWeightR, norm_mul, hψ.norm _ (emb_ne_zero hx), mul_one, norm_mul,
    Complex.norm_of_nonneg (tri_nonneg _ _), Complex.norm_of_nonneg (shapeR_nonneg _)]
  exact mul_le_of_le_one_left (shapeR_nonneg _) (tri_le_one _ _)

private lemma norm_smWeightR_le_one {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) (N : ℕ) (x : 𝓞 K) :
    ‖smWeightR ψ N x‖ ≤ 1 :=
  (norm_smWeightR_le_shape hψ N x).trans (shapeR_le_one _)

private lemma weight_mul_diffR {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private lemma smWeightR_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ N : ℕ, 1 ≤ N → ∀ x y : 𝓞 K, x ≠ 0 →
        ‖smWeightR ψ N x - smWeightR ψ N y‖ ≤ C * L * ‖emb (x - y)‖ / ‖emb x‖ := by
  obtain ⟨A, hA, hshape⟩ := shapeR_lipschitz K
  obtain ⟨B, hB, hsupp⟩ := shapeR_support K
  let C := A + 4 * B * ((deg K : ℝ) + 1)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hA0 := zero_le_one.trans hA
  have hd : 0 ≤ (deg K : ℝ) := Nat.cast_nonneg _
  have hBD := mul_nonneg hB0.le hd
  have hAC : A ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hA.trans hAC, fun {ψ L} hψ N hN x y hx => ?_⟩
  have hCL : C ≤ C * L := le_mul_of_one_le_right (hA0.trans hAC) hψ.one_le
  have hX : 0 < ‖emb x‖ := (norm_pos_iff.mpr (emb_ne_zero hx (Classical.arbitrary _))).trans_le
    (norm_le_pi_norm _ _)
  have hshape' := hshape (emb x) (emb y) hX
  rw [← emb_sub] at hshape'
  by_cases hs : shapeR (emb x) = 0
  · rw [hs, zero_sub, abs_neg, abs_of_nonneg (shapeR_nonneg _)] at hshape'
    have hz : smWeightR ψ N x = 0 := by
      rw [smWeightR, hs, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hz, zero_sub, norm_neg]
    exact (norm_smWeightR_le_shape hψ N y).trans (hshape'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hAC.trans hCL) (norm_nonneg _)) hX.le))
  let r := ‖emb x‖ / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  by_cases hsmall : ‖emb (x - y)‖ ≤ r
  · have hx2 (v : InfinitePlace K) : 2 * r ≤ ‖emb x v‖ := by
      calc 2 * r = ‖emb x‖ / B := by dsimp [r]; field_simp
        _ ≤ ‖emb x v‖ := (div_le_iff₀ hB0).mpr (by rw [mul_comm]; exact hsupp _ hs v)
    have hxl (v : InfinitePlace K) : r ≤ ‖emb x v‖ := by linarith only [hx2 v, hr]
    have hyl (v : InfinitePlace K) : r ≤ ‖emb y v‖ := by
      have hv : ‖emb x v‖ - ‖emb y v‖ ≤ ‖emb (x - y)‖ := by
        rw [emb_sub]
        exact (norm_sub_norm_le _ _).trans (norm_le_pi_norm (emb x - emb y) v)
      linarith only [hv, hx2 v, hsmall]
    have hny : y ≠ 0 := by
      rintro rfl
      have h := hr.trans_le (hyl (Classical.arbitrary _))
      simp at h
    have ht : |tri N (nrm x) - tri N (nrm y)| ≤ (deg K : ℝ) * ‖emb (x - y)‖ / r :=
      (abs_tri_sub_le_logR hN (mt nrm_eq_zero.mp hx) (mt nrm_eq_zero.mp hny)).trans
        (log_nrm_sub_of_norm_emb hr hxl hyl)
    have hm := hψ.lip (emb x) (emb y) r hr hxl hyl
    rw [← emb_sub] at hm
    have htx : ‖(tri N (nrm x) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (tri_nonneg _ _)]; exact tri_le_one _ _
    have hsy : ‖(shapeR (emb y) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (shapeR_nonneg _)]; exact shapeR_le_one _
    have hxw : ‖(tri N (nrm x) : ℂ) * (shapeR (emb x) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) htx).trans
        (by rw [Complex.norm_of_nonneg (shapeR_nonneg _)]; exact shapeR_le_one _)
    have hreg : ‖smWeightR ψ N x - smWeightR ψ N y‖ ≤
        |shapeR (emb x) - shapeR (emb y)| + ((deg K : ℝ) + L) * ‖emb (x - y)‖ / r := by
      unfold smWeightR
      refine (weight_mul_diffR hxw (hψ.norm _ (emb_ne_zero hny)).le).trans ?_
      refine (add_le_add (weight_mul_diffR htx hsy) hm).trans ?_
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, add_mul, add_div]
      linarith only [ht]
    have hcoeff : A + ((deg K : ℝ) + L) * (2 * B) ≤ C * L := by
      have h1 := mul_le_mul_of_nonneg_left hψ.one_le hA0
      have h2 := mul_le_mul_of_nonneg_left hψ.one_le hBD
      have h3 := mul_le_mul_of_nonneg_left hψ.one_le hB0.le
      dsimp only [C]; linarith only [h1, h2, h3, hBD, hB0]
    refine hreg.trans ((add_le_add hshape' le_rfl).trans ?_)
    calc A * ‖emb (x - y)‖ / ‖emb x‖ + ((deg K : ℝ) + L) * ‖emb (x - y)‖ / r
        = (A + ((deg K : ℝ) + L) * (2 * B)) * ‖emb (x - y)‖ / ‖emb x‖ := by
          dsimp [r]; rw [div_div_eq_mul_div]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) hX.le
  · have hbig : ‖emb x‖ ≤ ‖emb (x - y)‖ * (2 * B) :=
      (div_le_iff₀ (by positivity : 0 < 2 * B)).mp (le_of_not_ge hsmall)
    have hcoeff : 4 * B ≤ C * L := by
      refine le_trans ?_ hCL
      dsimp only [C]; linarith only [hBD, hA0]
    have htwo : ‖smWeightR ψ N x - smWeightR ψ N y‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [norm_smWeightR_le_one hψ N x, norm_smWeightR_le_one hψ N y]
    refine htwo.trans ((le_div_iff₀ hX).mpr ?_)
    exact (show 2 * ‖emb x‖ ≤ 4 * B * ‖emb (x - y)‖ by linarith only [hbig]).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

private lemma count_cubeR (K : Type) [Field K] [NumberField K] {R : ℝ} (hR : 1 ≤ R) :
    ((cube K ⌈R⌉₊).card : ℝ) ≤ (5 * R) ^ deg K := by
  rw [card_cube]; push_cast
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]) (deg K)

private lemma shift_largeR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ {a t y : 𝓞 K} {r H S : ℝ}, 0 < r → 1 ≤ H → 1 ≤ S →
        (∀ v, r ≤ ‖emb a v‖) → ht t ≤ H * r → S ≤ ht y →
      ∀ M : ℕ, 1 ≤ M →
        ‖smWeightR ψ M (a * y + t) - smWeightR ψ M (a * y)‖ ≤ A * L * H / S := by
  obtain ⟨B, hB, hb⟩ := smWeightR_lipschitz K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  refine ⟨B * geoConst K ^ 4, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hg), ?_⟩
  intro ψ L hψ a t y r H S hr hH hS ha ht0 hy M hM
  have hB0 := zero_lt_one.trans_le hB
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hS0 := zero_lt_one.trans_le hS
  have hlow : r * S ≤ (geoConst K) ^ 3 * ‖emb (a * y)‖ := by
    calc r * S ≤ r * ht y := mul_le_mul_of_nonneg_left hy hr.le
      _ ≤ _ := ht_mul_inverse hr.le ha
      _ ≤ (geoConst K) ^ 2 * (geoConst K * ‖emb (a * y)‖) :=
        mul_le_mul_of_nonneg_left (ht_le_norm_emb _) (sq_nonneg _)
      _ = _ := by ring
  have hpos : 0 < ‖emb (a * y)‖ := pos_of_mul_pos_right
    ((mul_pos hr hS0).trans_le hlow) (by positivity)
  have hxy : a * y ≠ 0 := by intro he; rw [he, emb_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  rw [norm_sub_rev]
  refine (hb hψ M hM (a * y) (a * y + t) hxy).trans ?_
  rw [show a * y - (a * y + t) = -t by ring, div_le_div_iff₀ hpos hS0]
  have hu : ‖emb (-t)‖ ≤ geoConst K * (H * r) := by
    refine (norm_emb_le _).trans ?_
    rw [ht_neg]
    exact mul_le_mul_of_nonneg_left ht0 hg0.le
  calc
    _ ≤ B * L * (geoConst K * (H * r)) * S := by gcongr
    _ = B * L * geoConst K * H * (r * S) := by ring
    _ ≤ B * L * geoConst K * H * ((geoConst K) ^ 3 * ‖emb (a * y)‖) := by gcongr
    _ = _ := by ring

private lemma grid_sum_boundR (K : Type) [Field K] [NumberField K]
    (f : 𝓞 K → ℝ) {S B C H : ℝ} (hS : 1 ≤ S) (hB : 0 ≤ B) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hSupp : ∀ y, f y ≠ 0 → ht y ≤ C * H * S ^ 2)
    (hTiny : ∀ y, f y ≤ 2)
    (hBig : ∀ y, S ≤ ht y → f y ≤ B) :
    (∑ᶠ y, f y) ≤ 2 * (5 * S) ^ deg K + (5 * (C * H * S ^ 2)) ^ deg K * B := by
  let R := C * H * S ^ 2
  let s := cube K ⌈S⌉₊
  let t := cube K ⌈R⌉₊
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hH) (one_le_pow₀ hS)
  have hs : Function.support f ⊆ (t : Set (𝓞 K)) := fun y hy =>
    mem_cube.mpr ((hSupp y hy).trans (Nat.le_ceil R))
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hh (y : 𝓞 K) : f y ≤ (if y ∈ s then (2 : ℝ) else 0) + B := by
    split_ifs with hy
    · exact (hTiny y).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      exact hBig y (le_of_not_ge (fun hl => hy (mem_cube.mpr (hl.trans (Nat.le_ceil S)))))
  refine (sum_le_sum (fun y _ => hh y)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply add_le_add
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_cubeR K hS)) (by norm_num)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  · exact mul_le_mul_of_nonneg_right (count_cubeR K hR) hB

theorem grid_bound_real (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ δ C : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 ≤ C ∧ 1 ≤ k ∧ GridBoundR K δ C k := by
  obtain ⟨A, hA, hlarge⟩ := shift_largeR K
  obtain ⟨C, hC, hsupp⟩ := smWeightR_support K
  have hn := deg_pos K
  have hn' : 0 < (deg K : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  have hA0 := zero_lt_one.trans_le hA
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨δ, 2 * 5 ^ deg K + (5 * C) ^ deg K * A, deg K + 1, hδ, hδ', ?_, by omega, ?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5))).trans (le_add_of_nonneg_right (by positivity))
  intro ψ L hψ a t r H hr hH ha ht0 N hN
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN'
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let S := (N : ℝ) ^ δ
  have hS : 1 ≤ S := Real.one_le_rpow hN' hδ.le
  have hS0 := zero_lt_one.trans_le hS
  have hs2 : S ^ 2 = (N : ℝ) ^ (1 / (deg K : ℝ)) := by
    unfold S δ
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1; push_cast; field_simp
  have hsN : S ^ (2 * deg K) = (N : ℝ) := by
    rw [pow_mul, hs2, one_div, Real.rpow_inv_natCast_pow hN0.le hn.ne']
  let f := fun y : 𝓞 K => ‖smWeightR ψ (nrm a * N) (a * y + t) - smWeightR ψ (nrm a * N) (a * y)‖
  have hsupp' (y : 𝓞 K) (hy : f y ≠ 0) : ht y ≤ C * H * S ^ 2 := by
    rw [hs2]
    by_cases h1 : smWeightR ψ (nrm a * N) (a * y + t) ≠ 0
    · exact hsupp hr hH ha ht0 hN h1
    · have h2 : smWeightR ψ (nrm a * N) (a * y + 0) ≠ 0 := by
        simp only [add_zero]
        intro hz
        exact hy (by dsimp only [f]; rw [not_not.mp h1, hz, sub_self, norm_zero])
      exact hsupp hr hH ha (by rw [ht_zero]; positivity) hN h2
  have htiny (y : 𝓞 K) : f y ≤ 2 := by
    have h1 := norm_smWeightR_le_one hψ (nrm a * N) (a * y + t)
    have h2 := norm_smWeightR_le_one hψ (nrm a * N) (a * y)
    exact (norm_sub_le _ _).trans (by linarith)
  have hbig (y : 𝓞 K) (hy : S ≤ ht y) : f y ≤ A * L * H / S :=
    hlarge hψ hr hH hS (fun v => (ha v).1) ht0 hy (nrm a * N) (Nat.mul_pos han hN)
  refine (grid_sum_boundR K f hS (by positivity) hC hH hsupp' htiny hbig).trans ?_
  have hh : 1 ≤ L * H ^ (deg K + 1) :=
    one_le_mul_of_one_le_of_one_le hψ.one_le (one_le_pow₀ hH)
  have hi : S ^ deg K * S ≤ S ^ (2 * deg K) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hS (by omega)
  have hSdiv : S ^ (2 * deg K) / S = (N : ℝ) ^ (1 - δ) := by
    rw [hsN, Real.rpow_sub hN0, Real.rpow_one]
  rw [← hSdiv, add_mul, add_mul, add_mul]
  apply add_le_add
  · calc 2 * (5 * S) ^ deg K = (2 * 5 ^ deg K) * S ^ deg K := by rw [mul_pow]; ring
      _ ≤ (2 * 5 ^ deg K) * (S ^ (2 * deg K) / S) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hS0).mpr hi) (by positivity)
      _ ≤ (2 * 5 ^ deg K) * (S ^ (2 * deg K) / S) * (L * H ^ (deg K + 1)) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · exact le_of_eq (by simp only [mul_pow, pow_mul, pow_succ]; ring)

section DesmoothR

private def countAtR (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (idealBall K n).card

private def countMassR (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, countAtR K k

private def sumMassR (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, qDirSum ξ k

omit [IsTotallyReal K] in
private lemma idealBall_monoR {n m : ℕ} (h : n ≤ m) : idealBall K n ⊆ idealBall K m := fun _ hI =>
  mem_idealBall.mpr ⟨(mem_idealBall.mp hI).1, (mem_idealBall.mp hI).2.trans h⟩

private lemma countAtR_mono (K : Type) [Field K] [NumberField K] : Monotone (countAtR K) :=
  fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (idealBall_monoR h))

private lemma countMassR_diff (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    countMassR K (n + h) - countMassR K n = ∑ k ∈ Finset.range h, countAtR K (n + k) := by
  rw [countMassR, countMassR, Finset.sum_range_add, add_sub_cancel_left]

private lemma countMassR_front (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    (h : ℝ) * countAtR K n ≤ countMassR K (n + h) - countMassR K n := by
  rw [countMassR_diff]
  calc _ = ∑ _ ∈ Finset.range h, countAtR K n := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => countAtR_mono K (Nat.le_add_right n k)

private lemma countMassR_back (K : Type) [Field K] [NumberField K] {n h : ℕ} (hh : h ≤ n) :
    countMassR K n - countMassR K (n - h) ≤ (h : ℝ) * countAtR K n := by
  have e := countMassR_diff K (n - h) h
  rw [Nat.sub_add_cancel hh] at e; rw [e]
  calc _ ≤ ∑ _ ∈ Finset.range h, countAtR K n := Finset.sum_le_sum fun k hk =>
        countAtR_mono K (by have := Finset.mem_range.mp hk; omega)
    _ = _ := by simp

omit [IsTotallyReal K] in
private lemma qDirSum_diff_leR {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) {n m : ℕ} (hnm : n ≤ m) :
    ‖qDirSum ξ m - qDirSum ξ n‖ ≤ countAtR K m - countAtR K n := by
  have h := idealBall_monoR (K := K) hnm
  rw [qDirSum, qDirSum, ← Finset.sum_sdiff_eq_sub h]
  calc _ ≤ ∑ I ∈ idealBall K m \ idealBall K n, ‖ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ idealBall K m \ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = _ := by rw [Finset.sum_sdiff_eq_sub h]; simp [countAtR]

omit [IsTotallyReal K] in
private lemma sumMassR_variation {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (n h : ℕ) :
    ‖sumMassR ξ (n + h) - sumMassR ξ n - (h : ℂ) * qDirSum ξ n‖ ≤
      countMassR K (n + h) - countMassR K n - (h : ℝ) * countAtR K n := by
  calc _ = ‖∑ k ∈ Finset.range h, (qDirSum ξ (n + k) - qDirSum ξ n)‖ := by
        simp [sumMassR, Finset.sum_range_add, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range h, ‖qDirSum ξ (n + k) - qDirSum ξ n‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range h, (countAtR K (n + k) - countAtR K n) :=
      Finset.sum_le_sum fun k _ => qDirSum_diff_leR hξ (Nat.le_add_right n k)
    _ = _ := by simp [countMassR_diff, Finset.sum_sub_distrib]

private lemma desmoothR_step {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℕ, 0 < (h : ℝ) ∧ h ≤ n ∧ (n : ℝ) ^ (1 - δ / 2) ≤ h ∧
      (h : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ / 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2) := Real.one_le_rpow hn' (by linarith)
  have hu : (n : ℝ) ^ (1 - δ / 2) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1 - δ / 2 ≤ 1 by linarith)
  have hc := Nat.le_ceil ((n : ℝ) ^ (1 - δ / 2))
  refine ⟨_, lt_of_lt_of_le zero_lt_one (hl.trans hc), Nat.ceil_le.mpr hu, hc, ?_⟩
  linarith only [hl, Nat.ceil_lt_add_one (zero_le_one.trans hl)]

omit [IsTotallyReal K] in
private lemma sumMassR_error {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ} {b : ℂ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D) (herr : SmError ξ δ D b)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ) ^ (1 - δ / 2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2 * n) :
    ‖sumMassR ξ m - (m : ℂ) ^ 2 * b‖ ≤ 4 * D * (h : ℝ) * R := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : 0 ≤ R := by rw [hR]; positivity
  rcases eq_or_ne m 0 with rfl | hm'
  · simp only [sumMassR, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self, norm_zero]
    positivity
  have hmpos : 0 < (m : ℝ) := by positivity
  have ht : (2 : ℝ) ^ (2 - δ) ≤ 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show 2 - δ ≤ 2 by linarith)
    norm_num [Real.rpow_two] at ht; exact ht
  have hpow : (m : ℝ) ^ (2 - δ) ≤ 4 * (h : ℝ) * R := by
    calc (m : ℝ) ^ (2 - δ) ≤ (2 * (n : ℝ)) ^ (2 - δ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)
      _ = (2 : ℝ) ^ (2 - δ) * (R * R) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le, hR, ← Real.rpow_add hn',
            show 1 - δ / 2 + (1 - δ / 2) = 2 - δ by ring]
      _ ≤ 4 * ((h : ℝ) * R) := mul_le_mul ht (mul_le_mul_of_nonneg_right hh hr) (by positivity) (by norm_num)
      _ = _ := by ring
  rw [sumMassR, ← sm_partial, show (m : ℂ) ^ 2 * b = m * (m * b) by ring, ← mul_sub,
    norm_mul, Complex.norm_natCast]
  calc _ ≤ (m : ℝ) * (D * (m : ℝ) ^ (1 - δ)) := mul_le_mul_of_nonneg_left (herr m (by omega)) hmpos.le
    _ = D * (m : ℝ) ^ (2 - δ) := by
      rw [show 2 - δ = 1 + (1 - δ) by ring, Real.rpow_add hmpos, Real.rpow_one]; ring
    _ ≤ D * (4 * (h : ℝ) * R) := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = _ := by ring

private lemma desmooth_real (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hmain : SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ) / 2)) :
    ∃ E : ℝ, 1 ≤ E ∧
    (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card : ℝ) - (N : ℝ) * dedekindZeta_residue K| ≤
      E * (N : ℝ) ^ (1 - δ / 2)) ∧
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → ∀ D : ℝ, 1 ≤ D →
      SmError ξ δ D 0 → DirBound ξ (δ / 2) (E * D) := by
  have hr := (dedekindZeta_residue_pos K).le
  have hL : 0 ≤ 8 * C + dedekindZeta_residue K := by positivity
  have hcnt : ∀ {n h : ℕ}, 1 ≤ n → 0 < (h : ℝ) → h ≤ n →
      (n : ℝ) ^ (1 - δ / 2) ≤ h → (h : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ / 2) →
      |countAtR K n - (n : ℝ) * dedekindZeta_residue K| ≤
        (8 * C + dedekindZeta_residue K) * (n : ℝ) ^ (1 - δ / 2) ∧
      countMassR K (n + h) - countMassR K n - (h : ℝ) * countAtR K n ≤
        2 * (8 * C + dedekindZeta_residue K) * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) := by
    intro n h hn hp hle hl hu
    have hcm : ∀ {m : ℕ}, m ≤ 2 * n →
        |countMassR K m - (m : ℝ) ^ 2 * dedekindZeta_residue K / 2| ≤
          4 * C * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) := by
      intro m hm
      have e : sumMassR (idealOne K) m = (countMassR K m : ℂ) := by
        simp [sumMassR, qDirSum_idealOne, countMassR, countAtR]
      have h' := sumMassR_error hδ hδ' hC hmain hn rfl hl hm
      rw [e, show (countMassR K m : ℂ) - (m : ℂ) ^ 2 * ((dedekindZeta_residue K : ℂ) / 2) =
        ((countMassR K m - (m : ℝ) ^ 2 * dedekindZeta_residue K / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at h'
      exact h'
    have e₀ := abs_le.mp (hcm (show n ≤ 2 * n by omega))
    have e₁ := (abs_le.mp (hcm (show n + h ≤ 2 * n by omega))).2
    have e₂ := (abs_le.mp (hcm (show n - h ≤ 2 * n by omega))).2
    rw [Nat.cast_add] at e₁; rw [Nat.cast_sub hle] at e₂
    have eqd : (h : ℝ) ^ 2 * dedekindZeta_residue K / 2 ≤
        dedekindZeta_residue K * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) := by
      linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (h : ℝ) * dedekindZeta_residue K by positivity)]
    have ef : countMassR K (n + h) - countMassR K n ≤
        (h : ℝ) * n * dedekindZeta_residue K +
          (8 * C + dedekindZeta_residue K) * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) := by
      linarith only [e₀.1, e₁, eqd]
    have eb : (h : ℝ) * n * dedekindZeta_residue K -
        (8 * C + dedekindZeta_residue K) * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) ≤
        (h : ℝ) * countAtR K n := by
      linarith only [e₀.1, e₂, eqd, countMassR_back K hle]
    refine ⟨abs_le.mpr ⟨(mul_le_mul_iff_right₀ hp).mp (by linarith only [eb]),
      (mul_le_mul_iff_right₀ hp).mp (by linarith only [ef, countMassR_front K n h])⟩,
      by linarith only [ef, eb]⟩
  refine ⟨8 + 2 * (8 * C + dedekindZeta_residue K), by linarith only [hL], ?_, ?_⟩
  · intro n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmoothR_step hδ hδ' hn
    exact (hcnt hn hp hle hl hu).1.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity))
  · intro ξ hξ D hD herr n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmoothR_step hδ hδ' hn
    have hv := (hcnt hn hp hle hl hu).2
    have e₀ := sumMassR_error hδ hδ' hD herr hn rfl hl (show n ≤ 2 * n by omega)
    have e₁ := sumMassR_error hδ hδ' hD herr hn rfl hl (show n + h ≤ 2 * n by omega)
    simp only [mul_zero, sub_zero] at e₀ e₁
    have e₂ := (sumMassR_variation hξ n h).trans hv
    have e₃ := norm_sub_le (sumMassR ξ (n + h) - sumMassR ξ n)
      (sumMassR ξ (n + h) - sumMassR ξ n - (h : ℂ) * qDirSum ξ n)
    rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at e₃
    change ‖qDirSum ξ n‖ ≤ _
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [e₀, e₁, e₂, e₃, norm_sub_le (sumMassR ξ (n + h)) (sumMassR ξ n),
      mul_le_mul_of_nonneg_left hD (show 0 ≤ (8 * C + dedekindZeta_residue K) * (h : ℝ) * (n : ℝ) ^ (1 - δ / 2) by positivity)]

end DesmoothR

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma sm_zeroR (ψ : Arch K → ℂ) (N : ℕ) : smWeightR ψ N 0 = 0 := by
  rw [smWeightR, emb_zero, shapeR_zero, Complex.ofReal_zero, mul_zero, zero_mul]

private lemma smWeightR_finite {ψ : Arch K → ℂ} {L : ℝ} (_hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) : (Function.support (smWeightR ψ N)).Finite := by
  let U (I : Ideal (𝓞 K)) :=
    Function.support (fun u : (𝓞 K)ˣ => shapeR (emb (u : 𝓞 K) * emb (gen I)))
  let S (I : Ideal (𝓞 K)) := (fun u : (𝓞 K)ˣ => gen I * (u : 𝓞 K)) '' U I
  have hS (I : Ideal (𝓞 K)) : (S I).Finite := (shapeR_finite (gen I)).image _
  refine ((idealBall K N).finite_toSet.biUnion (t := S) (fun I _ => hS I)).subset ?_
  intro x hx
  change smWeightR ψ N x ≠ 0 at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (sm_zeroR _ _)
  have hn : nrm x ≤ N := by
    by_contra! h
    exact hx (by rw [smWeightR, tri_of_lt hN h, Complex.ofReal_zero, zero_mul, zero_mul])
  have hs : shapeR (emb x) ≠ 0 := by
    intro h; exact hx (by rw [smWeightR, h, Complex.ofReal_zero, mul_zero, zero_mul])
  have hi : spanI x ∈ idealBall K N :=
    mem_idealBall.mpr ⟨mt spanI_eq_zero.mp hx0, by rwa [absNorm_spanI]⟩
  obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp (show spanI x = spanI x from rfl)
  refine Set.mem_iUnion₂.mpr ⟨spanI x, hi, u, ?_, hu.symm⟩
  change shapeR (emb (u : 𝓞 K) * emb (gen (spanI x))) ≠ 0
  rwa [← emb_mul, mul_comm, ← hu]

private def genEquivR {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K), spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩⟩) (by
    constructor
    · intro u v h; exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
    · intro z; obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp z.property; exact ⟨u, Subtype.ext hu.symm⟩)

private lemma sum_shapeR_orbits {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (b : ℂ) (F : 𝓞 K → ℂ)
    (hf : (Function.support F).Finite) (hzero : F 0 = 0)
    (he : ∀ x, x ≠ 0 → F x =
      b * ((tri N (nrm x) : ℂ) * ξ (spanI x)) * (shapeR (emb (a * x)) : ℂ)) :
    (∑ᶠ x, F x) = b * smCount ξ N := by
  have hsum : Summable F := summable_of_hasFiniteSupport hf
  have hpart := hsum.hasSum.tsum_fiberwise spanI
  change HasSum (fun I : Ideal (𝓞 K) => ∑' x : {z : 𝓞 K // spanI z = I}, F x.val) (∑' x, F x) at hpart
  calc
    _ = ∑' x, F x := (tsum_eq_finsum hf).symm
    _ = ∑' I : Ideal (𝓞 K), ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := hpart.tsum_eq.symm
    _ = ∑ I ∈ idealBall K N, ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := by
      refine tsum_eq_sum fun I hI => ?_
      refine (tsum_congr (g := fun _ => (0 : ℂ)) fun x => ?_).trans tsum_zero
      by_cases hx : x.val = 0
      · rw [hx, hzero]
      have hlarge : N < nrm x.val := by
        by_contra! hn
        exact hI (x.property ▸ mem_idealBall.mpr ⟨mt spanI_eq_zero.mp hx, (absNorm_spanI x.val).le.trans hn⟩)
      rw [he _ hx, tri_of_lt hN hlarge, Complex.ofReal_zero, zero_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [smCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hI0 := (mem_idealBall.mp hI).1
      have hg := gen_ne_zero hI0
      rw [← (genEquivR hI0).tsum_eq]
      have hunit (u : (𝓞 K)ˣ) :
          F (gen I * (u : 𝓞 K)) =
            b * ((tri N (Ideal.absNorm I) : ℂ) * ξ I) *
              (shapeR (emb (u : 𝓞 K) * emb (a * gen I)) : ℂ) := by
        have hu : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
        rw [he _ (mul_ne_zero hg u.ne_zero), ← absNorm_spanI, hu,
          show a * (gen I * (u : 𝓞 K)) = (u : 𝓞 K) * (a * gen I) by ring, emb_mul (u : 𝓞 K)]
      change (∑' u : (𝓞 K)ˣ, F (gen I * (u : 𝓞 K))) = _
      simp_rw [hunit]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, (shapeR_hasSum (mul_ne_zero ha hg)).tsum_eq,
        Complex.ofReal_one, mul_one]

private lemma sm_orbitR {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
    {d : 𝓞 K} (_hd : d ≠ 0) (χ : QChar d) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) :
    (∑ᶠ x : 𝓞 K, qCharEval χ x * smWeightR ψ N x) = smCount ξ N := by
  have hf := (smWeightR_finite hψ hN).subset
    (Function.support_mul_subset_right (qCharEval χ) (smWeightR ψ N))
  refine (sum_shapeR_orbits hN (one_ne_zero : (1 : 𝓞 K) ≠ 0) ξ 1
    (fun x => qCharEval χ x * smWeightR ψ N x) hf ?_ ?_).trans (one_mul _)
  · rw [sm_zeroR, mul_zero]
  · intro x hx; rw [smWeightR, hξ x hx, one_mul, one_mul]; ring

private lemma sm_orbit_mulR {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeightR ψ (nrm a * N) (a * y)) = ψ (emb a) * smCount ξ N := by
  have hna : 0 < nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hinj : Function.Injective (fun y => a * y) := fun _ _ h => mul_left_cancel₀ ha h
  have hf := (smWeightR_finite hψ (Nat.mul_pos hna hN)).preimage hinj.injOn
  refine sum_shapeR_orbits hN ha ξ (ψ (emb a)) (fun y => smWeightR ψ (nrm a * N) (a * y)) hf ?_ ?_
  · rw [mul_zero, sm_zeroR]
  · intro x hx
    have ht : tri (nrm a * N) (nrm (a * x)) = tri N (nrm x) := by
      rw [nrm_mul, tri, tri, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : (nrm a : ℝ) ≠ 0)]
    rw [smWeightR, ht, hξ x hx, emb_mul, hψ.mul (emb_ne_zero ha) (emb_ne_zero hx)]; ring

private lemma sm_orbit_pureR {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeightR ψ N y) = smCount ξ N := by
  have h1 : ψ (emb (1 : 𝓞 K)) = 1 := by
    rw [← hξ _ one_ne_zero, show spanI (1 : 𝓞 K) = 1 by rw [spanI, Ideal.span_singleton_one, Ideal.one_eq_top], map_one]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, h1] using
    sm_orbit_mulR hψ hN one_ne_zero ξ hξ

omit [IsTotallyReal K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma pure_regular_lowerR {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, 2 * r ≤ ‖x v‖ := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (fun v => ‖x v‖) Finset.univ_nonempty
  have hpos := norm_pos_iff.mpr (hx v)
  refine ⟨‖x v‖ / 2, by positivity, fun w => by linarith only [hv w (Finset.mem_univ w)]⟩

omit [IsTotallyReal K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma goodMode_continuousAtR {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) : ContinuousAt ψ x := by
  obtain ⟨r, hr, hx'⟩ := pure_regular_lowerR hx
  have hL : 0 < L := zero_lt_one.trans_le hψ.one_le
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min r (ε * r / L), by positivity, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy
  have hy' : ∀ v, r ≤ ‖y v‖ := fun v => by
    have hd : ‖y v - x v‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) v
    have hm := norm_sub_norm_le (x v) (y v)
    rw [norm_sub_rev] at hm
    linarith only [hy₁, hx' v, hd, hm]
  refine (hψ.lip y x r hr hy' (fun v => by linarith only [hx' v, hr])).trans_lt ?_
  rw [div_lt_iff₀ hr, mul_comm L]
  exact (lt_div_iff₀ hL).mp hy₂

private lemma pure_sm_errorR {δ C : ℝ} {k : ℕ} (hδ : 0 < δ) (hC : 1 ≤ C) (hg : GridBoundR K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    ∃ b : ℂ, SmError ξ δ (C * L) b ∧ Tendsto (smRatio ξ) atTop (𝓝 b) ∧
      (¬ TrivialModeR ψ → b = 0) := by
  have hnorm (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
    by_cases hI : I = 0
    · rw [hI, map_zero, norm_zero]; exact zero_le_one
    have hi := gen_ne_zero hI
    rw [← spanI_gen I, hξ _ hi, hψ.norm _ (emb_ne_zero hi)]
  have hcmp : ∀ {a : 𝓞 K} (ha : a ≠ 0) (rep : QMod a → 𝓞 K) (_hrep : ∀ u, qModMk a (rep u) = u)
      {r H : ℝ} (_hr : 0 < r) (_hH : 1 ≤ H)
      (_hreg : ∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H * r) (_ht : ∀ u, ht (rep u) ≤ H * r)
      (N : ℕ) (_hN : 1 ≤ N),
      ‖smCount ξ (nrm a * N) - (nrm a : ℂ) * ψ (emb a) * smCount ξ N‖ ≤
        (nrm a : ℝ) * (C * L * H ^ k) * (N : ℝ) ^ (1 - δ) := by
    intro a ha rep hrep r H hr hH hreg ht N hN
    have hna : 0 < nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
    have hbig : 1 ≤ nrm a * N := Nat.mul_pos hna hN
    have hc := norm_finsum_sub_nrm_mul_le ha rep hrep (smWeightR ψ (nrm a * N))
      (smWeightR_finite hψ hbig) (fun u => hg hψ hr hH hreg (ht u) N hN)
    rw [sm_orbit_pureR hψ hbig ξ hξ, sm_orbit_mulR hψ hN ha ξ hξ, ← mul_assoc, ← mul_assoc] at hc
    exact hc
  have hdil : DilationBound ξ δ (C * L) := by
    intro N m hN hm
    have ha : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hr : 0 < (m : ℝ) := by exact_mod_cast hm
    have he : emb (m : 𝓞 K) = (m : ℝ) • emb (1 : 𝓞 K) := by funext v; simp [emb, Complex.real_smul]
    have hmode : ψ (emb (m : 𝓞 K)) = 1 := by
      rw [he, hψ.scale _ (emb_ne_zero one_ne_zero) _ hr, ← hξ _ one_ne_zero,
        show spanI (1 : 𝓞 K) = 1 by rw [spanI, Ideal.span_singleton_one, Ideal.one_eq_top], map_one]
    have hreg (v : InfinitePlace K) : (m : ℝ) ≤ ‖emb (m : 𝓞 K) v‖ ∧ ‖emb (m : 𝓞 K) v‖ ≤ 1 * (m : ℝ) := by
      simp [emb]
    simpa only [hmode, mul_one, one_pow, nrm_natCast, Nat.cast_pow] using
      hcmp ha (qRepNat K hm) (qModMk_qRepNat K hm) hr le_rfl hreg
        (fun u => by rw [one_mul]; exact ht_qRepNat_le K hm u) N hN
  obtain ⟨b, hb, ht⟩ := sm_limit hnorm hδ (one_le_mul_of_one_le_of_one_le hC hψ.one_le) hdil
  refine ⟨b, hb, ht, ?_⟩
  intro hnt
  unfold TrivialModeR at hnt
  push Not at hnt
  obtain ⟨a, ha, hmode⟩ := exists_nontrivial_emb_real hψ.scale (goodMode_continuousAtR hψ) hnt
  obtain ⟨r, hr, hlo⟩ := pure_regular_lowerR (emb_ne_zero ha)
  let H := max 1 (max ‖emb a‖ (nrm a : ℝ) / r)
  have hH : 1 ≤ H := le_max_left _ _
  have hu : max ‖emb a‖ (nrm a : ℝ) ≤ H * r := (div_le_iff₀ hr).mp (le_max_right _ _)
  have hreg (v : InfinitePlace K) : r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H * r :=
    ⟨by linarith only [hr, hlo v], (norm_le_pi_norm (emb a) v).trans ((le_max_left _ _).trans hu)⟩
  have hrep (u : QMod a) : CMGold.ht (qRep ha u) ≤ H * r :=
    (ht_qRep_le ha u).trans ((le_max_right _ _).trans hu)
  have hm : 1 ≤ nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  exact sm_limit_zero_of_twist ht hm hmode hδ (hcmp ha (qRep ha) (qModMk_qRep ha) hr hH hreg hrep)

private lemma goodMode_const_oneR (K : Type) [Field K] [NumberField K] :
    GoodMode (fun _ : Arch K => (1 : ℂ)) 1 where
  one_le := le_rfl
  norm _ _ := norm_one
  mul _ _ := (one_mul _).symm
  scale _ _ _ _ := rfl
  lip _ _ _ _ _ _ := by rw [sub_self, norm_zero]; positivity

omit [IsTotallyReal K] in
private lemma pure_ideal_of_principalR {d : 𝓞 K} {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval (1 : QChar d) x * ψ (emb x)) :
    ∃ η : Ideal (𝓞 K) →*₀ ℂ, ∀ x : 𝓞 K, x ≠ 0 → η (spanI x) = ψ (emb x) := by
  have hu (u : (𝓞 K)ˣ) :
      qCharEval (1 : QChar (1 : 𝓞 K)) (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1 := by
    have h := hξ u u.ne_zero
    have hs : spanI (u : 𝓞 K) = 1 := by
      rw [spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.one_eq_top]
    rw [hs, map_one, qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u)] at h
    rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit 1 u)]
    exact h.symm
  obtain ⟨η, _, hη⟩ := exists_charIdeal one_ne_zero 1 ψ hψ.norm hψ.mul hu
  refine ⟨η, fun x hx => ?_⟩
  rw [hη x hx, qCharEval_one_apply, ite_eq_left isCoprime_one_right, one_mul]

/-- Main totally-real lattice cancellation theorem: yields both sharp ideal count and
`DirBound` for all nontrivial `(χ, ψ)` modes. -/
theorem lattice_bound_real (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ δ E : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 ≤ E ∧ 1 ≤ k ∧ LatticeBoundR K δ E k := by
  obtain ⟨δ, C, k, hδ, hδ', hC, hk, hg⟩ := grid_bound_real K
  have h2C : 1 ≤ 2 * C := by linarith
  have hmain : SmError (idealOne K) δ (2 * C) ((dedekindZeta_residue K : ℂ) / 2) := by
    have hξ (x : 𝓞 K) (hx : x ≠ 0) : idealOne K (spanI x) = 1 :=
      idealOne_apply (mt spanI_eq_zero.mp hx)
    obtain ⟨b, hm, ht, _⟩ := pure_sm_errorR hδ hC hg (goodMode_const_oneR K) (idealOne K) hξ
    rw [tendsto_nhds_unique ht (sm_limit_idealOne K), mul_one] at hm
    intro N hN
    exact (hm N hN).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨E, hE, hcount, hsharp⟩ := desmooth_real K hδ hδ' h2C hmain
  refine ⟨δ / 2, E * (2 * C), k, by positivity, by linarith,
    one_le_mul_of_one_le_of_one_le hE h2C, hk, ?_, ?_⟩
  · intro N hN
    exact (hcount N hN).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h2C) (by positivity))
  · intro d hd χ ψ L hψ hmode ξ hnorm hξ
    have hn : 1 ≤ (nrm d : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))
    have hsm : SmError ξ δ (2 * C * L * (nrm d : ℝ) ^ k) 0 := by
      intro N hN
      let Err := C * L * (nrm d : ℝ) ^ k * (N : ℝ) ^ (1 - δ)
      have hshift (t : 𝓞 K) (ht : ht t ≤ (nrm d : ℝ)) :
          ∑ᶠ y, ‖smWeightR ψ N (y + t) - smWeightR ψ N y‖ ≤ Err := by
        have hreg (v : InfinitePlace K) :
            1 ≤ ‖emb (1 : 𝓞 K) v‖ ∧ ‖emb (1 : 𝓞 K) v‖ ≤ (nrm d : ℝ) * 1 := by
          simpa only [emb_one, Pi.one_apply, norm_one, mul_one] using And.intro le_rfl hn
        simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, Err] using
          hg hψ zero_lt_one hn hreg (t := t) (by rwa [mul_one]) N hN
      rw [mul_zero, sub_zero, ← sm_orbitR hψ hN hd χ ξ hξ,
        show 2 * C * L * (nrm d : ℝ) ^ k * (N : ℝ) ^ (1 - δ) = Err + Err by unfold Err; ring]
      have hf := smWeightR_finite hψ hN
      have hL0 : 0 ≤ L := zero_le_one.trans hψ.one_le
      have hC0 : 0 ≤ C := zero_le_one.trans hC
      by_cases hχ : χ = 1
      · subst χ
        obtain ⟨η, hη⟩ := pure_ideal_of_principalR hψ ξ hξ
        obtain ⟨b, hb, _, hz⟩ := pure_sm_errorR hδ hC hg hψ η hη
        have hp := hb N hN
        rw [hz (hmode.resolve_left (fun h => h rfl)), mul_zero, sub_zero] at hp
        refine (norm_finsum_qCharEval_mul_le_add hd 1 _ hf hshift).trans ?_
        rw [sm_orbit_pureR hψ hN η hη]
        have hpow : C * L ≤ C * L * (nrm d : ℝ) ^ k :=
          le_mul_of_one_le_right (mul_nonneg hC0 hL0) (one_le_pow₀ hn)
        exact add_le_add (hp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) le_rfl
      · exact (norm_finsum_qCharEval_mul_le hd hχ _ hf hshift).trans
          (le_add_of_nonneg_right (by unfold Err; positivity))
    have hD := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h2C hψ.one_le) (one_le_pow₀ (n := k) hn)
    simpa only [mul_assoc] using hsharp ξ hnorm _ hD hsm

/-- Specialization of `LatticeBoundR` to sign-twisted finite characters (`RayBoundR`). -/
theorem LatticeBoundR.ray {δ C : ℝ} {k : ℕ} (hC : 1 ≤ C) (hl : LatticeBoundR K δ C k) :
    ∃ C' : ℝ, 1 ≤ C' ∧ RayBoundR K δ C' k := by
  obtain ⟨A, _hA, hmode⟩ := modeR_goodMode K
  let L0 : ℝ := A * (‖fun _ : Fin (NumberField.Units.rank K) => ((0 : ℤ) : ℝ)‖ + 1)
  have hL0 : 1 ≤ L0 := (hmode (1 : QChar (1 : 𝓞 K)) (0, fun _ => false)).1.one_le
  refine ⟨C * L0, one_le_mul_of_one_le_of_one_le hC hL0, ?_⟩
  intro d hd χ hχ e ξ hξ
  have hnorm (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
    by_cases hI : I = 0
    · rw [hI, map_zero, norm_zero]; exact zero_le_one
    rw [← spanI_gen I, hξ _ (gen_ne_zero hI), norm_mul, sgnChar_norm, mul_one]
    exact norm_qCharEval_le_one hd χ _
  have hme_eq : modeR (1 : QChar (1 : 𝓞 K)) (0, e) = sgnChar e := by
    funext x
    have hcl : posCharLin (1 : QChar (1 : 𝓞 K)) (posLogCoord x) = 0 := by
      unfold posCharLin
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit (1 : 𝓞 K) (posUnit i))]
      simp [unitPhase]
    simp [modeR, radModeR, hcl, fourierWave, circleE_zero]
  have hsgn_good : GoodMode (sgnChar e) L0 := by
    rw [← hme_eq]
    exact (hmode (1 : QChar (1 : 𝓞 K)) (0, e)).1
  simpa only [mul_assoc] using hl.2 hd hsgn_good (Or.inl hχ) ξ hnorm hξ

end PID
end Shanks7
end

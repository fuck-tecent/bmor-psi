import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent

/- Adapted from the local residues and full cancellation teams, using the verified
   Ogp07CancellationBoth development of meredith2328. -/
namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common
noncomputable section

def height {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊

def spanSize {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) : ℕ :=
  (polyScale P * N) / 2

def slotLen {k : ℕ} (N M : ℕ) (i : Fin (k+1)) : ℕ := if i = 0 then N else M

def cut (H : ℕ) (f : ℕ → ℂ) (x : ℤ) : ℂ :=
  if x ∈ Finset.Icc (1 : ℤ) (H : ℤ) then f x.toNat else 0

def fullSlot {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (j : Fin (k+1)) : Prop :=
  ∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P

def corr {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ) : ℂ :=
  ∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat

def diffSum {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (u : Fin (k+1) → ℤ → ℂ) (h : ℤ) : ℂ :=
  ((((N : ℝ) * (height P N : ℝ))⁻¹ : ℝ) : ℂ) *
    ∑ y ∈ Finset.Icc 1 (height P N), ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ i, Peluse.delta1 h (u i) (x + (P i).eval (y : ℤ))

def manyShifts {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (u : Fin (k+1) → ℤ → ℂ) (t : ℝ) : Prop :=
  (Real.exp (-t)) ^ 2 * (N : ℝ) / 2 ≤
    (((Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).filter
      (fun h => (Real.exp (-t)) ^ 2 / 4 ≤ ‖diffSum P N u h‖)).card : ℝ)

/-- The nonzero top differences may have different leading coefficients. -/
structure Directions (d : ℕ) where
  r : ℕ
  m : ℕ
  hm : 2 ≤ m
  p : Fin m → Peluse.MPoly d r
  nz : ∀ i, p i ≠ 0
  shape : ∀ i v, p i v ≠ 0 →
    (∀ l, (v l).val ≤ 1) ∧ (∑ l, (v l).val) = d - 1

/-- A local box moment with one common scale for the auxiliary variables. -/
def localMoment {d : ℕ} (Q : Directions d) (M H : ℕ) (g : ℤ → ℂ) : ℝ :=
  (((2 * H + 1 : ℕ) : ℝ) ^ Q.r)⁻¹ *
    ∑ v ∈ Fintype.piFinset (fun _ : Fin Q.r => Finset.Icc (-(H : ℤ)) H),
      (M : ℝ)⁻¹ * Peluse.boxPowR
        (fun i => (Peluse.DirWeight.unifSymm (2 * H)).scale (Peluse.evalMPoly (Q.p i) v)) g

def HasBox {d : ℕ} (Q : Directions d) (M Y : ℕ) (g : ℤ → ℂ) (u : ℝ) : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ H ≤ Y ∧ (Y : ℝ) * Real.exp (-u) ≤ H ∧
    Real.exp (-u) ≤ localMoment Q M H g

abbrev Cyc (M : ℕ) := ZMod (5 * M + 1)

def padded (M H : ℕ) (f : ℕ → ℂ) : Cyc M → ℂ :=
  PeluseExt.periodizeIcc (5 * M + 1) 1 H (cut H f)

end
end Conjectures.Goldbach.Ogp07.LawCount

namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common

-- Adapted from meredith2328, Ogp07CancellationBoth.PeluseWeightExit, valid_sum_eq_extSlot_sum.
private lemma corr_eq_cut {k N : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hD : 1 ≤ PolyDeg P) (h0 : P 0 = 0) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ) :
    corr P N f w = ∑ y ∈ Finset.Icc 1 (height P N), w y *
      ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ i, cut (slotLen N (spanSize P N) i) (f i) (x + (P i).eval (y : ℤ)) := by
  unfold corr polyValid
  rw [Finset.sum_filter, polyBox, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  have hImg : Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      omega
  rw [hImg, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hPos : ∀ i, 0 < polyVal P (x, y) i
  · rw [ite_eq_left hPos]
    refine congrArg (w y * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have hMemV : (x, y) ∈ polyValid P N :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hPos⟩
    have hm : (x : ℤ) + (P i).eval (y : ℤ) ∈
        Finset.Icc (1 : ℤ) (slotLen N (spanSize P N) i : ℤ) := by
      rw [Finset.mem_Icc, slotLen]
      split
      · next hi =>
          subst i
          rw [h0, Polynomial.eval_zero, add_zero]
          exact_mod_cast Finset.mem_Icc.mp hx
      · have hnat : ((x : ℤ) + (P i).eval (y : ℤ)).toNat ∈ Finset.Icc 1 (spanSize P N) :=
          polyVal_mem_Icc_halfX hD hMemV i
        rw [Finset.mem_Icc] at hnat
        omega
    rw [cut, ite_eq_left hm]
    rfl
  · rw [ite_eq_right hPos]
    obtain ⟨i, hi⟩ := not_forall.mp hPos
    symm
    apply mul_eq_zero_of_right
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold cut
    refine ite_eq_right fun h => hi ?_
    exact (Finset.mem_Icc.mp h).1

theorem shifts_of_corr {k N : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hD : 1 ≤ PolyDeg P) (h0 : P 0 = 0) (hN : 1 ≤ N)
    (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ)
    (hf : ∀ i n, 0 < n → ‖f i n‖ ≤ 1) (hw : ∀ y, ‖w y‖ ≤ 1)
    {t : ℝ} (hbig : ((polyBox P N).card : ℝ) * Real.exp (-t) < ‖corr P N f w‖) :
    manyShifts P N (fun i => cut (slotLen N (spanSize P N) i) (f i)) t := by
  let u := fun i => cut (slotLen N (spanSize P N) i) (f i)
  have hY : 1 ≤ height P N :=
    Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by positivity))
  have hu0 : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (N : ℤ) → u 0 n = 0 := by
    intro n hn
    simp [u, slotLen, cut, hn]
  have hu1 : ∀ i n, ‖u i n‖ ≤ 1 := by
    intro i n
    unfold u cut
    split
    · next h =>
        have hpos := (Finset.mem_Icc.mp h).1
        exact hf i _ (by omega)
    · simp
  let ρ := ((N : ℝ) * (height P N : ℝ))⁻¹ *
    ‖∑ y ∈ Finset.Icc 1 (height P N), w y *
      ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖
  have hρ : Real.exp (-t) ≤ ρ := by
    have hcard : ((polyBox P N).card : ℝ) = (N : ℝ) * (height P N : ℝ) := by
      rw [polyBox, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      simp [height]
    rw [hcard, corr_eq_cut hD h0 f w] at hbig
    exact (le_inv_mul_iff₀ (by positivity : 0 < (N : ℝ) * (height P N : ℝ))).mpr hbig.le
  have hsq := pow_le_pow_left₀ (Real.exp_pos (-t)).le hρ 2
  have hs := (PeluseExt.good_shifts_card_lower hN hY h0 hu0 hu1 hw).2
  unfold manyShifts
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg N)) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  refine hs.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro h hh
  obtain ⟨hh1, hh2⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_filter.mpr ⟨hh1, (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 4)).trans hh2⟩

end Conjectures.Goldbach.Ogp07.LawCount

namespace Conjectures.Goldbach.Ogp07.LawCount

open Conjectures.Goldbach.Ogp07.PeluseExt

/-- Each shift contributes a distinct nonnegative summand to the next cube moment. -/
theorem lift_moment {N M s : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hs : 2 ≤ s)
    (v : Cyc M → ℂ) (T : Finset ℤ)
    (hT : T ⊆ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1))
    {a : ℝ} (ha : ∀ h ∈ T, a ≤ gU (5 * M + 1) s (zDelta1 (h : Cyc M) v)) :
    (T.card : ℝ) * a ≤ ((5 * M + 1 : ℕ) : ℝ) * gU (5 * M + 1) (1 + s) v := by
  classical
  let R := 5 * M + 1
  let e : ℤ → Fin 1 → Cyc M :=
    fun h => Fin.cons (α := fun _ => Cyc M) (h : Cyc M) Fin.elim0
  have hI : ∀ x ∈ T, x ∈ Finset.Icc (1 - (N : ℤ)) (1 - (N : ℤ) + (R : ℤ) - 1) := by
    intro x hx
    have h := Finset.mem_Icc.mp (hT hx)
    rw [Finset.mem_Icc]
    unfold R
    omega
  have hinj : Set.InjOn e (T : Set ℤ) := by
    intro x hx y hy he
    have hxy : (x : Cyc M) = (y : Cyc M) := congrFun he 0
    apply (dvd_sub_iff_eq_of_mem_Icc (hI x hx) (hI y hy)).mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ R).mp
    rw [Int.cast_sub, hxy, sub_self]
  have hΔ : ∀ h, zDelta (e h) v = zDelta1 (h : Cyc M) v := by
    intro h
    funext x
    unfold e
    rw [zDelta_cons, zDelta_zero]
  calc
    _ = ∑ _h ∈ T, a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ T.image e, gU R s (zDelta w v) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [hΔ]
      exact ha h hh
    _ ≤ ∑ w : Fin 1 → Cyc M, gU R s (zDelta w v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
        (gUC_real_nonneg R s hs (zDelta w v)).2
    _ = (R : ℝ) * gU R (1 + s) v := by
      have hR : (R : ℝ) ≠ 0 := by
        have hM : 1 ≤ M := hN.trans hNM
        exact_mod_cast (show R ≠ 0 by unfold R; omega)
      unfold gU
      rw [gUC_add_eq, pow_one, Complex.re_ofReal_mul, Complex.re_sum, ← mul_assoc,
        mul_inv_cancel₀ hR, one_mul]

end Conjectures.Goldbach.Ogp07.LawCount


namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.Peluse
noncomputable section

open scoped Classical
namespace PetCore

-- Adapted from Ogp07CancellationBoth.PelusePET and PelusePETAnalytic
-- by meredith2328. Keep support and degree data independently for each
-- difference, allowing arbitrary nonzero coefficients.

def HasShape {d r : ℕ} (deg : ℕ) (p : MPoly d r) : Prop :=
  p ≠ 0 ∧ ∀ u : Fin r → Fin (d + 1), p u ≠ 0 →
    (∀ k : Fin r, (u k).val ≤ 1) ∧ (∑ k : Fin r, (u k).val = deg)

set_option maxHeartbeats 2000000 in
lemma hasShape_embed {d r : ℕ} {deg : ℕ} {p : MPoly d r}
    (hp : HasShape deg p) :
    HasShape deg (embedMPoly p) := by
  refine ⟨fun h0 => hp.1 (embedMPoly_injective (h0.trans embedMPoly_zero.symm)), fun u hu => ?_⟩
  have hlast : (u (Fin.last r)).val = 0 := by
    by_contra hne
    exact hu (by simp [embedMPoly, hne])
  have hpv : p (fun k => u (Fin.castSucc k)) ≠ 0 := by
    simpa [embedMPoly, hlast] using hu
  obtain ⟨h1, h2⟩ := hp.2 _ hpv
  refine ⟨fun k => ?_, ?_⟩
  · cases k using Fin.lastCases with
    | last => omega
    | cast j => exact h1 j
  · rw [Fin.sum_univ_castSucc, hlast, add_zero]; exact h2

set_option maxHeartbeats 2000000 in
lemma hasShape_mulLastVar {d r : ℕ} (hd : 1 ≤ d) {m : ℤ} (hm : m ≠ 0)
    {deg : ℕ} {p : MPoly d r} (hp : HasShape deg p) :
    HasShape (deg + 1) (mulLastVar hd m p) := by
  refine ⟨?_, fun u hu => ?_⟩
  · intro h0
    have hex : ∃ v, p v ≠ 0 := by by_contra h; push Not at h; exact hp.1 (funext h)
    obtain ⟨v, hv⟩ := hex
    have := congrFun h0 (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩)
    simp only [mulLastVar, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, Pi.zero_apply,
      mul_eq_zero] at this
    rcases this with hm0 | hv0
    · exact hm hm0
    · exact hv hv0
  · have hlast : (u (Fin.last r)).val = 1 := by
      by_contra hne; exact hu (by simp [mulLastVar, hne])
    have hpv : p (fun k => u (Fin.castSucc k)) ≠ 0 := by
      intro h0; exact hu (by simp [mulLastVar, hlast, h0])
    obtain ⟨h1, h2⟩ := hp.2 _ hpv
    refine ⟨fun k => ?_, ?_⟩
    · cases k using Fin.lastCases with
      | last => omega
      | cast j => exact h1 j
    · rw [Fin.sum_univ_castSucc, hlast, h2]

-- The two summands have last exponents one and zero, so the first
-- summand supplies a witness even when their coefficients differ.
set_option maxHeartbeats 2000000 in
lemma hasShape_mulLastVar_add_embed {d r : ℕ} (hd : 1 ≤ d) {m : ℤ} (hm : m ≠ 0)
    {deg : ℕ} {p₁ p₂ : MPoly d r}
    (hp₁ : HasShape deg p₁)
    (hp₂ : HasShape (deg + 1) p₂) :
    HasShape (deg + 1) (mulLastVar hd m p₁ + embedMPoly p₂) := by
  have hm1 := hasShape_mulLastVar hd hm hp₁
  have hm2 := hasShape_embed hp₂
  refine ⟨?_, fun u hu => ?_⟩
  · intro h0
    have hex : ∃ v, p₁ v ≠ 0 := by by_contra h; push Not at h; exact hp₁.1 (funext h)
    obtain ⟨v, hv⟩ := hex
    have := congrFun h0 (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩)
    simp only [Pi.add_apply, mulLastVar, embedMPoly, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte,
      Nat.one_ne_zero, add_zero, Pi.zero_apply, mul_eq_zero] at this
    rcases this with hm0 | hv0
    · exact hm hm0
    · exact hv hv0
  · by_cases hlast0 : (u (Fin.last r)).val = 0
    · have hml : mulLastVar hd m p₁ u = 0 := by simp [mulLastVar, hlast0]
      have hu2 : embedMPoly p₂ u ≠ 0 := by simpa [Pi.add_apply, hml] using hu
      obtain ⟨h1, h2⟩ := hm2.2 u hu2
      exact ⟨h1, h2⟩
    · have hem : embedMPoly p₂ u = 0 := by simp [embedMPoly, hlast0]
      have hu1 : mulLastVar hd m p₁ u ≠ 0 := by simpa [Pi.add_apply, hem] using hu
      obtain ⟨h1, h2⟩ := hm1.2 u hu1
      exact ⟨h1, h2⟩

structure DescendsFromFull (d : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r) : Prop where
  hs : 1 ≤ s
  nonzero : ∀ j : Fin s, Q j ≠ 0
  injective : Function.Injective Q
  max_deg : ∀ j : Fin s, degZ (Q j) ≤ degZ (Q ⟨0, hs⟩)
  lead_zero : HasShape
      (d - degZ (Q ⟨0, hs⟩)) (leadZ (Q ⟨0, hs⟩))
  lead_diff : ∀ j : Fin s, j ≠ ⟨0, hs⟩ →
      HasShape
        (d - degZ (Q ⟨0, hs⟩ - Q j)) (leadZ (Q ⟨0, hs⟩ - Q j))

set_option maxHeartbeats 2000000 in
lemma sigmaZ_head_distinctFull {d r s : ℕ} {Q : Fin s → ZPoly d r} (hD : DescendsFromFull d Q)
    (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s) :
    (∀ j : Fin s, j ≠ ⟨0, hD.hs⟩ → sigmaZ (Q j) - embedZ (Q m) ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) ∧
    (∀ j : Fin s, embedZ (Q j) - embedZ (Q m) ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) := by
  have heval0 : ∀ (q : ZPoly d r) (l : Fin d) (v : Fin r → Fin (d + 1)),
      sigmaZ q l (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩) = q l v := by
    intro q l v
    simp only [sigmaZ, Fin.snoc_last, Fin.snoc_castSucc, add_zero, l.isLt, ↓reduceDIte,
      Nat.choose_self, Nat.cast_one, one_mul]
  constructor
  · intro j hj heq
    have hsq : sigmaZ (Q j) = sigmaZ (Q ⟨0, hD.hs⟩) := sub_left_inj.mp heq
    apply hj
    apply hD.injective
    ext l v
    have h1 := congrFun (congrFun hsq l) (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩)
    rwa [heval0, heval0] at h1
  · intro j heq
    have hsq : embedZ (Q j) = sigmaZ (Q ⟨0, hD.hs⟩) := sub_left_inj.mp heq
    by_cases hj : j = ⟨0, hD.hs⟩
    · subst hj
      have h0 : sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q ⟨0, hD.hs⟩) = 0 := sub_eq_zero.mpr hsq.symm
      have hd1 := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
      rw [h0, (degZ_eq_zero_iff 0).mpr rfl] at hd1
      omega
    · apply hj
      apply hD.injective
      ext l v
      have h1 := congrFun (congrFun hsq l) (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩)
      simp only [embedZ, embedMPoly, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte] at h1
      rwa [heval0] at h1

set_option maxHeartbeats 2000000 in
lemma vdcStepList_length_ge_twoFull {d r s : ℕ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFromFull d Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (hs2 : 2 ≤ s) (m : Fin s) :
    2 ≤ (vdcStepList hD.hs Q m).length := by
  let j : Fin s := if m.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hjm : j ≠ m := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [j] at hv
    split_ifs at hv <;> (dsimp only at hv; omega)
  let p : ZPoly d (r + 1) := embedZ (Q j) - embedZ (Q m)
  have hp0 : p ≠ 0 := fun h0 => hjm (hD.injective (embedZ_injective (sub_eq_zero.mp h0)))
  have hpq : p ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := (sigmaZ_head_distinctFull hD hdeg2 m).2 j
  unfold vdcStepList
  dsimp only
  simp only [List.length_cons]
  have hmem : p ∈ ((List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
      (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))).filter
        (fun x => decide (x ≠ 0 ∧ x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m))) := by
    rw [List.mem_filter]
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩),
      decide_eq_true ⟨hp0, hpq⟩⟩
  have hmem' : p ∈ (((List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
      (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))).filter
        (fun x => decide (x ≠ 0 ∧ x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)))).dedup :=
    List.mem_dedup.mpr hmem
  have hpos := List.length_pos_of_mem hmem'
  omega

-- Split the mixed difference into a discrete derivative and an old
-- difference. Only a tie in degree needs the disjoint support argument.
set_option maxHeartbeats 2000000 in
lemma lead_sigmaZ_sub_embedZ_descFull {d r s : ℕ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFromFull d Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (j : Fin s) :
    sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j) ≠ 0 ∧
    HasShape
      (d - degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j)))
      (leadZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j))) := by
  set q0 := Q ⟨0, hD.hs⟩ with hq0_def
  set d1 := degZ q0 with hd1_def
  have hd1_ge2 : 2 ≤ d1 := hdeg2
  have hd1_le : d1 ≤ d := degZ_le q0
  have hsplit : sigmaZ q0 - embedZ (Q j) = (sigmaZ q0 - embedZ q0) + embedZ (q0 - Q j) := by
    ext l u; simp [embedZ, embedMPoly_sub]
  have hT1 := degZ_leadZ_sigmaZ_sub_embedZ hdeg2
  have hT1_deg : degZ (sigmaZ q0 - embedZ q0) = d1 - 1 := hT1.1
  have hT1_pure : HasShape (d - (d1 - 1))
      (leadZ (sigmaZ q0 - embedZ q0)) := by
    rw [hT1.2]
    have hmul := hasShape_mulLastVar (by omega : 1 ≤ d) (by omega : (d1 : ℤ) ≠ 0) hD.lead_zero
    have hdeg_eq : d - d1 + 1 = d - (d1 - 1) := by omega
    rwa [hdeg_eq] at hmul

  by_cases hj0 : j = ⟨0, hD.hs⟩
  · subst hj0
    have hne : sigmaZ q0 - embedZ q0 ≠ 0 := by
      intro h0; have := hT1_deg; rw [h0, (degZ_eq_zero_iff 0).mpr rfl] at this; omega
    refine ⟨hne, ?_⟩
    rw [hT1_deg]
    exact hT1_pure
  · have hdiff_ne : q0 - Q j ≠ 0 := sub_ne_zero.mpr fun h => hj0 (hD.injective h.symm)
    set d1j := degZ (q0 - Q j) with hd1j_def
    have hd1j_pos : 1 ≤ d1j := (degZ_pos_iff _).mpr hdiff_ne
    have hd1j_le : d1j ≤ d1 := by
      by_contra hgt; push Not at hgt
      have hpos : 1 ≤ degZ (q0 - Q j) := hd1j_pos
      have hneL := leadZ_ne_zero_of_ne_zero hdiff_ne
      unfold leadZ at hneL
      simp only [eq_true hpos, ↓reduceDIte] at hneL
      have h0a : q0 ⟨degZ (q0 - Q j) - 1, by have := degZ_le (q0 - Q j); omega⟩ = 0 :=
        coeff_eq_zero_of_gt_degZ q0 (by dsimp only; rw [← hd1_def, ← hd1j_def]; omega)
      have h0b : Q j ⟨degZ (q0 - Q j) - 1, by have := degZ_le (q0 - Q j); omega⟩ = 0 :=
        coeff_eq_zero_of_gt_degZ (Q j) (by have hmj := hD.max_deg j; dsimp only; rw [← hd1j_def]; change degZ (Q j) < d1j - 1 + 1; rw [← hq0_def, ← hd1_def] at hmj; omega)
      simp only [Pi.sub_apply, h0a, h0b, sub_zero] at hneL
      exact hneL rfl
    have hT2_deg : degZ (embedZ (q0 - Q j)) = d1j := degZ_embed _
    have hT2_lead : leadZ (embedZ (q0 - Q j)) = embedMPoly (leadZ (q0 - Q j)) := leadZ_embed _

    by_cases htop : d1j = d1
    ·
      let k : Fin d := ⟨d1 - 1, by omega⟩
      have hk_eq : (sigmaZ q0 - embedZ (Q j)) k = embedMPoly (leadZ (q0 - Q j)) := by
        rw [hsplit, Pi.add_apply]
        have h10 : (sigmaZ q0 - embedZ q0) k = 0 :=
          coeff_eq_zero_of_gt_degZ _ (by rw [hT1_deg]; dsimp only [k]; omega)
        rw [h10, zero_add]
        unfold embedZ leadZ
        have hpos1 : 1 ≤ degZ (q0 - Q j) := hd1j_pos
        simp only [eq_true hpos1, ↓reduceDIte]
        exact congrArg (fun idx => embedMPoly ((q0 - Q j) idx)) (Fin.ext (by dsimp only [k]; exact congrArg (· - 1) htop.symm))
      have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by
        rw [hk_eq]; intro h0
        exact leadZ_ne_zero_of_ne_zero hdiff_ne (embedMPoly_injective (h0.trans embedMPoly_zero.symm))
      have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
        intro i hi
        rw [hsplit, Pi.add_apply]
        have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
        have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
        rw [h10, h20, add_zero]
      have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
      have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1j := by rw [hd_eq]; dsimp only [k]; omega
      refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
      rw [hdeg_val, hl_eq, hk_eq]
      exact hasShape_embed (hD.lead_diff j hj0)
    · by_cases hlt : d1j < d1 - 1
      ·
        let k : Fin d := ⟨d1 - 2, by omega⟩
        have hk_eq : (sigmaZ q0 - embedZ (Q j)) k = leadZ (sigmaZ q0 - embedZ q0) := by
          rw [hsplit, Pi.add_apply]
          have h20 : embedZ (q0 - Q j) k = 0 :=
            coeff_eq_zero_of_gt_degZ _ (by rw [hT2_deg]; dsimp only [k]; omega)
          rw [h20, add_zero]
          unfold leadZ
          have hpos1 : 1 ≤ degZ (sigmaZ q0 - embedZ q0) := by rw [hT1_deg]; omega
          simp only [eq_true hpos1, ↓reduceDIte]
          exact congrArg (sigmaZ q0 - embedZ q0) (Fin.ext (by dsimp only [k]; rw [hT1_deg]; omega))
        have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by rw [hk_eq]; exact hT1_pure.1
        have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
          intro i hi
          rw [hsplit, Pi.add_apply]
          have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
          have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
          rw [h10, h20, add_zero]
        have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
        have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1 - 1 := by rw [hd_eq]; dsimp only [k]; omega
        refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
        rw [hdeg_val, hl_eq, hk_eq]
        exact hT1_pure
      ·
        have heq_d : d1j = d1 - 1 := by omega
        let k : Fin d := ⟨d1 - 2, by omega⟩
        have hk_eq : (sigmaZ q0 - embedZ (Q j)) k =
            mulLastVar (by omega) (d1 : ℤ) (leadZ q0) + embedMPoly (leadZ (q0 - Q j)) := by
          rw [hsplit, Pi.add_apply]
          have h1 : (sigmaZ q0 - embedZ q0) k = leadZ (sigmaZ q0 - embedZ q0) := by
            unfold leadZ
            have hpos1 : 1 ≤ degZ (sigmaZ q0 - embedZ q0) := by rw [hT1_deg]; omega
            simp only [eq_true hpos1, ↓reduceDIte]
            exact congrArg (sigmaZ q0 - embedZ q0) (Fin.ext (by dsimp only [k]; rw [hT1_deg]; omega))
          have h2 : embedZ (q0 - Q j) k = embedMPoly (leadZ (q0 - Q j)) := by
            unfold embedZ leadZ
            have hpos2 : 1 ≤ degZ (q0 - Q j) := hd1j_pos
            simp only [eq_true hpos2, ↓reduceDIte]
            exact congrArg (fun idx => embedMPoly ((q0 - Q j) idx)) (Fin.ext (by dsimp only [k]; omega))
          rw [h1, hT1.2, h2]

        have hp2 := hD.lead_diff j hj0
        have hp2' : HasShape
            ((d - d1) + 1) (leadZ (q0 - Q j)) := by
          rw [show d - d1 + 1 = d - d1j by omega]
          exact hp2
        have hsum_pure := hasShape_mulLastVar_add_embed (by omega : 1 ≤ d)
          (by omega : (d1 : ℤ) ≠ 0) hD.lead_zero hp2'
        have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by rw [hk_eq]; exact hsum_pure.1
        have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
          intro i hi
          rw [hsplit, Pi.add_apply]
          have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
          have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
          rw [h10, h20, add_zero]
        have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
        have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1 - 1 := by rw [hd_eq]; dsimp only [k]; omega
        refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
        rw [hdeg_val, hl_eq, hk_eq]
        rw [show d - d1 + 1 = d - (d1 - 1) by omega] at hsum_pure
        exact hsum_pure

set_option maxHeartbeats 2000000 in
lemma vdcStepList_descendsFull {d r s : ℕ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFromFull d Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s)
    (hmax : ∀ p ∈ vdcStepList hD.hs Q m, degZ p ≤ degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m))) :
    let L := vdcStepList hD.hs Q m
    DescendsFromFull d (fun i : Fin L.length => L.get i) := by
  intro L
  have hlen : 1 ≤ L.length := by simp [L, vdcStepList]
  have hget0 : L.get ⟨0, hlen⟩ = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := rfl
  have hhead := lead_sigmaZ_sub_embedZ_descFull hD hdeg2 m
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    set x := L.get i
    have hmem : x ∈ vdcStepList hD.hs Q m := List.get_mem L i
    by_cases hi : i = ⟨0, hlen⟩
    · subst hi; rw [show x = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) from hget0]; exact hhead.1
    · unfold vdcStepList at hmem; dsimp only at hmem
      rw [List.mem_cons] at hmem
      rcases hmem with h0 | htail
      · rw [h0]; exact hhead.1
      · rw [List.mem_dedup, List.mem_filter] at htail
        exact (of_decide_eq_true htail.2).1
  · intro i₁ i₂ heq
    exact (List.nodup_iff_injective_get.mp (vdcStepList_nodup hD.hs Q m)) heq
  · intro i
    rw [hget0]
    exact hmax _ (List.get_mem L i)
  · rw [hget0]; exact hhead.2
  · intro i hi
    rw [hget0]
    set x := L.get i
    have hmem : x ∈ vdcStepList hD.hs Q m := List.get_mem L i
    have hne0 : x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := fun h =>
      hi ((List.nodup_iff_injective_get.mp (vdcStepList_nodup hD.hs Q m)) (h.trans hget0.symm))
    unfold vdcStepList at hmem; dsimp only at hmem
    rw [List.mem_cons] at hmem
    rcases hmem with h0 | htail
    · exact absurd h0 hne0
    · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
      rcases htail.1 with ⟨j, _, hjeq⟩ | ⟨j, _, hjeq⟩
      ·
        have hj0 : j ≠ ⟨0, hD.hs⟩ := fun h => hne0 (by rw [← hjeq, h])
        have hdiff_eq : (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) - x = sigmaZ (Q ⟨0, hD.hs⟩ - Q j) := by
          rw [← hjeq, sigmaZ_sub]; ring
        rw [hdiff_eq]
        have hsig := degZ_leadZ_sigmaZ (Q ⟨0, hD.hs⟩ - Q j)
        rw [hsig.1, hsig.2]
        exact hasShape_embed (hD.lead_diff j hj0)
      ·
        have hdiff_eq : (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) - x = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j) := by
          rw [← hjeq]; ring
        rw [hdiff_eq]
        exact (lead_sigmaZ_sub_embedZ_descFull hD hdeg2 j).2

set_option maxHeartbeats 2000000 in
lemma vdcStepList_petLeadSetFull {d r s : ℕ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFromFull d Q) (m : Fin s)
    (hmin : ∀ j : Fin s, degZ (Q m) ≤ degZ (Q j)) :
    let L := vdcStepList hD.hs Q m
    let Q' : Fin L.length → ZPoly d (r + 1) := fun i => L.get i
    (∀ e : ℕ, degZ (Q m) < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
    (petLeadSet Q' (degZ (Q m))).card ≤ (petLeadSet Q (degZ (Q m))).card - 1 := by
  intro L Q'
  have hdm_pos : 1 ≤ degZ (Q m) := (degZ_pos_iff _).mpr (hD.nonzero m)
  have hmem_iff : ∀ p : ZPoly d (r + 1), p ∈ L ↔
      p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) ∨
      (p ≠ 0 ∧ ∃ j : Fin s, p = sigmaZ (Q j) - embedZ (Q m) ∨ p = embedZ (Q j) - embedZ (Q m)) := by
    intro p
    dsimp only [L, vdcStepList]
    rw [List.mem_cons, List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (rfl | ⟨(⟨j, _, rfl⟩ | ⟨j, _, rfl⟩), hp⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(of_decide_eq_true hp).1, j, Or.inl rfl⟩
      · exact Or.inr ⟨(of_decide_eq_true hp).1, j, Or.inr rfl⟩
    · rintro (rfl | ⟨hp0, j, hjeq | hjeq⟩)
      · exact Or.inl rfl
      · by_cases hq0 : p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
        · exact Or.inl hq0
        · exact Or.inr ⟨Or.inl ⟨j, List.mem_finRange j, hjeq.symm⟩, decide_eq_true ⟨hp0, hq0⟩⟩
      · by_cases hq0 : p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
        · exact Or.inl hq0
        · exact Or.inr ⟨Or.inr ⟨j, List.mem_finRange j, hjeq.symm⟩, decide_eq_true ⟨hp0, hq0⟩⟩

  have hpiece : ∀ (p : ZPoly d (r + 1)) (j : Fin s),
      (p = sigmaZ (Q j) - embedZ (Q m) ∨ p = embedZ (Q j) - embedZ (Q m)) →
      (degZ (Q m) < degZ (Q j) → degZ p = degZ (Q j) ∧ leadZ p = embedMPoly (leadZ (Q j))) ∧
      (degZ (Q j) = degZ (Q m) →
        (leadZ (Q j) = leadZ (Q m) → degZ p < degZ (Q m)) ∧
        (leadZ (Q j) ≠ leadZ (Q m) → degZ p = degZ (Q m) ∧ leadZ p = embedMPoly (leadZ (Q j) - leadZ (Q m)))) := by
    intro p j hpj
    have hdeg_s : degZ (sigmaZ (Q j)) = degZ (Q j) := (degZ_leadZ_sigmaZ (Q j)).1
    have hlead_s : leadZ (sigmaZ (Q j)) = embedMPoly (leadZ (Q j)) := (degZ_leadZ_sigmaZ (Q j)).2
    have hdeg_e : degZ (embedZ (Q j)) = degZ (Q j) := degZ_embed (Q j)
    have hlead_e : leadZ (embedZ (Q j)) = embedMPoly (leadZ (Q j)) := leadZ_embed (Q j)
    have hdeg_m : degZ (embedZ (Q m)) = degZ (Q m) := degZ_embed (Q m)
    have hlead_m : leadZ (embedZ (Q m)) = embedMPoly (leadZ (Q m)) := leadZ_embed (Q m)
    rcases hpj with rfl | rfl
    · refine ⟨fun hlt => ?_, fun heq => ⟨fun hle => ?_, fun hne => ?_⟩⟩
      · have h := degZ_leadZ_sub_of_lt (p := sigmaZ (Q j)) (q := embedZ (Q m)) (by omega)
        exact ⟨h.1.trans hdeg_s, h.2.trans hlead_s⟩
      · exact degZ_sub_lt_of_eq_lead hdm_pos (hdeg_s.trans heq) hdeg_m (by rw [hlead_s, hlead_m, hle])
      · have hne' : leadZ (sigmaZ (Q j)) ≠ leadZ (embedZ (Q m)) := by
          rw [hlead_s, hlead_m]; exact fun h => hne (embedMPoly_injective h)
        have h := degZ_leadZ_sub_of_eq_ne hdm_pos (hdeg_s.trans heq) hdeg_m hne'
        exact ⟨h.1, h.2.trans (by rw [hlead_s, hlead_m, embedMPoly_sub])⟩
    · refine ⟨fun hlt => ?_, fun heq => ⟨fun hle => ?_, fun hne => ?_⟩⟩
      · have h := degZ_leadZ_sub_of_lt (p := embedZ (Q j)) (q := embedZ (Q m)) (by omega)
        exact ⟨h.1.trans hdeg_e, h.2.trans hlead_e⟩
      · exact degZ_sub_lt_of_eq_lead hdm_pos (hdeg_e.trans heq) hdeg_m (by rw [hlead_e, hlead_m, hle])
      · have hne' : leadZ (embedZ (Q j)) ≠ leadZ (embedZ (Q m)) := by
          rw [hlead_e, hlead_m]; exact fun h => hne (embedMPoly_injective h)
        have h := degZ_leadZ_sub_of_eq_ne hdm_pos (hdeg_e.trans heq) hdeg_m hne'
        exact ⟨h.1, h.2.trans (by rw [hlead_e, hlead_m, embedMPoly_sub])⟩
  constructor
  · intro e he
    have heq_set : petLeadSet Q' e = (petLeadSet Q e).image embedMPoly := by
      ext c
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi_deg, rfl⟩
        have hmem := (hmem_iff (Q' i)).mp (List.get_mem L i)
        have hex : ∃ j : Fin s, Q' i = sigmaZ (Q j) - embedZ (Q m) ∨ Q' i = embedZ (Q j) - embedZ (Q m) := by
          rcases hmem with h0 | ⟨_, j, hj⟩
          · exact ⟨⟨0, hD.hs⟩, Or.inl h0⟩
          · exact ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hex
        have hmj := hmin j
        by_cases hgt : degZ (Q m) < degZ (Q j)
        · have hp := (hpiece (Q' i) j hj).1 hgt
          exact ⟨leadZ (Q j), ⟨j, by omega, rfl⟩, hp.2.symm⟩
        · have heqm : degZ (Q j) = degZ (Q m) := by omega
          by_cases hle : leadZ (Q j) = leadZ (Q m)
          · have := ((hpiece (Q' i) j hj).2 heqm).1 hle; omega
          · have := ((hpiece (Q' i) j hj).2 heqm).2 hle; omega
      · rintro ⟨c0, ⟨j, hj_deg, rfl⟩, rfl⟩
        have hp_info := (hpiece (sigmaZ (Q j) - embedZ (Q m)) j (Or.inl rfl)).1 (by omega)
        have hp_ne : sigmaZ (Q j) - embedZ (Q m) ≠ 0 := (degZ_pos_iff _).mp (by omega)
        have hp_mem : sigmaZ (Q j) - embedZ (Q m) ∈ L :=
          (hmem_iff _).mpr (Or.inr ⟨hp_ne, j, Or.inl rfl⟩)
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp_mem
        refine ⟨i, ?_, ?_⟩
        · change degZ (L.get i) = e; rw [hi, hp_info.1, hj_deg]
        · change leadZ (L.get i) = _; rw [hi, hp_info.2]
    rw [heq_set, Finset.card_image_of_injective _ embedMPoly_injective]
  · have hsub : petLeadSet Q' (degZ (Q m)) ⊆
        ((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).image (fun c => embedMPoly (c - leadZ (Q m))) := by
      intro c hc
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hc ⊢
      rcases hc with ⟨i, hi_deg, rfl⟩
      have hmem := (hmem_iff (Q' i)).mp (List.get_mem L i)
      have hex : ∃ j : Fin s, Q' i = sigmaZ (Q j) - embedZ (Q m) ∨ Q' i = embedZ (Q j) - embedZ (Q m) := by
        rcases hmem with h0 | ⟨_, j, hj⟩
        · exact ⟨⟨0, hD.hs⟩, Or.inl h0⟩
        · exact ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hex
      have hmj := hmin j
      by_cases hgt : degZ (Q m) < degZ (Q j)
      · have hp := (hpiece (Q' i) j hj).1 hgt; omega
      · have heqm : degZ (Q j) = degZ (Q m) := by omega
        by_cases hle : leadZ (Q j) = leadZ (Q m)
        · have := ((hpiece (Q' i) j hj).2 heqm).1 hle; omega
        · have hp := ((hpiece (Q' i) j hj).2 heqm).2 hle
          exact ⟨leadZ (Q j), ⟨hle, j, heqm, rfl⟩, hp.2.symm⟩
    have hcm_mem : leadZ (Q m) ∈ petLeadSet Q (degZ (Q m)) := by
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, rfl, rfl⟩
    calc (petLeadSet Q' (degZ (Q m))).card
        ≤ (((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).image (fun c => embedMPoly (c - leadZ (Q m)))).card :=
          Finset.card_le_card hsub
      _ ≤ ((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).card := Finset.card_image_le
      _ = (petLeadSet Q (degZ (Q m))).card - 1 := Finset.card_erase_of_mem hcm_mem

inductive PetPathFull (d : ℕ) :
    ∀ {r₁ s₁ r₂ s₂ : ℕ}, (Fin s₁ → ZPoly d r₁) → (Fin s₂ → ZPoly d r₂) → Type
  | nil {r s : ℕ} (Q : Fin s → ZPoly d r) : PetPathFull d Q Q
  | step {r₁ s₁ r₂ s₂ : ℕ} {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
      (hD : DescendsFromFull d Q₁) (hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD.hs⟩)) (m : Fin s₁)
      (hmax : ∀ p ∈ vdcStepList hD.hs Q₁ m, degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD.hs⟩) - embedZ (Q₁ m)))
      (rest : PetPathFull d
        (fun i : Fin (vdcStepList hD.hs Q₁ m).length => (vdcStepList hD.hs Q₁ m).get i) Q₂) :
      PetPathFull d Q₁ Q₂

noncomputable def PetPathFull.trans {d : ℕ} {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂} {Q₃ : Fin s₃ → ZPoly d r₃} :
    PetPathFull d Q₁ Q₂ → PetPathFull d Q₂ Q₃ → PetPathFull d Q₁ Q₃
  | .nil _, p2 => p2
  | .step hD hdeg2 m hmax rest, p2 => .step hD hdeg2 m hmax (rest.trans p2)

noncomputable def PetPathFull.len {d : ℕ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂} :
    PetPathFull d Q₁ Q₂ → ℕ
  | .nil _ => 0
  | .step _ _ _ _ rest => rest.len + 1

set_option maxHeartbeats 2000000 in
lemma PetPathFull.r_eq {d : ℕ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
    (p : PetPathFull d Q₁ Q₂) : r₂ = r₁ + p.len := by
  induction p with
  | nil _ => simp [PetPathFull.len]
  | step _ _ _ _ _ ih => simp [PetPathFull.len]; omega

set_option maxHeartbeats 2000000 in
lemma PetPathFull.s_ge_two {d : ℕ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
    (p : PetPathFull d Q₁ Q₂) : 2 ≤ s₁ → 2 ≤ s₂ := by
  induction p with
  | nil _ => intro h; exact h
  | @step _ _ _ _ _ _ hD hdeg2 m _ _ ih =>
    intro h2
    exact ih (vdcStepList_length_ge_twoFull hD hdeg2 h2 m)

-- Induct on the degree to clear, then on the number of leading
-- coefficients at that degree. Higher classes are unchanged.
set_option maxHeartbeats 2000000 in
lemma pet_clear_belowFull {d : ℕ} : ∀ (b : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
    (hD : DescendsFromFull d Q), b < degZ (Q ⟨0, hD.hs⟩) →
    ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (_P : PetPathFull d Q Q'),
      ∃ (hD' : DescendsFromFull d Q'),
        degZ (Q' ⟨0, hD'.hs⟩) = degZ (Q ⟨0, hD.hs⟩) ∧
        (∀ e : ℕ, b < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
        (∀ j : Fin s', b < degZ (Q' j)) := by
  intro b
  induction b with
  | zero =>
    intro r s Q hD _
    exact ⟨r, s, Q, .nil Q,
      hD, rfl, fun _ _ => rfl, fun j => (degZ_pos_iff _).mpr (hD.nonzero j)⟩
  | succ b ihb =>

    suffices hloop : ∀ (w : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
        (hD : DescendsFromFull d Q), b + 1 < degZ (Q ⟨0, hD.hs⟩) →
        (petLeadSet Q (b + 1)).card ≤ w →
        ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (_P : PetPathFull d Q Q'),
          ∃ (hD' : DescendsFromFull d Q'),
            degZ (Q' ⟨0, hD'.hs⟩) = degZ (Q ⟨0, hD.hs⟩) ∧
            (∀ e : ℕ, b + 1 < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
            (∀ j : Fin s', b + 1 < degZ (Q' j)) by
      intro r s Q hD hlt
      exact hloop _ Q hD hlt le_rfl
    intro w
    induction w with
    | zero =>
      intro r s Q hD hlt hw0
      obtain ⟨r', s', Q', P, hD', hdeg', hlead', hgtb⟩ := ihb Q hD (by omega)
      refine ⟨r', s', Q', P,
        hD', hdeg', fun e he => hlead' e (by omega), fun j => ?_⟩
      have hgb := hgtb j
      by_contra hle; push Not at hle
      have heq : degZ (Q' j) = b + 1 := by omega
      have hmem : leadZ (Q' j) ∈ petLeadSet Q' (b + 1) := by
        simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, heq, rfl⟩
      have hpos : 0 < (petLeadSet Q' (b + 1)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      have hcard := hlead' (b + 1) (by omega)
      omega
    | succ w ihw =>
      intro r s Q hD hlt hw

      obtain ⟨r₁, s₁, Q₁, P₁, hD₁, hdeg₁, hlead₁, hgtb₁⟩ := ihb Q hD (by omega)
      by_cases hzero : (petLeadSet Q₁ (b + 1)).card = 0
      ·
        refine ⟨r₁, s₁, Q₁, P₁, hD₁, hdeg₁, fun e he => hlead₁ e (by omega), fun j => ?_⟩
        have hgb := hgtb₁ j
        by_contra hle; push Not at hle
        have heq : degZ (Q₁ j) = b + 1 := by omega
        have hmem : leadZ (Q₁ j) ∈ petLeadSet Q₁ (b + 1) := by
          simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, heq, rfl⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      ·
        have hne : (petLeadSet Q₁ (b + 1)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨_, hm_mem⟩ := hne
        simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
        obtain ⟨m, hm_deg, _⟩ := hm_mem
        have hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD₁.hs⟩) := by omega
        have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = degZ (Q₁ ⟨0, hD₁.hs⟩) := by
          have h := degZ_leadZ_sub_of_lt (p := sigmaZ (Q₁ ⟨0, hD₁.hs⟩)) (q := embedZ (Q₁ m))
            (by rw [(degZ_leadZ_sigmaZ _).1, degZ_embed]; omega)
          exact h.1.trans (degZ_leadZ_sigmaZ _).1
        have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
            degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
          intro p hp
          rw [hhead_deg]
          dsimp only [vdcStepList] at hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | htail
          · rw [hhead_deg]
          · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
            rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
            · refine (degZ_sub_le_max _ _).trans ?_
              rw [(degZ_leadZ_sigmaZ _).1, degZ_embed]
              exact max_le (hD₁.max_deg j) (by omega)
            · refine (degZ_sub_le_max _ _).trans ?_
              rw [degZ_embed, degZ_embed]
              exact max_le (hD₁.max_deg j) (by omega)
        let L := vdcStepList hD₁.hs Q₁ m
        let Q₂ : Fin L.length → ZPoly d (r₁ + 1) := fun i => L.get i
        have hD₂ : DescendsFromFull d Q₂ := vdcStepList_descendsFull hD₁ hdeg2 m hmax
        have hmin₁ : ∀ j : Fin s₁, degZ (Q₁ m) ≤ degZ (Q₁ j) := fun j => by have := hgtb₁ j; omega
        have ⟨hlead_gt, hlead_eq⟩ := vdcStepList_petLeadSetFull hD₁ m hmin₁
        have hdeg₂ : degZ (Q₂ ⟨0, hD₂.hs⟩) = degZ (Q₁ ⟨0, hD₁.hs⟩) := hhead_deg
        have hw₂ : (petLeadSet Q₂ (b + 1)).card ≤ w := by
          have h1 : (petLeadSet Q₁ (b + 1)).card = (petLeadSet Q (b + 1)).card := hlead₁ (b + 1) (by omega)
          rw [hm_deg] at hlead_eq
          dsimp only [Q₂, L]
          omega
        obtain ⟨r', s', Q', P₂, hD', hdeg', hlead', hgtb'⟩ := ihw Q₂ hD₂ (by omega) hw₂
        let Pfull := P₁.trans (.step hD₁ hdeg2 m hmax P₂)
        refine ⟨r', s', Q', Pfull, hD', by omega, fun e he => ?_, hgtb'⟩
        · rw [hlead' e he, hlead_gt e (by omega), hlead₁ e (by omega)]

-- After clearing the lower degrees, peel a leading class at the
-- maximal degree until the distinguished polynomial becomes linear.
set_option maxHeartbeats 2000000 in
lemma pet_reduce_to_linearFull {d : ℕ} : ∀ (k : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
    (hD : DescendsFromFull d Q), degZ (Q ⟨0, hD.hs⟩) ≤ k + 1 →
    ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (_P : PetPathFull d Q Q'),
      ∃ (hD' : DescendsFromFull d Q'), degZ (Q' ⟨0, hD'.hs⟩) = 1 := by
  intro k
  induction k with
  | zero =>
    intro r s Q hD hle
    have hpos : 1 ≤ degZ (Q ⟨0, hD.hs⟩) := (degZ_pos_iff _).mpr (hD.nonzero _)
    exact ⟨r, s, Q, .nil Q, hD, by omega⟩
  | succ k ihk =>
    suffices hloop : ∀ (w : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
        (hD : DescendsFromFull d Q), degZ (Q ⟨0, hD.hs⟩) ≤ k + 2 →
        (petLeadSet Q (k + 2)).card ≤ w →
        ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (_P : PetPathFull d Q Q'),
          ∃ (hD' : DescendsFromFull d Q'), degZ (Q' ⟨0, hD'.hs⟩) = 1 by
      intro r s Q hD hle
      exact hloop _ Q hD hle le_rfl
    intro w
    induction w with
    | zero =>
      intro r s Q hD hle hw0
      have hlt : degZ (Q ⟨0, hD.hs⟩) ≤ k + 1 := by
        by_contra hgt; push Not at hgt
        have heq : degZ (Q ⟨0, hD.hs⟩) = k + 2 := by omega
        have hmem : leadZ (Q ⟨0, hD.hs⟩) ∈ petLeadSet Q (k + 2) := by
          simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨0, hD.hs⟩, heq, rfl⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      exact ihk Q hD hlt
    | succ w ihw =>
      intro r s Q hD hle hw
      by_cases hlt : degZ (Q ⟨0, hD.hs⟩) ≤ k + 1
      · exact ihk Q hD hlt
      · have hdeg_eq : degZ (Q ⟨0, hD.hs⟩) = k + 2 := by omega

        obtain ⟨r₁, s₁, Q₁, P₁, hD₁, hdeg₁, hlead₁, hgt₁⟩ :=
          pet_clear_belowFull (k + 1) Q hD (by omega)
        have hall_deg : ∀ j : Fin s₁, degZ (Q₁ j) = k + 2 := fun j => by
          have h1 := hgt₁ j; have h2 := hD₁.max_deg j; omega
        have hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD₁.hs⟩) := by omega

        have hex_m : ∃ m : Fin s₁,
            (∀ p ∈ vdcStepList hD₁.hs Q₁ m, degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m))) ∧
            (petLeadSet (fun i : Fin (vdcStepList hD₁.hs Q₁ m).length => (vdcStepList hD₁.hs Q₁ m).get i) (k + 2)).card ≤ w ∧
            degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) ≤ k + 2 := by
          by_cases hother : ∃ m : Fin s₁, leadZ (Q₁ m) ≠ leadZ (Q₁ ⟨0, hD₁.hs⟩)
          · obtain ⟨m, hm_ne⟩ := hother
            have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = k + 2 := by
              have hne' : leadZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩)) ≠ leadZ (embedZ (Q₁ m)) := by
                rw [(degZ_leadZ_sigmaZ _).2, leadZ_embed]
                exact fun h => hm_ne (embedMPoly_injective h).symm
              exact (degZ_leadZ_sub_of_eq_ne (by omega : 1 ≤ k + 2)
                (by rw [(degZ_leadZ_sigmaZ _).1]; omega)
                (by rw [degZ_embed, hall_deg m]) hne').1
            have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
                degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
              intro p hp
              rw [hhead_deg]
              dsimp only [vdcStepList] at hp
              rw [List.mem_cons] at hp
              rcases hp with rfl | htail
              · rw [hhead_deg]
              · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
                rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
                · refine (degZ_sub_le_max _ _).trans ?_
                  rw [(degZ_leadZ_sigmaZ _).1, degZ_embed, hall_deg j, hall_deg m, max_self]
                · refine (degZ_sub_le_max _ _).trans ?_
                  rw [degZ_embed, degZ_embed, hall_deg j, hall_deg m, max_self]
            have hmin₁ : ∀ j : Fin s₁, degZ (Q₁ m) ≤ degZ (Q₁ j) := fun j => by rw [hall_deg m, hall_deg j]
            have hlead_eq := (vdcStepList_petLeadSetFull hD₁ m hmin₁).2
            rw [hall_deg m] at hlead_eq
            have hcard1 : (petLeadSet Q₁ (k + 2)).card = (petLeadSet Q (k + 2)).card := hlead₁ (k + 2) (by omega)
            exact ⟨m, hmax, by omega, by omega⟩
          · push Not at hother
            let m : Fin s₁ := ⟨0, hD₁.hs⟩
            have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = k + 1 := by
              have h := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
              dsimp only [m]; omega
            have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
                degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
              intro p hp
              rw [hhead_deg]
              dsimp only [vdcStepList] at hp
              rw [List.mem_cons] at hp
              rcases hp with rfl | htail
              · rw [hhead_deg]
              · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
                rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
                · have hlt := degZ_sub_lt_of_eq_lead (by omega : 1 ≤ k + 2)
                    (by rw [(degZ_leadZ_sigmaZ _).1, hall_deg j])
                    (by rw [degZ_embed, hall_deg m])
                    (by rw [(degZ_leadZ_sigmaZ _).2, leadZ_embed, hother j, hother m])
                  omega
                · have hlt := degZ_sub_lt_of_eq_lead (by omega : 1 ≤ k + 2)
                    (by rw [degZ_embed, hall_deg j])
                    (by rw [degZ_embed, hall_deg m])
                    (by rw [leadZ_embed, leadZ_embed, hother j, hother m])
                  omega
            have hcard0 : (petLeadSet (fun i : Fin (vdcStepList hD₁.hs Q₁ m).length => (vdcStepList hD₁.hs Q₁ m).get i) (k + 2)).card = 0 := by
              rw [Finset.card_eq_zero]
              ext c
              simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_exists, not_and]
              intro i hi _
              have := hmax _ (List.get_mem _ i)
              omega
            exact ⟨m, hmax, by omega, by omega⟩
        obtain ⟨m, hmax, hw₂, hdeg₂_le⟩ := hex_m
        let L := vdcStepList hD₁.hs Q₁ m
        let Q₂ : Fin L.length → ZPoly d (r₁ + 1) := fun i => L.get i
        have hD₂ : DescendsFromFull d Q₂ := vdcStepList_descendsFull hD₁ hdeg2 m hmax
        obtain ⟨r', s', Q', P₂, hD', hlin'⟩ := ihw Q₂ hD₂ hdeg₂_le hw₂
        let Pfull := P₁.trans (.step hD₁ hdeg2 m hmax P₂)
        exact ⟨r', s', Q', Pfull, hD', hlin'⟩

private lemma vdcStepList_length_pos {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) (m : Fin s) :
    1 ≤ (vdcStepList hs Q m).length := by
  simp [vdcStepList]

-- Group coincident polynomials after differencing. The distinguished
-- factor has no collisions and only undergoes translation.
set_option maxHeartbeats 2000000 in
lemma vdc_poly_stepFull {d r s N M H : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : H ≤ M)
    {Q : Fin s → ZPoly d r} (hD : DescendsFromFull d Q)
    (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s) (h : Fin r → ℤ)
    {g_base : ℤ → ℂ} (hgb : SuppBounded N g_base)
    {g : Fin s → ℤ → ℂ} (hg : ∀ j : Fin s, SuppBounded N (g j)) :
    ∃ (g_base' : ℤ → ℤ → ℂ) (g' : ℤ → Fin (vdcStepList hD.hs Q m).length → ℤ → ℂ),
      (∀ a : ℤ, SuppBounded N (g_base' a)) ∧
      (∀ a : ℤ, ∀ i : Fin (vdcStepList hD.hs Q m).length, SuppBounded N (g' a i)) ∧
      (∀ a : ℤ, g' a ⟨0, vdcStepList_length_pos hD.hs Q m⟩ = fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h)) ∧
      ((N : ℝ)⁻¹ * ‖polyAvg M Q h g_base g‖) ^ 2 ≤
        2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          (N : ℝ)⁻¹ * ‖polyAvg M (fun i => (vdcStepList hD.hs Q m).get i)
            (Fin.snoc (α := fun _ => ℤ) h (h₁ - h₂))
            (g_base' (h₁ - h₂)) (g' (h₁ - h₂))‖) +
        2 * ((H : ℝ) / (M : ℝ)) := by
  let L := vdcStepList hD.hs Q m
  let Q' : Fin L.length → ZPoly d (r + 1) := fun i => L.get i
  have hs' : 1 ≤ L.length := vdcStepList_length_pos hD.hs Q m
  let q0 : ZPoly d (r + 1) := sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
  have hQ'0 : Q' ⟨0, hs'⟩ = q0 := rfl
  have hnodup : L.Nodup := vdcStepList_nodup hD.hs Q m
  have hQ'_inj : Function.Injective Q' := by
    intro i₁ i₂ heq
    exact (List.Nodup.get_inj_iff hnodup).mp heq
  have hdist := sigmaZ_head_distinctFull hD hdeg2 m

  let g_base' : ℤ → ℤ → ℂ := fun a x =>
    star (g m x) *
      ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
        g j (x + evalZ (Q j) a h)
  let g' : ℤ → Fin L.length → ℤ → ℂ := fun a i x =>
    if i.val = 0 then g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h)
    else
      (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
        g j (x + evalZ (Q j) a h)) *
      (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
        star (g j x))
  refine ⟨g_base', g', ?_, ?_, ?_, ?_⟩
  ·
    intro a
    refine suppBounded_mul (suppBounded_star (hg m)) fun x => ?_
    exact norm_finset_prod_le_one _ _ fun j _ => (hg j).1 _
  ·
    intro a i
    by_cases hi0 : i.val = 0
    · have heq : g' a i = fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h) := by
        ext x; simp [g', hi0]
      rw [heq]; exact suppBounded_shift _ (hg ⟨0, hD.hs⟩)
    · have heq : g' a i = fun x =>
          (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
            g j (x + evalZ (Q j) a h)) *
          (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
            star (g j x)) := by
        ext x; simp [g', hi0]
      rw [heq]

      have hmem : Q' i ∈ L := List.get_mem L i
      have hne0 : Q' i ≠ q0 := fun h0 => hi0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
      dsimp only [L, vdcStepList] at hmem
      rw [List.mem_cons] at hmem
      have htail := hmem.resolve_left hne0
      rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
      rcases htail.1 with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
      · refine suppBounded_mul ?_ (fun x => norm_finset_prod_le_one _ _ fun k _ => by rw [norm_star]; exact (hg k).1 _)
        refine suppBounded_finset_prod _ _ (fun k _ x => (hg k).1 _) ?_
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, suppBounded_shift _ (hg j)⟩
      · have hcomm : (fun x : ℤ =>
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => sigmaZ (Q k) - embedZ (Q m) = Q' i),
              g k (x + evalZ (Q k) a h)) *
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => embedZ (Q k) - embedZ (Q m) = Q' i),
              star (g k x))) =
          (fun x : ℤ =>
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => embedZ (Q k) - embedZ (Q m) = Q' i),
              star (g k x)) *
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => sigmaZ (Q k) - embedZ (Q m) = Q' i),
              g k (x + evalZ (Q k) a h))) := by ext x; ring
        rw [hcomm]
        refine suppBounded_mul ?_ (fun x => norm_finset_prod_le_one _ _ fun k _ => (hg k).1 _)
        refine suppBounded_finset_prod _ _ (fun k _ x => by rw [norm_star]; exact (hg k).1 _) ?_
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, suppBounded_star (hg j)⟩
  ·
    intro a; ext x; simp [g']
  ·
    have hF : ∀ z : ℤ, SuppBounded N (fun x => ∏ j : Fin s, g j (x + evalZ (Q j) z h)) := fun z =>
      suppBounded_finset_prod Finset.univ (fun j x => g j (x + evalZ (Q j) z h))
        (fun j _ x => (hg j).1 _) ⟨⟨0, hD.hs⟩, Finset.mem_univ _, suppBounded_shift _ (hg ⟨0, hD.hs⟩)⟩
    have hv := vdc_sum_step_fwd hN hM hH hHM hgb hF

    have hmatch : ∀ a : ℤ,
        ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∑' x : ℤ, (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
            star (∏ j : Fin s, g j (x + evalZ (Q j) z h))) =
        polyAvg M Q' (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a) := by
      intro a
      let ha : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) h a
      have hinner : ∀ z : ℤ,
          (∑' x : ℤ, (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
            star (∏ j : Fin s, g j (x + evalZ (Q j) z h))) =
          ∑' x : ℤ, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha) := by
        intro z
        have hpt : ∀ x : ℤ,
            (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
              star (∏ j : Fin s, g j (x + evalZ (Q j) z h)) =
            g_base' a (x + evalZ (Q m) z h) *
              ∏ i : Fin L.length, g' a i ((x + evalZ (Q m) z h) + evalZ (Q' i) z ha) := by
          intro x
          let y : ℤ := x + evalZ (Q m) z h
          have heval_sig : ∀ j : Fin s,
              x + evalZ (Q j) (z + a) h =
              y + evalZ (sigmaZ (Q j) - embedZ (Q m)) z ha + evalZ (Q j) a h := by
            intro j
            have h1 := evalZ_sigma (Q j) z h a
            have h2 := evalZ_embed (Q m) z h a
            have h3 : evalZ (sigmaZ (Q j) - embedZ (Q m)) z ha =
                evalZ (sigmaZ (Q j)) z ha - evalZ (embedZ (Q m)) z ha := by
              unfold evalZ evalMPoly
              simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            dsimp only [y, ha] at h3 ⊢
            linarith
          have heval_emb : ∀ j : Fin s,
              x + evalZ (Q j) z h = y + evalZ (embedZ (Q j) - embedZ (Q m)) z ha := by
            intro j
            have h1 := evalZ_embed (Q j) z h a
            have h2 := evalZ_embed (Q m) z h a
            have h3 : evalZ (embedZ (Q j) - embedZ (Q m)) z ha =
                evalZ (embedZ (Q j)) z ha - evalZ (embedZ (Q m)) z ha := by
              unfold evalZ evalMPoly
              simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            dsimp only [y, ha] at h3 ⊢
            linarith

          have hprod_sig :
              ∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h) =
              (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                g j (y + evalZ (Q j) a h)) *
              g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
                  g j (y + evalZ (Q' i) z ha + evalZ (Q j) a h) := by
            have hsplit0 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin s))
              (fun j => sigmaZ (Q j) - embedZ (Q m) = 0)
              (fun j => g j (x + evalZ (Q j) (z + a) h))).symm
            rw [hsplit0]
            have hpart0 :
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                  g j (x + evalZ (Q j) (z + a) h) =
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                  g j (y + evalZ (Q j) a h) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have h0 : sigmaZ (Q j) - embedZ (Q m) = 0 := (Finset.mem_filter.mp hj).2
              rw [heval_sig j, h0]
              have hev0 : evalZ (0 : ZPoly d (r + 1)) z ha = 0 := by simp [evalZ, evalMPoly]
              rw [hev0, add_zero]
            rw [hpart0, mul_assoc]
            congr 1

            have hmaps_sig : ∀ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => ¬ (sigmaZ (Q j) - embedZ (Q m) = 0)),
                ∃ i : Fin L.length, Q' i = sigmaZ (Q j) - embedZ (Q m) := by
              intro j hj
              have hne0 : sigmaZ (Q j) - embedZ (Q m) ≠ 0 := (Finset.mem_filter.mp hj).2
              have hmemL : sigmaZ (Q j) - embedZ (Q m) ∈ L := by
                dsimp only [L, vdcStepList]
                rw [List.mem_cons]
                by_cases hq : sigmaZ (Q j) - embedZ (Q m) = q0
                · exact Or.inl hq
                · refine Or.inr ?_
                  rw [List.mem_dedup, List.mem_filter]
                  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩),
                    decide_eq_true ⟨hne0, hq⟩⟩
              obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
              exact ⟨i, hi⟩
            choose idx_sig hidx_sig using hmaps_sig
            let S_nz := (Finset.univ : Finset (Fin s)).filter (fun j => ¬ (sigmaZ (Q j) - embedZ (Q m) = 0))
            have h0_mem : ⟨0, hD.hs⟩ ∈ S_nz := by
              simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
              intro h0
              have hdeg1 : degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) = 0 := by
                rw [h0]; exact (degZ_eq_zero_iff 0).mpr rfl
              have hlt : degZ (Q m) ≤ degZ (Q ⟨0, hD.hs⟩) := hD.max_deg m
              by_cases hm0 : m = ⟨0, hD.hs⟩
              · subst hm0
                have := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
                omega
              · have hne_q0 : sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) ≠ 0 := fun hz =>
                  hdist.2 m ((sub_self (embedZ (Q m))).trans hz.symm)
                exact hne_q0 h0
            rw [← Finset.mul_prod_erase _ _ h0_mem]
            congr 1
            · rw [heval_sig ⟨0, hD.hs⟩, hQ'0]
            ·
              have hfib_map : ∀ j ∈ S_nz.erase ⟨0, hD.hs⟩,
                  ∃ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                    sigmaZ (Q j) - embedZ (Q m) = Q' i := by
                intro j hj
                have hj_mem : j ∈ S_nz := (Finset.mem_erase.mp hj).2
                have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := (Finset.mem_erase.mp hj).1
                refine ⟨idx_sig j hj_mem, ?_, (hidx_sig j hj_mem).symm⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun hi0 => ?_⟩
                have hi_eq : idx_sig j hj_mem = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : sigmaZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_sig j hj_mem, hi_eq, hQ'0]
                exact hdist.1 j hj_ne0 hq_eq
              let f_idx : Fin s → Fin L.length := fun j =>
                if hj : j ∈ S_nz then idx_sig j hj else ⟨0, hs'⟩
              have hf_maps : ∀ j ∈ S_nz.erase ⟨0, hD.hs⟩,
                  f_idx j ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
                intro j hj
                have hj_mem : j ∈ S_nz := (Finset.mem_erase.mp hj).2
                have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := (Finset.mem_erase.mp hj).1
                simp only [f_idx, eq_true hj_mem, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hi0
                have hi_eq : idx_sig j hj_mem = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : sigmaZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_sig j hj_mem, hi_eq, hQ'0]
                exact hdist.1 j hj_ne0 hq_eq
              rw [← Finset.prod_fiberwise_of_maps_to (g := f_idx) hf_maps]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hi_ne0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
              have hQi_ne0 : Q' i ≠ 0 := by
                have hmemL : Q' i ∈ L := List.get_mem L i
                have hne_q0 : Q' i ≠ q0 := fun h0 => hi_ne0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
                dsimp only [L, vdcStepList] at hmemL
                rw [List.mem_cons] at hmemL
                have ht := hmemL.resolve_left hne_q0
                rw [List.mem_dedup, List.mem_filter] at ht
                exact (of_decide_eq_true ht.2).1
              have hfilt_eq :
                  (S_nz.erase ⟨0, hD.hs⟩).filter (fun j => f_idx j = i) =
                  (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨_, hj_mem⟩, hf_eq⟩
                  simp only [f_idx, eq_true hj_mem, ↓reduceDIte] at hf_eq
                  rw [← hf_eq, hidx_sig j hj_mem]
                · intro heq
                  have hj_mem : j ∈ S_nz := by
                    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
                    rw [heq]; exact hQi_ne0
                  have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := by
                    intro h0; subst h0
                    exact hi_ne0 (congrArg Fin.val (hQ'_inj (heq.symm.trans hQ'0.symm)))
                  refine ⟨⟨hj_ne0, hj_mem⟩, ?_⟩
                  simp only [f_idx, eq_true hj_mem, ↓reduceDIte]
                  exact hQ'_inj ((hidx_sig j hj_mem).trans heq)
              rw [hfilt_eq]
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [heval_sig j, (Finset.mem_filter.mp hj).2]

          have hprod_emb :
              star (∏ j : Fin s, g j (x + evalZ (Q j) z h)) =
              star (g m y) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
                  star (g j (y + evalZ (Q' i) z ha)) := by
            rw [star_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
            congr 1
            · have hmaps_emb : ∀ j ∈ Finset.univ.erase m,
                  ∃ i : Fin L.length, Q' i = embedZ (Q j) - embedZ (Q m) := by
                intro j hj
                have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
                have hne0 : embedZ (Q j) - embedZ (Q m) ≠ 0 :=
                  sub_ne_zero.mpr fun heq => hjm (hD.injective (embedZ_injective heq))
                have hneq0 : embedZ (Q j) - embedZ (Q m) ≠ q0 := hdist.2 j
                have hmemL : embedZ (Q j) - embedZ (Q m) ∈ L := by
                  dsimp only [L, vdcStepList]
                  rw [List.mem_cons]
                  refine Or.inr ?_
                  rw [List.mem_dedup, List.mem_filter]
                  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩),
                    decide_eq_true ⟨hne0, hneq0⟩⟩
                obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
                exact ⟨i, hi⟩
              choose idx_emb hidx_emb using hmaps_emb
              let f_emb : Fin s → Fin L.length := fun j =>
                if hj : j ∈ Finset.univ.erase m then idx_emb j hj else ⟨0, hs'⟩
              have hf_maps : ∀ j ∈ Finset.univ.erase m,
                  f_emb j ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
                intro j hj
                simp only [f_emb, eq_true hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hi0
                have hi_eq : idx_emb j hj = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : embedZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_emb j hj, hi_eq, hQ'0]
                exact hdist.2 j hq_eq
              rw [← Finset.prod_fiberwise_of_maps_to (g := f_emb) hf_maps]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hi_ne0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
              have hQi_ne0 : Q' i ≠ 0 := by
                have hmemL : Q' i ∈ L := List.get_mem L i
                have hne_q0 : Q' i ≠ q0 := fun h0 => hi_ne0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
                dsimp only [L, vdcStepList] at hmemL
                rw [List.mem_cons] at hmemL
                have ht := hmemL.resolve_left hne_q0
                rw [List.mem_dedup, List.mem_filter] at ht
                exact (of_decide_eq_true ht.2).1
              have hfilt_eq :
                  (Finset.univ.erase m).filter (fun j => f_emb j = i) =
                  (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                constructor
                · rintro ⟨hjm, hf_eq⟩
                  have hj_mem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
                  simp only [f_emb, eq_true hj_mem, ↓reduceDIte] at hf_eq
                  rw [← hf_eq, hidx_emb j hj_mem]
                · intro heq
                  have hjm : j ≠ m := fun h => hQi_ne0 (by rw [← heq, h, sub_self])
                  have hj_mem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
                  refine ⟨hjm, ?_⟩
                  simp only [f_emb, eq_true hj_mem, ↓reduceDIte]
                  exact hQ'_inj ((hidx_emb j hj_mem).trans heq)
              rw [hfilt_eq]
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [heval_emb j, (Finset.mem_filter.mp hj).2]

          rw [hprod_sig, hprod_emb]
          have hsplit_L :
              ∏ i : Fin L.length, g' a i (y + evalZ (Q' i) z ha) =
              g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ((∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
                    g j (y + evalZ (Q' i) z ha + evalZ (Q j) a h)) *
                 (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
                    star (g j (y + evalZ (Q' i) z ha)))) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hs'⟩ : Fin L.length))]
            have herase : (Finset.univ : Finset (Fin L.length)).erase ⟨0, hs'⟩ =
                (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
              ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
              exact not_congr Fin.ext_iff
            rw [herase]
            refine congrArg (g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) * ·) ?_
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
            simp [g', hi0]
          rw [hsplit_L, Finset.prod_mul_distrib]
          dsimp only [g_base']
          ring
        simp_rw [hpt]
        exact Equiv.tsum_eq (Equiv.addRight (evalZ (Q m) z h))
          (fun y => g_base' a y * ∏ i : Fin L.length, g' a i (y + evalZ (Q' i) z ha))
      simp_rw [hinner]

      have hgb' : SuppBounded N (g_base' a) :=
        suppBounded_mul (suppBounded_star (hg m)) fun x =>
          norm_finset_prod_le_one _ _ fun j _ => (hg j).1 _
      rcases hgb' with ⟨_, B, _, hBsupp⟩
      unfold polyAvg
      rw [tsum_eq_sum (s := B) fun x hx => by rw [hBsupp x hx, zero_mul]]
      have hlhs : ∀ z ∈ Finset.Icc (1 : ℤ) M,
          (∑' x : ℤ, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha)) =
          ∑ x ∈ B, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha) := fun z _ =>
        tsum_eq_sum fun x hx => by rw [hBsupp x hx, zero_mul]
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; ring
    refine hv.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => ?_)
        (inv_nonneg.mpr (sq_nonneg _))) zero_le_two) le_rfl)
    rw [hmatch (h₁ - h₂)]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr (Nat.cast_nonneg _))

set_option maxHeartbeats 2000000 in
lemma linearDirs_shape {d r s : ℕ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFromFull d Q) (hlin : degZ (Q ⟨0, hD.hs⟩) = 1) (k : Fin s) :
    HasShape (d - 1) (linearDirs hD.hs Q k) := by
  unfold linearDirs
  by_cases hk0 : k.val = 0
  · simp only [eq_true hk0, ↓reduceIte]
    have h0 := hD.lead_zero
    rw [hlin] at h0
    exact h0
  · simp only [eq_false hk0, ↓reduceIte]
    have hkne : k ≠ ⟨0, hD.hs⟩ := fun h => hk0 (congrArg Fin.val h)
    have hdiff_ne : Q ⟨0, hD.hs⟩ - Q k ≠ 0 := sub_ne_zero.mpr fun h => hkne (hD.injective h.symm)
    have hdiff_pos : 1 ≤ degZ (Q ⟨0, hD.hs⟩ - Q k) := (degZ_pos_iff _).mpr hdiff_ne
    have hdiff_le : degZ (Q ⟨0, hD.hs⟩ - Q k) ≤ 1 :=
      (degZ_sub_le_max _ _).trans (max_le (by omega) ((hD.max_deg k).trans (by omega)))
    have hdiff_eq1 : degZ (Q ⟨0, hD.hs⟩ - Q k) = 1 := by omega
    have hj := hD.lead_diff k hkne
    rw [hdiff_eq1] at hj
    exact hj

private lemma PetPathFull.hs_start {d r r' s s' : ℕ}
    {Q : Fin s → ZPoly d r} {Q' : Fin s' → ZPoly d r'}
    (P : PetPathFull d Q Q') (hs' : 1 ≤ s') : 1 ≤ s := by
  cases P with
  | nil _ => exact hs'
  | step hD _ _ _ _ => exact hD.hs

private lemma pet_step_combine {k : ℕ} {X Y ε₁ ε₂ A₁ B₁ Gsum : ℝ}
    (hY : 0 ≤ Y) (hε1 : 0 ≤ ε₁) (hε1_le : ε₁ ≤ 1) (hε2 : 0 ≤ ε₂)
    (hvdc : X ^ 2 ≤ 2 * Y + 2 * ε₁)
    (hYp : Y ^ (2 ^ k) ≤ A₁ * (3 * Gsum) + B₁ * (ε₁ + ε₂)) :
    (X ^ 2) ^ (2 ^ k) ≤ (4 : ℝ) ^ (2 ^ k) * 3 * A₁ * Gsum + (4 : ℝ) ^ (2 ^ k) * (B₁ + 1) * (ε₁ + ε₂) := by
  let p : ℕ := 2 ^ k
  have hp_pos : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
  have h1 := pow_two_add_le k (mul_nonneg zero_le_two hY) (mul_nonneg zero_le_two hε1)
  have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by rw [← mul_pow]; norm_num
  have hε : ε₁ ^ p ≤ ε₁ := pow_le_of_le_one hε1 hε1_le (by omega)
  have hpow : (X ^ 2) ^ p ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := by
    calc (X ^ 2) ^ p
        ≤ (2 * Y + 2 * ε₁) ^ p := pow_le_pow_left₀ (sq_nonneg _) hvdc p
      _ ≤ (2 : ℝ) ^ p * ((2 * Y) ^ p + (2 * ε₁) ^ p) := h1
      _ = (4 : ℝ) ^ p * (Y ^ p + ε₁ ^ p) := by rw [mul_pow, mul_pow, ← mul_add, ← mul_assoc, h4]
      _ ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) (by positivity)
  have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ p := by positivity
  have hstep : Y ^ p + ε₁ ≤ 3 * A₁ * Gsum + (B₁ + 1) * (ε₁ + ε₂) := by linarith
  calc (X ^ 2) ^ p ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := hpow
    _ ≤ (4 : ℝ) ^ p * (3 * A₁ * Gsum + (B₁ + 1) * (ε₁ + ε₂)) := mul_le_mul_of_nonneg_left hstep h4nn
    _ = (4 : ℝ) ^ p * 3 * A₁ * Gsum + (4 : ℝ) ^ p * (B₁ + 1) * (ε₁ + ε₂) := by ring

-- Fold the analytic estimate along a path chosen from polynomial
-- data alone, keeping both interval lengths free until the last step.
set_option maxHeartbeats 2000000 in
lemma pet_path_box_boundFull {d r r' s s' : ℕ}
    {Q : Fin s → ZPoly d r} {Q' : Fin s' → ZPoly d r'}
    (P : PetPathFull d Q Q')
    (hD' : DescendsFromFull d Q') (hlin' : degZ (Q' ⟨0, hD'.hs⟩) = 1) :
    ∃ (A B : ℝ), 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (N M H L : ℕ) (_hN : 1 ≤ N) (_hM : 1 ≤ M) (_hH : 1 ≤ H) (_hHM : H ≤ M) (hL : 1 ≤ L) (_hLM : L ≤ M),
      ∀ (h : Fin r → ℤ) (g_base : ℤ → ℂ) (g : Fin s → ℤ → ℂ),
        SuppBounded N g_base → (∀ j : Fin s, SuppBounded N (g j)) →
        ((N : ℝ)⁻¹ * ‖polyAvg M Q h g_base g‖) ^ (2 ^ (P.len + s')) ≤
          A * ((((2 * H + 1 : ℕ) : ℝ) ^ P.len)⁻¹ *
            ∑ u ∈ Fintype.piFinset (fun _ : Fin P.len => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                  (evalMPoly (linearDirs hD'.hs Q' k)
                    (Fin.append h u ∘ Fin.cast P.r_eq)))
                (g ⟨0, P.hs_start hD'.hs⟩)) +
          B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
  induction P with
  | @nil r s Q =>
    obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hD'.hs).symm⟩
    subst hm
    refine ⟨max 1 (linBoxC m), max 1 (linBoxD m), le_max_left _ _, le_max_left _ _, ?_⟩
    intro N M H L hN hM hH _ hL hLM h g_base g hgb hg
    have hdeg_all : ∀ j : Fin (m + 1), degZ (Q j) = 1 := fun j => by
      have h1 : 1 ≤ degZ (Q j) := (degZ_pos_iff _).mpr (hD'.nonzero j)
      have h2 : degZ (Q j) ≤ 1 := (hD'.max_deg j).trans hlin'.le
      omega
    let α : Fin (m + 1) → ℤ := fun j => evalMPoly (leadZ (Q j)) h
    have havg_eq : polyAvg M Q h g_base g =
        ∑' x : ℤ, g_base x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∏ j : Fin (m + 1), g j (x + α j * z)) := by
      unfold polyAvg
      refine tsum_congr fun x => ?_
      congr 2
      refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun j _ => ?_
      rw [evalZ_eq_leadZ_mul_of_degZ_eq_one (hdeg_all j) z h]
    have hlin_bound := linear_averages_box m hN hM hL hLM α hgb hg
    rw [← havg_eq] at hlin_bound
    have hlen0 : (PetPathFull.nil Q).len = 0 := by simp [PetPathFull.len]
    let u0 : Fin (PetPathFull.nil Q).len → ℤ := fun i => Fin.elim0 (Fin.cast hlen0 i)
    have hsum0 : ∑ u ∈ Fintype.piFinset (fun _ : Fin (PetPathFull.nil Q).len => Finset.Icc (-(H : ℤ)) H),
        (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
          (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
            (evalMPoly (linearDirs hD'.hs Q k) (Fin.append h u ∘ Fin.cast (PetPathFull.nil Q).r_eq)))
          (g ⟨0, (PetPathFull.nil Q).hs_start hD'.hs⟩) =
        (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
          (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
            (evalMPoly (linearDirs hD'.hs Q k) (Fin.append h u0 ∘ Fin.cast (PetPathFull.nil Q).r_eq)))
          (g ⟨0, (PetPathFull.nil Q).hs_start hD'.hs⟩) := by
      refine Finset.sum_eq_single u0 (fun u _ hu => absurd (funext fun i => Fin.elim0 (Fin.cast hlen0 i)) hu) ?_
      intro hmem; exfalso; apply hmem
      rw [Fintype.mem_piFinset]; intro i; exact Fin.elim0 (Fin.cast hlen0 i)
    have hu0_app : Fin.append h u0 ∘ Fin.cast (PetPathFull.nil Q).r_eq = h := by
      ext i
      have hidx : Fin.cast (PetPathFull.nil Q).r_eq i = Fin.castAdd (PetPathFull.nil Q).len i := by ext; rfl
      rw [Function.comp_apply, hidx, Fin.append_left]
    rw [hsum0, hu0_app]
    simp only [PetPathFull.len, zero_add, pow_zero, inv_one, one_mul]
    have hdir_eq : (fun k : Fin (m + 1) => evalMPoly (linearDirs hD'.hs Q k) h) =
        linBoxDir (Nat.succ_pos m) α := by
      ext k
      unfold linearDirs linBoxDir
      by_cases hk0 : k.val = 0
      · simp [hk0, α]
      · simp only [eq_false hk0, ↓reduceIte, α]
        have hkne : k ≠ ⟨0, hD'.hs⟩ := fun heq => hk0 (congrArg Fin.val heq)
        have hsub_eq1 : degZ (Q ⟨0, hD'.hs⟩ - Q k) = 1 := by
          have h1 : 1 ≤ degZ (Q ⟨0, hD'.hs⟩ - Q k) :=
            (degZ_pos_iff _).mpr (sub_ne_zero.mpr fun heq => hkne (hD'.injective heq.symm))
          have h2 : degZ (Q ⟨0, hD'.hs⟩ - Q k) ≤ 1 :=
            (degZ_sub_le_max _ _).trans (max_le hlin'.le ((hD'.max_deg k).trans hlin'.le))
          omega
        have hlead_sub : leadZ (Q ⟨0, hD'.hs⟩ - Q k) = leadZ (Q ⟨0, hD'.hs⟩) - leadZ (Q k) := by
          simp only [leadZ, hsub_eq1, hlin', hdeg_all k, le_refl, ↓reduceDIte, Pi.sub_apply]
        rw [hlead_sub]
        unfold evalMPoly
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hdir_pt : ∀ k : Fin (m + 1),
        evalMPoly (linearDirs hD'.hs Q k) h = linBoxDir (Nat.succ_pos m) α k :=
      fun k => congrFun hdir_eq k
    simp_rw [hdir_pt]
    have hbox_nn : 0 ≤ (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
        (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos m) α k)) (g 0) := by
      rcases hg 0 with ⟨_, B, _, hBsupp⟩
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (boxPow_real_nonneg (Nat.succ_pos m) _ hBsupp).2
    have hLM_nn : 0 ≤ (L : ℝ) / (M : ℝ) := by positivity
    have hHM_nn : 0 ≤ (H : ℝ) / (M : ℝ) := by positivity
    refine hlin_bound.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hbox_nn
    · calc linBoxD m * ((L : ℝ) / (M : ℝ))
          ≤ max 1 (linBoxD m) * ((L : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hLM_nn
        _ ≤ max 1 (linBoxD m) * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_left _ _))
  | @step r s r' s' Q Q' hD hdeg2 m hmax P_rest ih =>
    obtain ⟨A₁, B₁, hA1, hB1, hrest⟩ := ih hD' hlin'
    let p : ℕ := 2 ^ (P_rest.len + s')
    refine ⟨(4 : ℝ) ^ p * 3 * A₁, (4 : ℝ) ^ p * (B₁ + 1), ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (4 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      nlinarith
    · have : (1 : ℝ) ≤ (4 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      nlinarith
    · intro N M H L hN hM hH hHM hL hLM h g_base g hgb hg
      obtain ⟨g_base', g', hgb', hg', hg0', hvdc⟩ :=
        vdc_poly_stepFull hN hM hH hHM hD hdeg2 m h hgb hg
      let Y : ℤ → ℝ := fun a =>
        (N : ℝ)⁻¹ * ‖polyAvg M (fun i => (vdcStepList hD.hs Q m).get i)
          (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a)‖
      have hY_nn : ∀ a, 0 ≤ Y a := fun _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)
      have hpow_eq : (PetPathFull.step hD hdeg2 m hmax P_rest).len + s' = 1 + (P_rest.len + s') := by
        simp [PetPathFull.len]; omega
      rw [hpow_eq, pow_add, pow_one, pow_mul]
      have havg_nn : 0 ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          Y (h₁ - h₂) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hY_nn _)
      have hHM_nn : 0 ≤ (H : ℝ) / (M : ℝ) := by positivity
      have hHM_le1 : (H : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hHM
      have hjensen :
          (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂)) ^ p ≤
          ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p := by
        let S := Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H
        have hcardS : (S.card : ℝ) = (H : ℝ) ^ 2 := by
          have hHcard : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
          have : S.card = H * H := by simp [S, Finset.card_product, hHcard]
          rw [sq]; exact_mod_cast this
        have hprob : ∑ _q ∈ S, ((H : ℝ) ^ 2)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardS, mul_inv_cancel₀ (by positivity)]
        have hj := sum_mul_pow_le_of_prob S (fun _ => ((H : ℝ) ^ 2)⁻¹) (fun _ _ => by positivity)
          hprob (fun q => Y (q.1 - q.2)) (fun q _ => hY_nn _) p
        simpa [S, Finset.sum_product, ← Finset.mul_sum] using hj
      let G : ℤ → ℝ := fun a =>
        ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ *
          ∑ u ∈ Fintype.piFinset (fun _ : Fin P_rest.len => Finset.Icc (-(H : ℤ)) H),
            (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
              (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                (evalMPoly (linearDirs hD'.hs Q' k)
                  (Fin.append (Fin.snoc (α := fun _ => ℤ) h a) u ∘ Fin.cast P_rest.r_eq)))
              (g ⟨0, hD.hs⟩))
      have hG_nn : ∀ a : ℤ, 0 ≤ G a := fun a => by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
        rcases hg ⟨0, hD.hs⟩ with ⟨_, B, _, hBsupp⟩
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (boxPow_real_nonneg hD'.hs _ hBsupp).2
      have hY_ih : ∀ a : ℤ, Y a ^ p ≤ A₁ * G a + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
        intro a
        have h1 := hrest N M H L hN hM hH hHM hL hLM
          (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a) (hgb' a) (hg' a)
        refine h1.trans (le_of_eq ?_)
        refine congrArg (· + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) ?_
        refine congrArg (A₁ * ·) ?_
        refine congrArg ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        refine congrArg ((N : ℝ)⁻¹ * ·) ?_
        have h0_eq : g' a ⟨0, P_rest.hs_start hD'.hs⟩ =
            fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h) := hg0' a
        rw [h0_eq, boxPowR_shift]
      have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
      have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have havg_ih :
          ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p ≤
          A₁ * (3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a)) +
          B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
        calc ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p
            ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
                (A₁ * G (h₁ - h₂) + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => hY_ih (h₁ - h₂))
                (by positivity)
          _ = A₁ * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, G (h₁ - h₂)) +
              B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcardH, nsmul_eq_mul]
              field_simp
          _ ≤ A₁ * (3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a)) +
              B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
              exact add_le_add (mul_le_mul_of_nonneg_left (fejer_sum_le_three_unifSymm hH G hG_nn) (by linarith)) le_rfl
      have hr_step : r' = r + (P_rest.len + 1) := (PetPathFull.step hD hdeg2 m hmax P_rest).r_eq
      have hcons_sum :
          ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a =
          ((((2 * H + 1 : ℕ) : ℝ) ^ (P_rest.len + 1))⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin (P_rest.len + 1) => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                  (evalMPoly (linearDirs hD'.hs Q' k)
                    (Fin.append h v ∘ Fin.cast hr_step)))
                (g ⟨0, hD.hs⟩)) := by
        let E : (Fin (P_rest.len + 1) → ℤ) ≃ ℤ × (Fin P_rest.len → ℤ) :=
          { toFun := fun v => (v 0, Fin.tail v)
            invFun := fun q => Fin.cons (α := fun _ => ℤ) q.1 q.2
            left_inv := fun v => Fin.cons_self_tail v
            right_inv := fun ⟨a, u⟩ => by ext <;> simp [Fin.tail_cons] }
        have hpi :
            Fintype.piFinset (fun _ : Fin (P_rest.len + 1) => Finset.Icc (-(H : ℤ)) H) =
            (Finset.Icc (-(H : ℤ)) H ×ˢ
              Fintype.piFinset (fun _ : Fin P_rest.len => Finset.Icc (-(H : ℤ)) H)).map E.symm.toEmbedding := by
          ext v
          simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
          constructor
          · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
          · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ i
            dsimp only [E, Equiv.coe_fn_symm_mk]
            cases i using Fin.cases with
            | zero => simpa using ha
            | succ j => simpa using hu j
        rw [hpi, Finset.sum_map, Finset.sum_product]
        have hpow_inv : (((2 * H + 1 : ℕ) : ℝ) ^ (P_rest.len + 1))⁻¹ =
            ((2 * H + 1 : ℕ) : ℝ)⁻¹ * (((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ := by
          rw [pow_succ, mul_inv]; ring
        rw [hpow_inv, mul_assoc]
        refine congrArg (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [G]
        refine congrArg ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        refine congrArg ((N : ℝ)⁻¹ * ·) ?_
        have hvec : Fin.append (Fin.snoc (α := fun _ => ℤ) h a) u ∘ Fin.cast P_rest.r_eq =
            Fin.append h (E.symm.toEmbedding (a, u)) ∘ Fin.cast hr_step := by
          ext i
          dsimp only [Function.comp_apply, Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
          have hr'eq : r' = r + 1 + P_rest.len := P_rest.r_eq
          by_cases hlt1 : i.val < r
          · have h1 : (Fin.cast P_rest.r_eq i) = Fin.castAdd P_rest.len (Fin.castSucc ⟨i.val, hlt1⟩) := by ext; rfl
            have h2 : (Fin.cast hr_step i) = Fin.castAdd (P_rest.len + 1) ⟨i.val, hlt1⟩ := by ext; rfl
            rw [h1, h2, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
          · by_cases heqr : i.val = r
            · have h1 : (Fin.cast P_rest.r_eq i) = Fin.castAdd P_rest.len (Fin.last r) := by ext; simp [heqr]
              have h2 : (Fin.cast hr_step i) = Fin.natAdd r (0 : Fin (P_rest.len + 1)) := by ext; simp [heqr]
              rw [h1, h2, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.cons_zero]
            · have hgt : r < i.val := by omega
              let j : Fin P_rest.len := ⟨i.val - (r + 1), by omega⟩
              have h1 : (Fin.cast P_rest.r_eq i) = Fin.natAdd (r + 1) j := by ext; simp [j]; omega
              have h2 : (Fin.cast hr_step i) = Fin.natAdd r j.succ := by ext; simp [j]; omega
              rw [h1, h2, Fin.append_right, Fin.append_right, Fin.cons_succ]
        rw [hvec]
      rw [hcons_sum] at havg_ih
      exact pet_step_combine havg_nn hHM_nn hHM_le1 (by positivity) hvdc (hjensen.trans havg_ih)

set_option maxHeartbeats 2000000 in
theorem peluse_pet_boxFull {d s : ℕ}
    (Q : Fin s → ZPoly d 0) (hD : DescendsFromFull d Q) :
    ∃ (r s' : ℕ) (hs' : 1 ≤ s') (c : Fin s' → MPoly d r) (A B : ℝ),
      (2 ≤ s → 2 ≤ s') ∧
      1 ≤ A ∧ 1 ≤ B ∧
      (∀ k : Fin s', HasShape (d - 1) (c k)) ∧
      ∀ (N M H L : ℕ) (_hN : 1 ≤ N) (_hM : 1 ≤ M) (_hH : 1 ≤ H) (_hHM : H ≤ M) (hL : 1 ≤ L) (_hLM : L ≤ M),
      ∀ (g_base : ℤ → ℂ) (g : Fin s → ℤ → ℂ),
        SuppBounded N g_base → (∀ j : Fin s, SuppBounded N (g j)) →
        ((N : ℝ)⁻¹ * ‖polyAvg M Q Fin.elim0 g_base g‖) ^ (2 ^ (r + s')) ≤
          A * ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (evalMPoly (c k) h))
                (g ⟨0, hD.hs⟩)) +
          B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
  have hd_pos : 1 ≤ d := by
    have h1 := (degZ_pos_iff _).mpr (hD.nonzero ⟨0, hD.hs⟩)
    have h2 := degZ_le (Q ⟨0, hD.hs⟩)
    omega
  obtain ⟨r', s', Q', P, hD', hlin'⟩ :=
    pet_reduce_to_linearFull (d - 1) Q hD (by have := degZ_le (Q ⟨0, hD.hs⟩); omega)
  have hr_eq : r' = P.len := by
    have := P.r_eq
    omega
  obtain ⟨A, B, hA, hB, hbound⟩ := pet_path_box_boundFull P hD' hlin'
  refine ⟨r', s', hD'.hs, linearDirs hD'.hs Q', A, B, P.s_ge_two, hA, hB,
    fun k => linearDirs_shape hD' hlin' k, ?_⟩
  intro N M H L hN hM hH hHM hL hLM g_base g hgb hg
  have hb := hbound N M H L hN hM hH hHM hL hLM Fin.elim0 g_base g hgb hg
  have hpow_r : P.len + s' = r' + s' := by omega
  rw [hpow_r] at hb
  refine hb.trans (le_of_eq ?_)
  refine congrArg (· + B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) ?_
  refine congrArg (A * ·) ?_
  refine congrArg₂ (· * ·) (congrArg (fun n : ℕ => (((2 * H + 1 : ℕ) : ℝ) ^ n)⁻¹) hr_eq.symm) ?_
  let Er : (Fin P.len → ℤ) ≃ (Fin r' → ℤ) :=
    { toFun := fun u => u ∘ Fin.cast hr_eq
      invFun := fun h => h ∘ Fin.cast hr_eq.symm
      left_inv := fun u => by ext i; simp
      right_inv := fun h => by ext i; simp }
  have hpi : Fintype.piFinset (fun _ : Fin r' => Finset.Icc (-(H : ℤ)) H) =
      (Fintype.piFinset (fun _ : Fin P.len => Finset.Icc (-(H : ℤ)) H)).map Er.toEmbedding := by
    ext h
    simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hh
      exact ⟨h ∘ Fin.cast hr_eq.symm, fun i => hh _, by ext i; simp [Er]⟩
    · rintro ⟨u, hu, rfl⟩ i
      exact hu _
  rw [hpi, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg ((N : ℝ)⁻¹ * ·) ?_
  have happ : Fin.append (Fin.elim0 : Fin 0 → ℤ) u ∘ Fin.cast P.r_eq = Er.toEmbedding u := by
    ext i
    have hidx : Fin.cast P.r_eq i = Fin.natAdd 0 (Fin.cast hr_eq i) := by ext; simp
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, Er, hidx, Fin.append_right]
    rfl
  simp_rw [happ]

end PetCore
end
end Conjectures.Goldbach.Ogp07.LawCount

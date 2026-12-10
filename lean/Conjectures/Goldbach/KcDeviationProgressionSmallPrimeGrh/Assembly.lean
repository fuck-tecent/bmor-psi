import Mathlib
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.WheelAndSing
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.GrhProgL2

/-!
# Final Assembly for `L-goldbach-kc-deviation-progression-small-prime-grh`

Combines:
1. Canonical even-modulus reduction (`d0 = lcm d 2`, `r0 = n0 % d0`),
2. Small-`h` (`h < H0(A)`) and small-`M` (`M < exp 64`) trivial bounds,
3. Wheel choice `z = ⌊(1/8) log (2 + M)⌋₊`, `Q = Q_lift d0 z`, `D = d0 * Q`,
4. Progression Part (i) combining:
   - Piece 1: `hProgComp (A + 2)` summed over lifts `b ≡ r0 (mod d0)` via `sum_SD_sq_over_lift`,
   - Piece 2: `grh_prog_wheel_l2`,
   - Piece 3: `sum_NS_S_sub_SD_sq_le`,
5. Progression Part (ii) via uniform grid chaining and Markov's inequality using `C2 * SD_fn d0 r0 ≤ S n`.
-/

namespace KcProgGrh

open Finset Real KcDev.SingularWheel
open scoped BigOperators

noncomputable section

private lemma sq_add_add_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private def intSet (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
    (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))

private def Rval (h : ℝ) (sgn : Bool) (n : ℕ) (lo hi : ℝ) (lc rc : Bool) : ℝ :=
  ∑ t ∈ intSet h lo hi lc rc, w t * w (if sgn then n - t else n + t)

private lemma Rval_nonneg (h : ℝ) (sgn : Bool) (n : ℕ) (lo hi : ℝ) (lc rc : Bool) :
    0 ≤ Rval h sgn n lo hi lc rc :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (w_nonneg _)

private lemma S_nonneg (n : ℕ) : 0 ≤ S n := by
  rw [S_eq_two_C2_singular]
  have h1 := CentralSelberg.singular_one_le n
  have hC := C2_pos
  positivity

/-- Elementary log-power bound: for `1 ≤ x` and `1 ≤ m`, `(log x)^m ≤ (4m)^m * x^(1/4)`. -/
private lemma log_pow_le_rpow_quarter {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    (Real.log x) ^ m ≤ (4 * (m : ℝ)) ^ m * x ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have h1 : Real.log (x ^ (1 / (4 * (m : ℝ)))) ≤ x ^ (1 / (4 * (m : ℝ))) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / (4 * (m : ℝ))))]
  have h2 : Real.log x ≤ 4 * (m : ℝ) * x ^ (1 / (4 * (m : ℝ))) := by
    rw [Real.log_rpow hx0] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 h4m.le
    have hsimp : 4 * (m : ℝ) * (1 / (4 * (m : ℝ)) * Real.log x) = Real.log x := by
      field_simp [h4m.ne']
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow := pow_le_pow_left₀ hlog_nn h2 m
  rw [mul_pow] at hpow
  have hxm : (x ^ (1 / (4 * (m : ℝ)))) ^ m = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; field_simp [hm0.ne']
  rw [hxm] at hpow
  exact hpow

/-- Cardinality of `(Icc (⌊N⌋₊ + 1) ⌊2N⌋₊).filter (fun n => (d : ℤ) ∣ n - a)` is at most `3 * (N / d)` when `d ≤ N`. -/
private lemma card_NS_le_three_div {N : ℝ} (hN : 3 ≤ N) {d : ℕ} (hd : 1 ≤ d) (a : ℤ)
    (hdN : (d : ℝ) ≤ N) :
    (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
      (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)).card : ℝ) ≤ 3 * (N / (d : ℝ)) := by
  let Sset := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
    (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
  by_cases hemp : Sset = ∅
  · change (Sset.card : ℝ) ≤ 3 * (N / (d : ℝ))
    rw [hemp]; simp; positivity
  · obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hd_pos : 0 < d := by omega
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hmod_eq : ∀ n ∈ Sset, n % d = n0 % d := by
      intro n hn
      have hd1 : (d : ℤ) ∣ (n : ℤ) - a := (Finset.mem_filter.mp hn).2.2
      have hd2 : (d : ℤ) ∣ (n0 : ℤ) - a := (Finset.mem_filter.mp hn0).2.2
      have hdiff : (d : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := by
        have : (n : ℤ) - (n0 : ℤ) = ((n : ℤ) - a) - ((n0 : ℤ) - a) := by ring
        rw [this]; exact dvd_sub hd1 hd2
      haveI : NeZero d := ⟨hd_pos.ne'⟩
      have hz : (n : ZMod d) = (n0 : ZMod d) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - (n0 : ℤ)) d).mpr hdiff
        push_cast at h0
        exact sub_eq_zero.mp h0
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hinj : Set.InjOn (fun n => n / d) (Sset : Set ℕ) := by
      intro n1 hn1 n2 hn2 hdiv
      have e1 := Nat.div_add_mod n1 d
      have e2 := Nat.div_add_mod n2 d
      have hm1 := hmod_eq n1 hn1
      have hm2 := hmod_eq n2 hn2
      have hq : n1 / d = n2 / d := hdiv
      rw [hm1, hq] at e1; rw [hm2] at e2; omega
    have himg : Sset.image (fun n => n / d) ⊆ Finset.Icc (Nat.floor N / d) (Nat.floor (2 * N) / d) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right hnI.2⟩
    have hc : Sset.card ≤ Nat.floor (2 * N) / d + 1 - Nat.floor N / d := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc])
    have hle : Nat.floor N / d ≤ Nat.floor (2 * N) / d + 1 :=
      le_trans (Nat.div_le_div_right (Nat.floor_mono (by linarith))) (Nat.le_succ _)
    have hcast : (Sset.card : ℝ) ≤ ((Nat.floor (2 * N) / d : ℕ) : ℝ) + 1 - ((Nat.floor N / d : ℕ) : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hc
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at this
      exact this
    have h1 : ((Nat.floor (2 * N) / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) :=
      (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hdR.le)
    have h2 : (1 : ℝ) ≤ N / (d : ℝ) := (one_le_div hdR).mpr hdN
    have h3 : 0 ≤ ((Nat.floor N / d : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3N : 2 * N / (d : ℝ) + N / (d : ℝ) = 3 * (N / (d : ℝ)) := by ring
    linarith

open Classical in
/-- Uniform grid chaining + Markov on an arithmetic progression `n % d0 = r0`. -/
theorem part_ii_from_part_i_prog
    {C1 N h : ℝ} (hC1 : 0 < C1) (hN : 3 ≤ N)
    (hh_lo : (Real.log (3 * N)) ^ 2 ≤ h) (hh_hi : h ≤ Real.sqrt N)
    {d0 r0 : ℕ} (h2d0 : 2 ∣ d0) (hd0 : 0 < d0) (hr0 : r0 < d0) (heven_r0 : Even r0)
    {E : ℝ} (hE_nn : 0 ≤ E)
    (hPart1 :
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0)
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let TS := intSet h lo hi lc rc
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤
          C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E ∧
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤
          C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E) :
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0)
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
      ((NS.filter (fun n : ℕ =>
        ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
          (let TS := intSet h lo hi lc rc
           |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
           |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n))).card : ℝ) ≤
        (640 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * (N / (d0 : ℝ)) * E := by
  intro NS ϑ hϑ0 hϑ1
  have hN0 : 0 < N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by nlinarith
  have hC2_pos : 0 < C2 := C2_pos
  have hd0R : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
  have hSD0_ge : 2 * C2 ≤ SD_fn d0 (r0 : ℤ) :=
    SD_fn_ge_two_C2 h2d0 (by rcases heven_r0 with ⟨m, hm⟩; exact ⟨(m : ℤ), by exact_mod_cast hm⟩) hd0
  have hSD0_pos : 0 < SD_fn d0 (r0 : ℤ) := by linarith
  set K : ℕ := Nat.ceil (8 / ϑ)
  have hK_ge : (8 / ϑ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by
    have : (0 : ℝ) < 8 / ϑ := by positivity
    linarith
  have hK_lt : (K : ℝ) < 8 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 10 / ϑ := by
    push_cast
    have h2 : (2 : ℝ) ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; nlinarith
    have h10 : 8 / ϑ + 2 / ϑ = 10 / ϑ := by ring
    linarith
  let x : ℕ → ℝ := fun j => (j : ℝ) * h / (K : ℝ)
  let δ : ℝ := h / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos hh_pos hK_pos_real
  have hδ_le : δ ≤ ϑ * h / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hK_pos_real (by norm_num : (0 : ℝ) < 8)]
    have h1 : 8 ≤ (K : ℝ) * ϑ := (div_le_iff₀ hϑ0).mp hK_ge
    nlinarith
  let BadGrid : ℕ → Bool → Bool → Finset ℕ := fun j rc sgn =>
    NS.filter (fun n => |Rval h sgn n 0 (x j) true rc - x j * S n| > (ϑ / 4) * h * S n)
  let Exc : Finset ℕ := NS.filter (fun n : ℕ =>
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      (|Rval h true n lo hi lc rc - (hi - lo) * S n| > ϑ * h * S n ∨
       |Rval h false n lo hi lc rc - (hi - lo) * S n| > ϑ * h * S n))
  let BigUnion : Finset ℕ :=
    (Finset.range (K + 1)).biUnion fun j =>
      ((BadGrid j true true ∪ BadGrid j true false) ∪
       (BadGrid j false true ∪ BadGrid j false false))
  have hExc_sub : Exc ⊆ BigUnion := by
    intro n hn
    by_contra hnot
    have hnNS : n ∈ NS := (Finset.mem_filter.mp hn).1
    have hgood : ∀ j ≤ K, ∀ rc sgn : Bool,
        |Rval h sgn n 0 (x j) true rc - x j * S n| ≤ (ϑ / 4) * h * S n := by
      intro j hj rc sgn
      by_contra hbad
      push_neg at hbad
      have hmem_bg : n ∈ BadGrid j rc sgn := Finset.mem_filter.mpr ⟨hnNS, hbad⟩
      have hmem_u : n ∈ BigUnion := by
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        cases rc <;> cases sgn <;> simp [hmem_bg]
      exact hnot hmem_u
    rcases (Finset.mem_filter.mp hn).2 with ⟨lo, hi, lc, rc, hlo, hlohi, hhi, hfail⟩
    have hSn_nn : 0 ≤ S n := S_nonneg n
    have hhi_nn : 0 ≤ hi := hlo.trans hlohi
    have hθhS_nn : 0 ≤ ϑ * h * S n := by positivity
    have hgood_any : ∀ sgn : Bool,
        |Rval h sgn n lo hi lc rc - (hi - lo) * S n| ≤ ϑ * h * S n := by
      intro sgn
      rw [abs_le]
      constructor
      · by_cases hshort : hi - lo ≤ ϑ * h
        · have hRnn := Rval_nonneg h sgn n lo hi lc rc
          have h1 : (hi - lo) * S n ≤ ϑ * h * S n := mul_le_mul_of_nonneg_right hshort hSn_nn
          linarith
        · push_neg at hshort
          set a' : ℕ := Nat.ceil (lo * (K : ℝ) / h)
          set b' : ℕ := Nat.floor (hi * (K : ℝ) / h)
          have hlo_a' : lo ≤ x a' := by
            dsimp only [x]; rw [le_div_iff₀ hK_pos_real]
            have h1 : lo * (K : ℝ) / h ≤ (a' : ℝ) := Nat.le_ceil _
            have h2 := (div_le_iff₀ hh_pos).mp h1; linarith
          have ha'_le : x a' ≤ lo + δ := by
            dsimp only [x, δ]
            have h1 : (a' : ℝ) ≤ lo * (K : ℝ) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
            have h2 : (a' : ℝ) * h ≤ lo * (K : ℝ) + h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [div_le_iff₀ hK_pos_real]
            calc (a' : ℝ) * h ≤ lo * (K : ℝ) + h := h2
              _ = (lo + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
          have hb'_le_hi : x b' ≤ hi := by
            dsimp only [x]; rw [div_le_iff₀ hK_pos_real]
            have h1 : (b' : ℝ) ≤ hi * (K : ℝ) / h := Nat.floor_le (by positivity)
            have h2 := (le_div_iff₀ hh_pos).mp h1; linarith
          have hhi_b' : hi - δ ≤ x b' := by
            dsimp only [x, δ]
            have h1 : hi * (K : ℝ) / h - 1 ≤ (b' : ℝ) := by linarith [Nat.lt_floor_add_one (hi * (K : ℝ) / h)]
            have h2 : hi * (K : ℝ) - h ≤ (b' : ℝ) * h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [le_div_iff₀ hK_pos_real]
            calc (hi - h / (K : ℝ)) * (K : ℝ) = hi * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
              _ ≤ (b' : ℝ) * h := h2
          have ha'_le_K : a' ≤ K := by
            refine Nat.ceil_le.mpr ?_; rw [div_le_iff₀ hh_pos]
            have : lo ≤ h := hlohi.trans hhi; nlinarith
          have hb'_le_K : b' ≤ K := by
            refine Nat.floor_le_of_le ?_; rw [div_le_iff₀ hh_pos]; nlinarith
          have hxa'_lt_xb' : x a' < x b' := by linarith
          have hsub1 : intSet h 0 (x a') true true ⊆ intSet h 0 (x b') true false := by
            intro t ht
            simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
            exact ⟨ht.1, ht.2.1, lt_of_le_of_lt ht.2.2 hxa'_lt_xb'⟩
          have hsub2 : intSet h 0 (x b') true false \ intSet h 0 (x a') true true ⊆
              intSet h lo hi lc rc := by
            intro t ht
            rw [Finset.mem_sdiff] at ht
            simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
            have ht_gt : x a' < (t : ℝ) := by
              by_contra hle; push_neg at hle; exact ht.2 ⟨ht.1.1, ht.1.2.1, hle⟩
            refine ⟨ht.1.1, ?_, ?_⟩
            · cases lc <;> simp <;> linarith
            · cases rc <;> simp <;> linarith
          have hR_ge : Rval h sgn n 0 (x b') true false - Rval h sgn n 0 (x a') true true ≤
              Rval h sgn n lo hi lc rc := by
            dsimp only [Rval]
            rw [← Finset.sum_sdiff hsub1]
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun t => w t * w (if sgn then n - t else n + t)) hsub2
              (fun t _ _ => mul_nonneg (w_nonneg t) (w_nonneg (if sgn then n - t else n + t)))
            linarith
          have hgb := (abs_le.mp (hgood b' hb'_le_K false sgn)).1
          have hga := (abs_le.mp (hgood a' ha'_le_K true sgn)).2
          have hdiff : (hi - lo) - (x b' - x a') ≤ 2 * δ := by linarith
          have hdiff_S : ((hi - lo) - (x b' - x a')) * S n ≤ (2 * δ) * S n :=
            mul_le_mul_of_nonneg_right hdiff hSn_nn
          have h2δ_S : (2 * δ) * S n ≤ (ϑ / 4) * h * S n :=
            mul_le_mul_of_nonneg_right (by linarith) hSn_nn
          have hexp : ((hi - lo) - (x b' - x a')) * S n =
              (hi - lo) * S n - x b' * S n + x a' * S n := by ring
          linarith
      · set a : ℕ := Nat.floor (lo * (K : ℝ) / h)
        set b : ℕ := Nat.ceil (hi * (K : ℝ) / h)
        have hxa_le_lo : x a ≤ lo := by
          dsimp only [x]; rw [div_le_iff₀ hK_pos_real]
          have h1 : (a : ℝ) ≤ lo * (K : ℝ) / h := Nat.floor_le (by positivity)
          have h2 := (le_div_iff₀ hh_pos).mp h1; linarith
        have hlo_xa : lo - δ ≤ x a := by
          dsimp only [x, δ]
          have h1 : lo * (K : ℝ) / h - 1 ≤ (a : ℝ) := by linarith [Nat.lt_floor_add_one (lo * (K : ℝ) / h)]
          have h2 : lo * (K : ℝ) - h ≤ (a : ℝ) * h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [le_div_iff₀ hK_pos_real]
          calc (lo - h / (K : ℝ)) * (K : ℝ) = lo * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
            _ ≤ (a : ℝ) * h := h2
        have hhi_le_xb : hi ≤ x b := by
          dsimp only [x]; rw [le_div_iff₀ hK_pos_real]
          have h1 : hi * (K : ℝ) / h ≤ (b : ℝ) := Nat.le_ceil _
          have h2 := (div_le_iff₀ hh_pos).mp h1; linarith
        have hxb_le : x b ≤ hi + δ := by
          dsimp only [x, δ]
          have h1 : (b : ℝ) ≤ hi * (K : ℝ) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h2 : (b : ℝ) * h ≤ hi * (K : ℝ) + h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [div_le_iff₀ hK_pos_real]
          calc (b : ℝ) * h ≤ hi * (K : ℝ) + h := h2
            _ = (hi + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
        have ha_le_K : a ≤ K := by
          refine Nat.floor_le_of_le ?_; rw [div_le_iff₀ hh_pos]
          have : lo ≤ h := hlohi.trans hhi; nlinarith
        have hb_le_K : b ≤ K := by
          refine Nat.ceil_le.mpr ?_; rw [div_le_iff₀ hh_pos]; nlinarith
        have hxa_le_xb : x a ≤ x b := by linarith
        have hsub1 : intSet h 0 (x a) true false ⊆ intSet h 0 (x b) true true := by
          intro t ht
          simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
          exact ⟨ht.1, ht.2.1, le_trans (le_of_lt ht.2.2) hxa_le_xb⟩
        have hsub2 : intSet h lo hi lc rc ⊆
            intSet h 0 (x b) true true \ intSet h 0 (x a) true false := by
          intro t ht
          rw [Finset.mem_sdiff]
          simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
          have ht_ge_lo : lo ≤ (t : ℝ) := by cases lc <;> simp at ht <;> linarith
          have ht_le_hi : (t : ℝ) ≤ hi := by cases rc <;> simp at ht <;> linarith
          refine ⟨⟨ht.1, by linarith, by linarith⟩, ?_⟩
          intro hbad; linarith [hbad.2.2]
        have hR_le : Rval h sgn n lo hi lc rc ≤
            Rval h sgn n 0 (x b) true true - Rval h sgn n 0 (x a) true false := by
          dsimp only [Rval]
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun t => w t * w (if sgn then n - t else n + t)) hsub2
            (fun t _ _ => mul_nonneg (w_nonneg t) (w_nonneg (if sgn then n - t else n + t)))
          rw [← Finset.sum_sdiff hsub1]
          linarith
        have hgb := (abs_le.mp (hgood b hb_le_K true sgn)).2
        have hga := (abs_le.mp (hgood a ha_le_K false sgn)).1
        have hdiff : (x b - x a) - (hi - lo) ≤ 2 * δ := by linarith
        have hdiff_S : ((x b - x a) - (hi - lo)) * S n ≤ (2 * δ) * S n :=
          mul_le_mul_of_nonneg_right hdiff hSn_nn
        have h2δ_S : (2 * δ) * S n ≤ (ϑ / 4) * h * S n :=
          mul_le_mul_of_nonneg_right (by linarith) hSn_nn
        have hexp : ((x b - x a) - (hi - lo)) * S n =
            x b * S n - x a * S n - (hi - lo) * S n := by ring
        linarith
    rcases hfail with hfail_m | hfail_p
    · linarith [hgood_any true]
    · linarith [hgood_any false]
  -- Step 2: Markov bound on each BadGrid j rc sgn using `C2 * SD_fn d0 r0 ≤ S n`
  have hBad_card : ∀ j ∈ Finset.range (K + 1), ∀ rc sgn : Bool,
      ((BadGrid j rc sgn).card : ℝ) ≤ (16 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / (d0 : ℝ)) * E := by
    intro j hj rc sgn
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hxj0 : 0 ≤ x j := by dsimp only [x]; positivity
    have hxj_le : x j ≤ h := by
      dsimp only [x]; rw [div_le_iff₀ hK_pos_real]
      have hjr : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
      nlinarith
    have hL2_pair := hPart1 0 (x j) true rc le_rfl hxj0 hxj_le
    have hL2 : ∑ n ∈ NS, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 ≤
        C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
      cases sgn
      · simpa only [Rval, Bool.false_eq_true, ↓reduceIte, sub_zero] using hL2_pair.2
      · simpa only [Rval, ↓reduceIte, sub_zero] using hL2_pair.1
    have hthr_pos : 0 < (C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 := by positivity
    have hmarkov : ((BadGrid j rc sgn).card : ℝ) *
          ((C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2) ≤
        C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
      calc ((BadGrid j rc sgn).card : ℝ) * ((C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2)
          = ∑ _n ∈ BadGrid j rc sgn, ((C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ BadGrid j rc sgn, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnNS : n ∈ NS := (Finset.mem_filter.mp hn).1
              have hgt : (ϑ / 4) * h * S n < |Rval h sgn n 0 (x j) true rc - x j * S n| :=
                (Finset.mem_filter.mp hn).2
              have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnNS).1
              have hnm := (Finset.mem_filter.mp hnNS).2
              have hn_pos : 0 < n := by omega
              have hn_even : Even n := by
                rcases h2d0 with ⟨k, hk⟩
                have hdm := Nat.div_add_mod n d0; rw [hnm] at hdm
                rcases even_iff_two_dvd.mp heven_r0 with ⟨m, hm⟩
                exact even_iff_two_dvd.mpr ⟨k * (n / d0) + m, by
                  calc n = d0 * (n / d0) + r0 := hdm.symm
                    _ = 2 * k * (n / d0) + 2 * m := by rw [hk, hm]
                    _ = 2 * (k * (n / d0) + m) := by ring⟩
              have hn_dvd : (d0 : ℤ) ∣ (n : ℤ) - (r0 : ℤ) := by
                haveI : NeZero d0 := ⟨hd0.ne'⟩
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                rw [← ZMod.natCast_mod n d0, hnm, sub_self]
              have hS_ge := C2_mul_SD_le_S h2d0 hd0 hn_even hn_pos hn_dvd
              have h1 : (C2 / 4) * ϑ * h * SD_fn d0 (r0 : ℤ) ≤ (ϑ / 4) * h * S n := by
                have hnn : 0 ≤ (ϑ / 4) * h := by positivity
                calc (C2 / 4) * ϑ * h * SD_fn d0 (r0 : ℤ)
                    = ((ϑ / 4) * h) * (C2 * SD_fn d0 (r0 : ℤ)) := by ring
                  _ ≤ ((ϑ / 4) * h) * S n := mul_le_mul_of_nonneg_left hS_ge hnn
                  _ = (ϑ / 4) * h * S n := by ring
              have h2 : (C2 / 4) * ϑ * h * SD_fn d0 (r0 : ℤ) ≤
                  |Rval h sgn n 0 (x j) true rc - x j * S n| := by linarith
              have h3 := pow_le_pow_left₀ (by positivity) h2 2
              rw [sq_abs] at h3
              linarith [show ((C2 / 4) * ϑ * h * SD_fn d0 (r0 : ℤ)) ^ 2 =
                (C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 by ring]
        _ ≤ ∑ n ∈ NS, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := hL2
    rw [← le_div_iff₀ hthr_pos] at hmarkov
    calc ((BadGrid j rc sgn).card : ℝ)
        ≤ C1 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E /
            ((C2 ^ 2 / 16) * ϑ ^ 2 * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2) := hmarkov
      _ = (16 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / (d0 : ℝ)) * E := by
          field_simp [hC2_pos.ne', hϑ0.ne', hh_pos.ne', hSD0_pos.ne', hd0R.ne']
  -- Step 3: Union bound over 4 * (K + 1) ≤ 40 / ϑ sets
  have hcard_union : (BigUnion.card : ℝ) ≤
      ∑ j ∈ Finset.range (K + 1),
        (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
         ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := by
    have hnat : BigUnion.card ≤ ∑ j ∈ Finset.range (K + 1),
        ((BadGrid j true true).card + (BadGrid j true false).card +
         (BadGrid j false true).card + (BadGrid j false false).card) := by
      calc BigUnion.card
          ≤ ∑ j ∈ Finset.range (K + 1),
              (((BadGrid j true true ∪ BadGrid j true false) ∪
                (BadGrid j false true ∪ BadGrid j false false)).card) := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (K + 1),
              ((BadGrid j true true).card + (BadGrid j true false).card +
               (BadGrid j false true).card + (BadGrid j false false).card) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := Finset.card_union_le (BadGrid j true true ∪ BadGrid j true false)
              (BadGrid j false true ∪ BadGrid j false false)
            have h2 := Finset.card_union_le (BadGrid j true true) (BadGrid j true false)
            have h3 := Finset.card_union_le (BadGrid j false true) (BadGrid j false false)
            omega
    exact_mod_cast hnat
  have hExc_card : (Exc.card : ℝ) ≤ (BigUnion.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hExc_sub
  calc (Exc.card : ℝ)
      ≤ (BigUnion.card : ℝ) := hExc_card
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
           ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := hcard_union
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (4 * ((16 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / (d0 : ℝ)) * E)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := hBad_card j hj true true
          have h2 := hBad_card j hj true false
          have h3 := hBad_card j hj false true
          have h4 := hBad_card j hj false false
          linarith
    _ = ((K + 1 : ℕ) : ℝ) * (4 * ((16 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / (d0 : ℝ)) * E)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (10 / ϑ) * (4 * ((16 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / (d0 : ℝ)) * E)) :=
          mul_le_mul_of_nonneg_right hK1_le (by positivity)
    _ = (640 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * (N / (d0 : ℝ)) * E := by ring

open Classical in
set_option maxHeartbeats 1600000 in
/-- Main theorem for `KcDeviationProgressionSmallPrimeGrh`, parameterized by `hGRH` and `hProgComp`. -/
theorem kc_deviation_progression_small_prime_grh_main
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2)
    (hProgComp :
      let w0 := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
        ∀ D : ℕ, 0 < D → (D : ℝ) ≤ (Real.log h) ^ A →
          (∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z → l ∣ D) →
        ∀ b : ℤ, Even b → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
          let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
            (fun n : ℕ => (D : ℤ) ∣ (n : ℤ) - b));
          let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
            ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
             (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
          let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
            (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
              (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t D)));
          let SD := (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b)), ((l : ℝ) / ((l : ℝ) - 1))) *
            (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b))), (1 - 1 / ((l : ℝ) - 1) ^ 2));
          (∑ n ∈ NS, ((∑ t ∈ TS, w0 t * w0 (n - t)) -
            (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w0 (n - t)))) ^ 2) ≤
            C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧
          (∑ n ∈ NS, ((∑ t ∈ TS, w0 t * w0 (n + t)) -
            (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w0 (n + t)))) ^ 2) ≤
            C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z)) :
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h → h ≤ Real.sqrt N →
      ∀ (d : ℕ) (a : ℤ), 1 ≤ d → (d : ℝ) ≤ (Real.log h) ^ A →
      let E := 1 / Real.log (2 + min (h / ((d : ℝ) * (Real.log (3 * N)) ^ 2)) (Real.log h))
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
        (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
      ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
        ((NS.filter (fun n : ℕ =>
          ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
            (let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
              ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
               (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))
             |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
             |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n))).card : ℝ) ≤
          C * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
  intro A hA
  obtain ⟨Ccomp, hCcomp_pos, hComp_main⟩ := hProgComp (A + 2) (by linarith)
  obtain ⟨Cgrh, hCgrh_pos, hGrh_main⟩ := grh_prog_wheel_l2 hGRH
  let m : ℕ := Nat.ceil A + 5
  have hm_ge6 : 6 ≤ m := by
    have : 1 ≤ Nat.ceil A := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : A ≤ ((Nat.ceil A : ℕ) : ℝ) := Nat.le_ceil A
      rw [h0, Nat.cast_zero] at hle; linarith)
    omega
  have hm_geA4 : A + 4 ≤ (m : ℝ) := by
    have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    dsimp [m]; push_cast; linarith
  let H0 : ℝ := max (Real.exp 64) ((Real.exp 1635 * (4 * (m : ℝ)) ^ m) ^ 2)
  have hH0_exp : Real.exp 64 ≤ H0 := le_max_left _ _
  have hH0_sq : (Real.exp 1635 * (4 * (m : ℝ)) ^ m) ^ 2 ≤ H0 := le_max_right _ _
  have hH0_big : Real.exp 1635 * (4 * (m : ℝ)) ^ m ≤ H0 := by
    have hge1 : (1 : ℝ) ≤ Real.exp 1635 * (4 * (m : ℝ)) ^ m := by
      have h1 : (1 : ℝ) ≤ Real.exp 1635 := Real.one_le_exp (by norm_num)
      have h2 : (1 : ℝ) ≤ (4 * (m : ℝ)) ^ m := one_le_pow₀ (by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        linarith)
      nlinarith
    nlinarith only [hH0_sq, hge1]
  have hH0_pos : 0 < H0 := lt_of_lt_of_le (Real.exp_pos 64) hH0_exp
  have hlogH0_ge64 : 64 ≤ Real.log H0 := by
    have := Real.log_le_log (Real.exp_pos 64) hH0_exp
    rwa [Real.log_exp] at this
  let C_smallH : ℝ := 2 * (Real.log H0) ^ A * Real.log (2 + Real.log H0)
  let C_smallM : ℝ := 3 * Real.log (2 + Real.exp 64)
  let C_L2 : ℝ := 3 * (25 * Real.exp 8 * Ccomp) + 3 * (16 * Cgrh) + 3 * (200000 * Real.exp 18 * 9)
  let C_main : ℝ := 640 * C_L2 / C2 ^ 2
  let C_tot : ℝ := max (max C_smallH C_smallM) C_main
  have hC2_pos : 0 < C2 := C2_pos
  have hC_smallH_pos : 0 < C_smallH := by
    dsimp [C_smallH]
    have h1 : 0 < (Real.log H0) ^ A := Real.rpow_pos_of_pos (by linarith) A
    have h2 : 0 < Real.log (2 + Real.log H0) := Real.log_pos (by linarith)
    positivity
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le hC_smallH_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro N h hN hh_lo hh_hi d a hd hd_le E NS ϑ hϑ0 hϑ1
  have hN0 : 0 < N := by linarith
  have hL_ge2 : 2 ≤ Real.log (3 * N) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 ≤ 3 * N := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hL_pos : 0 < Real.log (3 * N) := by linarith
  have hh_ge4 : 4 ≤ h := by nlinarith
  have hh0 : 0 < h := by linarith
  have hlogh_gt1 : 1 < Real.log h := by
    have he1 : Real.exp 1 < h := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let M : ℝ := min (h / ((d : ℝ) * (Real.log (3 * N)) ^ 2)) (Real.log h)
  have hM_pos : 0 < M := lt_min (by positivity) (by linarith)
  have hE_pos : 0 < E := div_pos one_pos (Real.log_pos (by linarith))
  have hθ3_ge1 : (1 : ℝ) ≤ 1 / ϑ ^ 3 := by
    rw [one_le_div (pow_pos hϑ0 3)]
    have h1 : ϑ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hϑ0.le hϑ1 3
    simpa using h1
  -- Case 1: `h < H0`
  by_cases hh_small : h < H0
  · have hNS_card : (NS.card : ℝ) ≤ 2 * N := by
      have hsub : NS ⊆ Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)) := Finset.filter_subset _ _
      have hc : NS.card ≤ Nat.floor (2 * N) := by
        calc NS.card ≤ (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).card := Finset.card_le_card hsub
          _ = Nat.floor (2 * N) + 1 - (Nat.floor N + 1) := Nat.card_Icc _ _
          _ ≤ Nat.floor (2 * N) := by omega
      exact (Nat.cast_le (α := ℝ).mpr hc).trans (Nat.floor_le (by linarith))
    have hd_bd : (d : ℝ) ≤ (Real.log H0) ^ A :=
      hd_le.trans (Real.rpow_le_rpow (by linarith) (Real.log_le_log hh0 hh_small.le) (by linarith))
    have hM_bd : M ≤ Real.log H0 := (min_le_right _ _).trans (Real.log_le_log hh0 hh_small.le)
    have hlog2M_bd : Real.log (2 + M) ≤ Real.log (2 + Real.log H0) :=
      Real.log_le_log (by linarith) (by linarith)
    have hC1 : C_smallH ≤ C_tot := le_trans (le_max_left _ _) (le_max_left _ _)
    have hlog2M_pos : 0 < Real.log (2 + M) := Real.log_pos (by linarith)
    have hmul : 2 * (d : ℝ) * Real.log (2 + M) ≤ C_smallH := by
      dsimp [C_smallH]
      have := mul_le_mul hd_bd hlog2M_bd hlog2M_pos.le (Real.rpow_nonneg (by linarith) A)
      linarith
    have hfin : 2 * N ≤ C_smallH * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
      have hE_eq : E = 1 / Real.log (2 + M) := rfl
      have h1 : 2 * N = (2 * (d : ℝ) * Real.log (2 + M)) * (N / (d : ℝ)) * E := by
        rw [hE_eq]; field_simp [hdR.ne', hlog2M_pos.ne']
      calc 2 * N = (2 * (d : ℝ) * Real.log (2 + M)) * (N / (d : ℝ)) * E := h1
        _ ≤ C_smallH * (N / (d : ℝ)) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity)) hE_pos.le
        _ = (C_smallH * (N / (d : ℝ)) * E) * 1 := by ring
        _ ≤ (C_smallH * (N / (d : ℝ)) * E) * (1 / ϑ ^ 3) :=
            mul_le_mul_of_nonneg_left hθ3_ge1 (by positivity)
        _ = C_smallH * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by ring
    refine ((Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hNS_card).trans
      (hfin.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) (by positivity)) hE_pos.le))
  · push_neg at hh_small
    -- `H0 ≤ h`
    have hh_exp64 : Real.exp 64 ≤ h := hH0_exp.trans hh_small
    have hlogh_ge64 : 64 ≤ Real.log h := by
      have := Real.log_le_log (Real.exp_pos 64) hh_exp64
      rwa [Real.log_exp] at this
    have hh16 : 16 ≤ h := by
      have : (16 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
      linarith
    have hN_ge_h2 : h ^ 2 ≤ N := by
      have := pow_le_pow_left₀ hh0.le hh_hi 2
      rwa [Real.sq_sqrt hN0.le] at this
    have hN_ge_16 : 16 ≤ N := by nlinarith only [hh16, hN_ge_h2]
    have hh_half : h ≤ N / 2 := by nlinarith only [hh16, hN_ge_h2]
    have hlogh_m : (Real.log h) ^ m ≤ (4 * (m : ℝ)) ^ m * h ^ (1 / 4 : ℝ) :=
      log_pow_le_rpow_quarter (by linarith) (by omega)
    have hlogh_A1 : (Real.log h) ^ (A + 1) ≤ (Real.log h) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4m_le_h34 : 8 * (4 * (m : ℝ)) ^ m ≤ h ^ (3 / 4 : ℝ) := by
      have hsq_le : (Real.exp 1635 * (4 * (m : ℝ)) ^ m) ^ 2 ≤ h := hH0_sq.trans hh_small
      have hroot : Real.exp 1635 * (4 * (m : ℝ)) ^ m ≤ Real.sqrt h := by
        rw [Real.le_sqrt (by positivity) hh0.le]; exact hsq_le
      have hsqrt_le : Real.sqrt h ≤ h ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have he8 : (8 : ℝ) ≤ Real.exp 1635 := by linarith [Real.add_one_le_exp (1635 : ℝ)]
      have hnn : 0 ≤ (4 * (m : ℝ)) ^ m := by positivity
      calc 8 * (4 * (m : ℝ)) ^ m ≤ Real.exp 1635 * (4 * (m : ℝ)) ^ m := mul_le_mul_of_nonneg_right he8 hnn
        _ ≤ Real.sqrt h := hroot
        _ ≤ h ^ (3 / 4 : ℝ) := hsqrt_le
    -- Case 2: `M < Real.exp 64`
    by_cases hM_small : M < Real.exp 64
    · have hdN : (d : ℝ) ≤ N := by
        have h1 : (d : ℝ) ≤ (Real.log h) ^ (A + 1) :=
          hd_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        have h2 : (d : ℝ) ≤ h := by
          have : (Real.log h) ^ m ≤ h := by
            calc (Real.log h) ^ m ≤ (4 * (m : ℝ)) ^ m * h ^ (1 / 4 : ℝ) := hlogh_m
              _ ≤ h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
                  have hnn : 0 ≤ h ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh0.le _
                  nlinarith only [h4m_le_h34, hnn, (show (0 : ℝ) ≤ (4 * (m : ℝ)) ^ m by positivity)]
              _ = h := by rw [← Real.rpow_add hh0]; norm_num
          linarith
        linarith [hh_half, hN0]
      have hNS_card := card_NS_le_three_div hN hd a hdN
      have hlog2M_le : Real.log (2 + M) ≤ Real.log (2 + Real.exp 64) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog2M_pos : 0 < Real.log (2 + M) := Real.log_pos (by linarith)
      have hC2 : C_smallM ≤ C_tot := le_trans (le_max_right _ _) (le_max_left _ _)
      have hCsmallM_nn : 0 ≤ C_smallM := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.exp_pos 64]))
      have hfin : 3 * (N / (d : ℝ)) ≤ C_smallM * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
        have hlog_ne : Real.log (2 + min (h / ((d : ℝ) * (Real.log (3 * N)) ^ 2)) (Real.log h)) ≠ 0 := hlog2M_pos.ne'
        have h1 : 3 * (N / (d : ℝ)) = (3 * Real.log (2 + M)) * (N / (d : ℝ)) * E := by
          dsimp [E, M]; field_simp [hlog_ne]
        calc 3 * (N / (d : ℝ)) = (3 * Real.log (2 + M)) * (N / (d : ℝ)) * E := h1
          _ ≤ C_smallM * (N / (d : ℝ)) * E := by
              dsimp [C_smallM]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hE_pos.le
          _ = (C_smallM * (N / (d : ℝ)) * E) * 1 := by ring
          _ ≤ (C_smallM * (N / (d : ℝ)) * E) * (1 / ϑ ^ 3) :=
              mul_le_mul_of_nonneg_left hθ3_ge1 (mul_nonneg (mul_nonneg hCsmallM_nn (by positivity)) hE_pos.le)
          _ = C_smallM * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by ring
      refine ((Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hNS_card).trans
        (hfin.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) (by positivity)) hE_pos.le))
    · push_neg at hM_small
      -- Case 3: `H0 ≤ h` and `Real.exp 64 ≤ M`
      by_cases hemp : NS = ∅
      · rw [hemp]; simp; positivity
      · obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        -- Canonical even modulus `d0 = lcm d 2`, `r0 = n0 % d0`
        let d0 : ℕ := Nat.lcm d 2
        let r0 : ℕ := n0 % d0
        have h2d0 : 2 ∣ d0 := Nat.dvd_lcm_right d 2
        have hd_d0 : d ∣ d0 := Nat.dvd_lcm_left d 2
        have hd0_pos : 0 < d0 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by norm_num))
        have hd_le_d0 : d ≤ d0 := Nat.le_of_dvd hd0_pos hd_d0
        have hd0_le_2d : d0 ≤ 2 * d :=
          Nat.le_of_dvd (by omega) (Nat.lcm_dvd (dvd_mul_left d 2) (dvd_mul_right 2 d))
        have hr0 : r0 < d0 := Nat.mod_lt n0 hd0_pos
        have heven_n0 : Even n0 := (Finset.mem_filter.mp hn0).2.1
        have hdvd_n0 : (d : ℤ) ∣ (n0 : ℤ) - a := (Finset.mem_filter.mp hn0).2.2
        have heven_r0 : Even r0 := by
          rcases h2d0 with ⟨k, hk⟩
          rcases even_iff_two_dvd.mp heven_n0 with ⟨t, ht⟩
          have hdm := Nat.div_add_mod n0 d0
          have h2r : 2 ∣ r0 := by
            have h1 : 2 ∣ d0 * (n0 / d0) := ⟨k * (n0 / d0), by rw [hk]; ring⟩
            have h2 : 2 ∣ d0 * (n0 / d0) + r0 := by rw [hdm]; exact ⟨t, ht⟩
            exact (Nat.dvd_add_right h1).mp h2
          exact even_iff_two_dvd.mpr h2r
        have hNS_eq : NS = (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0) := by
          ext n
          simp only [NS, Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          haveI : NeZero d0 := ⟨hd0_pos.ne'⟩
          constructor
          · rintro ⟨heven_n, hdvd_n⟩
            have h2diff : (2 : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := by
              rcases even_iff_two_dvd.mp heven_n with ⟨t1, ht1⟩
              rcases even_iff_two_dvd.mp heven_n0 with ⟨t2, ht2⟩
              exact ⟨(t1 : ℤ) - (t2 : ℤ), by push_cast [ht1, ht2]; ring⟩
            have hddiff : (d : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := by
              have : (n : ℤ) - (n0 : ℤ) = ((n : ℤ) - a) - ((n0 : ℤ) - a) := by ring
              rw [this]; exact dvd_sub hdvd_n hdvd_n0
            have hd0diff : (d0 : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := by
              have h2abs : 2 ∣ ((n : ℤ) - (n0 : ℤ)).natAbs := Int.ofNat_dvd_left.mp h2diff
              have hdabs : d ∣ ((n : ℤ) - (n0 : ℤ)).natAbs := Int.ofNat_dvd_left.mp hddiff
              exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd hdabs h2abs)
            have hz : (n : ZMod d0) = (n0 : ZMod d0) := by
              have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - (n0 : ℤ)) d0).mpr hd0diff
              push_cast at h0; exact sub_eq_zero.mp h0
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
          · intro hmod
            have hd0diff : (d0 : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
              rw [← ZMod.natCast_mod n d0, ← ZMod.natCast_mod n0 d0, hmod, sub_self]
            constructor
            · have h2diff : (2 : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := dvd_trans (by exact_mod_cast h2d0) hd0diff
              have h2n0 : (2 : ℤ) ∣ (n0 : ℤ) := by
                rcases even_iff_two_dvd.mp heven_n0 with ⟨t, ht⟩; exact ⟨(t : ℤ), by exact_mod_cast ht⟩
              have h2n : (2 : ℤ) ∣ (n : ℤ) := by
                have : (n : ℤ) = (n0 : ℤ) + ((n : ℤ) - (n0 : ℤ)) := by ring
                rw [this]; exact dvd_add h2n0 h2diff
              exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp h2n)
            · have hddiff : (d : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := dvd_trans (by exact_mod_cast hd_d0) hd0diff
              have : (n : ℤ) - a = ((n : ℤ) - (n0 : ℤ)) + ((n0 : ℤ) - a) := by ring
              rw [this]; exact dvd_add hddiff hdvd_n0
        -- Wheel parameter `z = ⌊(1/8) log (2 + M)⌋₊`, `Q = Q_lift d0 z`, `D = d0 * Q`
        let z : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.log (2 + M))
        let Q : ℕ := Q_lift d0 z
        let D : ℕ := d0 * Q
        have hlog2M_ge64 : 64 ≤ Real.log (2 + M) := by
          have := Real.log_le_log (Real.exp_pos 64) (by linarith : Real.exp 64 ≤ 2 + M)
          rwa [Real.log_exp] at this
        have hlog2M_pos : 0 < Real.log (2 + M) := by linarith
        have hz8 : 8 ≤ z := Nat.le_floor (by norm_num; linarith)
        have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
        have hQ_pos : 0 < Q := Q_lift_pos d0 z
        have hQ_cop : Nat.Coprime d0 Q := Q_lift_coprime d0 z
        have hQ_sq : Squarefree Q := Q_lift_squarefree d0 z
        have hQ_odd : ¬ 2 ∣ Q := fun h2Q => by
          have h1 : 2 ∣ Nat.gcd d0 Q := Nat.dvd_gcd h2d0 h2Q
          rw [hQ_cop.gcd_eq_one] at h1; omega
        have hD_pos : 0 < D := Nat.mul_pos hd0_pos hQ_pos
        have hd0R : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos
        have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
        have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        -- Key bounds on `Q`, `D`, `z`, and `E`
        have hQ_le_rpow : (Q : ℝ) ≤ (2 + M) ^ (1 / 4 : ℝ) := by
          have hQV : (Q : ℝ) ≤ (V z : ℝ) := by exact_mod_cast Q_lift_le_V d0 z
          have hV4 : (V z : ℝ) ≤ (4 : ℝ) ^ z := by exact_mod_cast primorial_le_four_pow z
          have hlog4 : Real.log 4 ≤ 2 := by
            have h1 : (4 : ℝ) ≤ Real.exp 2 := by
              have h2 := Real.add_one_le_exp (1 : ℝ)
              have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith only [h2, hsq]
            have := Real.log_le_log (by norm_num) h1
            rwa [Real.log_exp] at this
          have hz_le : (z : ℝ) ≤ (1 / 8 : ℝ) * Real.log (2 + M) := Nat.floor_le (by positivity)
          calc (Q : ℝ) ≤ (4 : ℝ) ^ z := hQV.trans hV4
            _ = Real.exp ((z : ℝ) * Real.log 4) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
            _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (2 + M) * 2) := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul hz_le hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
            _ = Real.exp (Real.log (2 + M) * (1 / 4 : ℝ)) := by ring_nf
            _ = (2 + M) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_def_of_pos (by linarith)]
        have hM_ge16 : 16 ≤ M := by
          have : (16 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
          linarith
        have hQ_le_M : (Q : ℝ) ≤ M := by
          have h1 : 2 + M ≤ M ^ (4 : ℕ) := by
            have hM2 : 16 ≤ M ^ 2 := by nlinarith only [hM_ge16]
            have hM4 : M ^ (4 : ℕ) = (M ^ 2) * (M ^ 2) := by ring
            nlinarith only [hM_ge16, hM2, hM4]
          have h2 : (2 + M) ^ (1 / 4 : ℝ) ≤ (M ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]) (by norm_num)
          rw [← Real.rpow_mul (by linarith)] at h2; norm_num at h2
          exact hQ_le_rpow.trans h2
        have hQ_le_logh : (Q : ℝ) ≤ Real.log h := hQ_le_M.trans (min_le_right _ _)
        have hD_le_loghA2 : (D : ℝ) ≤ (Real.log h) ^ (A + 2) := by
          have hd0_le : (d0 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hd0_le_2d
          calc (D : ℝ) = (d0 : ℝ) * (Q : ℝ) := by dsimp [D]; push_cast; ring
            _ ≤ (2 * (Real.log h) ^ A) * Real.log h :=
                mul_le_mul (by linarith) hQ_le_logh hQR.le (by positivity)
            _ ≤ ((Real.log h) * (Real.log h) ^ A) * Real.log h := by
                have hnn : 0 ≤ (Real.log h) ^ A * Real.log h := by positivity
                nlinarith only [hlogh_ge64, hnn]
            _ = (Real.log h) ^ (A + 2) := by
                rw [show A + 2 = A + 1 + 1 by ring, Real.rpow_add (by linarith), Real.rpow_add (by linarith),
                  Real.rpow_one]; ring
        have hD_le_h4 : (D : ℝ) ≤ h / 4 := by
          have h1 : (D : ℝ) ≤ (Real.log h) ^ m := by
            refine hD_le_loghA2.trans ?_
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          calc (D : ℝ) ≤ (4 * (m : ℝ)) ^ m * h ^ (1 / 4 : ℝ) := h1.trans hlogh_m
            _ ≤ (h ^ (3 / 4 : ℝ) / 8) * h ^ (1 / 4 : ℝ) := by
                have hnn : 0 ≤ h ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh0.le _
                have : (4 * (m : ℝ)) ^ m ≤ h ^ (3 / 4 : ℝ) / 8 := by linarith
                exact mul_le_mul_of_nonneg_right this hnn
            _ = h / 8 := by rw [div_mul_eq_mul_div, ← Real.rpow_add hh0]; norm_num
            _ ≤ h / 4 := by linarith
        have h1_div_z : 1 / (z : ℝ) ≤ 9 * E := by
          have hlt : (1 / 8 : ℝ) * Real.log (2 + M) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
          have hz9 : (z : ℝ) + 1 ≤ (9 / 8 : ℝ) * (z : ℝ) := by
            have : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz8
            linarith
          have hlog_le : Real.log (2 + M) ≤ 9 * (z : ℝ) := by linarith
          dsimp [E, M]
          rw [mul_one_div, div_le_div_iff₀ hzR hlog2M_pos]
          linarith
        have hd0Q_err : (d0 : ℝ) * (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h ≤ 16 * E := by
          have hML : M ≤ h / ((d : ℝ) * (Real.log (3 * N)) ^ 2) := min_le_left _ _
          have hdL2h : (d : ℝ) * (Real.log (3 * N)) ^ 2 / h ≤ 1 / M := by
            have h1 : M * ((d : ℝ) * (Real.log (3 * N)) ^ 2) ≤ h := (le_div_iff₀ (by positivity)).mp hML
            rw [div_le_div_iff₀ hh0 hM_pos]; linarith
          have hd0_le : (d0 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hd0_le_2d
          have hquot : (2 + M) ^ (1 / 4 : ℝ) / M ≤ 2 / (2 + M) ^ (1 / 4 : ℝ) := by
            have hpos_q : 0 < (2 + M) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
            rw [div_le_div_iff₀ hM_pos hpos_q, ← Real.rpow_add (by linarith)]
            norm_num
            have h1 : (2 + M) ^ (1 / 2 : ℝ) ≤ 2 * M := by
              have hsq : ((2 + M) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * M) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
                nlinarith only [hM_ge16]
              nlinarith only [hsq, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + M) (1 / 2 : ℝ), hM_pos]
            exact h1
          have hlog_rpow : Real.log (2 + M) ≤ 4 * (2 + M) ^ (1 / 4 : ℝ) :=
            KcDeviationSmallPrimeGrh.log_le_four_rpow_quarter (by linarith)
          have hinv_rpow : 1 / (2 + M) ^ (1 / 4 : ℝ) ≤ 4 * E := by
            dsimp [E, M]
            rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hlog2M_pos]
            linarith
          calc (d0 : ℝ) * (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h
              ≤ 2 * (Q : ℝ) * ((d : ℝ) * (Real.log (3 * N)) ^ 2 / h) := by
                have hnn : 0 ≤ (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h := by positivity
                calc (d0 : ℝ) * (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h
                    = (d0 : ℝ) * ((Q : ℝ) * (Real.log (3 * N)) ^ 2 / h) := by ring
                  _ ≤ (2 * (d : ℝ)) * ((Q : ℝ) * (Real.log (3 * N)) ^ 2 / h) :=
                      mul_le_mul_of_nonneg_right hd0_le hnn
                  _ = 2 * (Q : ℝ) * ((d : ℝ) * (Real.log (3 * N)) ^ 2 / h) := by ring
            _ ≤ 2 * (2 + M) ^ (1 / 4 : ℝ) * (1 / M) := by
                have := mul_le_mul hQ_le_rpow hdL2h (by positivity) (Real.rpow_nonneg (by linarith) _)
                linarith
            _ = 2 * ((2 + M) ^ (1 / 4 : ℝ) / M) := by ring
            _ ≤ 2 * (2 / (2 + M) ^ (1 / 4 : ℝ)) := by linarith
            _ = 4 * (1 / (2 + M) ^ (1 / 4 : ℝ)) := by ring
            _ ≤ 4 * (4 * E) := by linarith
            _ = 16 * E := by ring
        -- Check `hN_large` for Piece 3 (`sum_NS_S_sub_SD_sq_le`)
        have hN_large : Real.exp 1629 * (2 * N) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 *
            (d0 : ℝ) * (z : ℝ) ^ 2 ≤ N := by
          have hlogN_ge64 : 64 ≤ Real.log N := by
            have h1 : h ≤ N := by linarith [hh_half, hN0]
            exact hlogh_ge64.trans (Real.log_le_log hh0 h1)
          have hlog2N_le : 1 + Real.log (2 * N) ≤ 2 * Real.log N := by
            rw [Real.log_mul (by norm_num) hN0.ne']
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hz_le_logN : (z : ℝ) ≤ Real.log N := by
            have h1 : (z : ℝ) ≤ (1 / 8 : ℝ) * Real.log (2 + M) := Nat.floor_le (by positivity)
            have h2 : Real.log (2 + M) ≤ 2 * M := by
              linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + M), hM_ge16]
            have h3 : M ≤ Real.log h := min_le_right _ _
            have h4 : Real.log h ≤ Real.log N := Real.log_le_log hh0 (by linarith [hh_half, hN0])
            linarith
          have hd0_le_2logA : (d0 : ℝ) ≤ 2 * (Real.log N) ^ A := by
            have h1 : (d0 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hd0_le_2d
            have h2 : (Real.log h) ^ A ≤ (Real.log N) ^ A :=
              Real.rpow_le_rpow (by linarith) (Real.log_le_log hh0 (by linarith [hh_half, hN0])) (by linarith)
            linarith
          have h2pow : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h2Npow : (2 * N) ^ (1 / 10 : ℝ) ≤ 2 * N ^ (1 / 10 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hN0.le]
            exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hN0.le _)
          have hlogN_m : (Real.log N) ^ (A + 4) ≤ (4 * (m : ℝ)) ^ m * N ^ (1 / 4 : ℝ) := by
            have h1 : (Real.log N) ^ (A + 4) ≤ (Real.log N) ^ m := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm_geA4
            exact h1.trans (log_pow_le_rpow_quarter (by linarith) (by omega))
          have hN720 : N ^ (1 / 10 : ℝ) * N ^ (1 / 4 : ℝ) ≤ Real.sqrt N := by
            rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h16e : 16 * Real.exp 1629 ≤ Real.exp 1635 := by
            have h1 : (16 : ℝ) ≤ Real.exp 6 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have h3 : (2 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 6
              rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
            calc 16 * Real.exp 1629 ≤ Real.exp 6 * Real.exp 1629 :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = Real.exp 1635 := by rw [← Real.exp_add]; norm_num
          have hbig_le_sqN : Real.exp 1635 * (4 * (m : ℝ)) ^ m ≤ Real.sqrt N :=
            (hH0_big.trans hh_small).trans hh_hi
          calc Real.exp 1629 * (2 * N) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 * (d0 : ℝ) * (z : ℝ) ^ 2
              ≤ Real.exp 1629 * (2 * N ^ (1 / 10 : ℝ)) * (2 * Real.log N) ^ 2 *
                  (2 * (Real.log N) ^ A) * (Real.log N) ^ 2 := by
                have hsq1 : (1 + Real.log (2 * N)) ^ 2 ≤ (2 * Real.log N) ^ 2 :=
                  pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * N)]) hlog2N_le 2
                have hsq2 : (z : ℝ) ^ 2 ≤ (Real.log N) ^ 2 := pow_le_pow_left₀ hzR.le hz_le_logN 2
                gcongr
            _ = (16 * Real.exp 1629) * N ^ (1 / 10 : ℝ) * (Real.log N) ^ (A + 4) := by
                have hpow_add : (Real.log N) ^ (A + 4) = (Real.log N) ^ A * (Real.log N) ^ (4 : ℕ) := by
                  rw [Real.rpow_add (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                rw [hpow_add]; ring
            _ ≤ Real.exp 1635 * N ^ (1 / 10 : ℝ) * ((4 * (m : ℝ)) ^ m * N ^ (1 / 4 : ℝ)) := by gcongr
            _ = (Real.exp 1635 * (4 * (m : ℝ)) ^ m) * (N ^ (1 / 10 : ℝ) * N ^ (1 / 4 : ℝ)) := by ring
            _ ≤ Real.sqrt N * Real.sqrt N :=
                mul_le_mul hbig_le_sqN hN720 (by positivity) (Real.sqrt_nonneg N)
            _ = N := Real.mul_self_sqrt hN0.le
        -- Establish Progression Part (i) on `NS0 := {n ∈ Icc (⌊N⌋₊+1) ⌊2N⌋₊ | n % d0 = r0}`
        let NS0 := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0)
        have hPart1 :
            ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
              let TS := intSet h lo hi lc rc
              (∑ n ∈ NS0, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤
                C_L2 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E ∧
              (∑ n ∈ NS0, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤
                C_L2 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
          intro lo hi lc rc hlo hlohi hhi TS
          let TS' := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
            ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
             (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t D)
          -- Piece 1: sum `hComp_main` over `b ∈ B_set = {b < D | b % d0 = r0}`
          let B_set := (Finset.range D).filter (fun b => b % d0 = r0)
          have hpiece1_sgn : ∀ sgn : Bool,
              (∑ n ∈ NS0, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2) ≤
              25 * Real.exp 8 * Ccomp * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
            intro sgn
            have hfiber : ∀ f : ℕ → ℝ, ∑ n ∈ NS0, f n =
                ∑ b ∈ B_set, ∑ n ∈ NS0.filter (fun n => n % D = b), f n := by
              intro f
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % D) (t := B_set)]
              intro n hn
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hD_pos), ?_⟩
              rw [Nat.mod_mod_of_dvd n (dvd_mul_right d0 Q)]
              exact (Finset.mem_filter.mp hn).2
            have hper_b : ∀ b ∈ B_set,
                (∑ n ∈ NS0.filter (fun n => n % D = b),
                  ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                    (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2) ≤
                Ccomp * (N / (D : ℝ)) * h ^ 2 * (SD_fn D (b : ℤ)) ^ 2 *
                  ((D.totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ)) := by
              intro b hb
              rcases Finset.mem_filter.mp hb with ⟨hbr, hbm⟩
              rw [Finset.mem_range] at hbr
              have hb_even : Even (b : ℤ) := by
                rcases h2d0 with ⟨k, hk⟩
                have hdm := Nat.div_add_mod b d0; rw [hbm] at hdm
                rcases even_iff_two_dvd.mp heven_r0 with ⟨t, ht⟩
                exact ⟨(k * (b / d0) + t : ℕ), by
                  have hnat : b = (k * (b / d0) + t) + (k * (b / d0) + t) := by
                    calc b = d0 * (b / d0) + r0 := hdm.symm
                      _ = 2 * k * (b / d0) + 2 * t := by rw [hk, ht]
                      _ = (k * (b / d0) + t) + (k * (b / d0) + t) := by ring
                  exact_mod_cast hnat⟩
              have hfil_eq : NS0.filter (fun n => n % D = b) =
                  (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
                    (fun n : ℕ => (D : ℤ) ∣ (n : ℤ) - (b : ℤ)) := by
                ext n
                simp only [NS0, Finset.mem_filter]
                haveI : NeZero D := ⟨hD_pos.ne'⟩
                have hmod_iff : n % D = b ↔ (D : ℤ) ∣ (n : ℤ) - (b : ℤ) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                  constructor
                  · intro h; rw [← ZMod.natCast_mod n D, h, sub_self]
                  · intro h
                    have hz : (n : ZMod D) = (b : ZMod D) := sub_eq_zero.mp h
                    have hv := congrArg ZMod.val hz
                    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hbr] at hv
                constructor
                · rintro ⟨⟨hnI, _⟩, hnb⟩; exact ⟨hnI, hmod_iff.mp hnb⟩
                · rintro ⟨hnI, hdvd⟩
                  have hnb := hmod_iff.mpr hdvd
                  refine ⟨⟨hnI, ?_⟩, hnb⟩
                  rw [← hbm, ← hnb, Nat.mod_mod_of_dvd n (dvd_mul_right d0 Q)]
              have happ := hComp_main N h (z : ℝ) hh16 hh_half (by exact_mod_cast (show 2 ≤ z by omega))
                D hD_pos hD_le_loghA2 (fun l hl hle => prime_dvd_mul_Q_lift hl (by exact_mod_cast hle))
                (b : ℤ) hb_even lo hi lc rc hlo hlohi hhi
              rw [hfil_eq]
              cases sgn
              · simpa only [Bool.false_eq_true, ↓reduceIte, TS, TS', intSet, w, SD_fn] using happ.2
              · simpa only [↓reduceIte, TS, TS', intSet, w, SD_fn] using happ.1
            have herr_bd : (D.totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ) ≤ 25 * E := by
              have hphi : (D.totient : ℝ) ≤ (d0 : ℝ) * (Q : ℝ) := by
                have := Nat.totient_le D; dsimp [D] at this ⊢; exact_mod_cast this
              have hlogN_le : Real.log N ≤ Real.log (3 * N) := Real.log_le_log hN0 (by linarith)
              have hlogh_le : Real.log h ≤ Real.log (3 * N) := Real.log_le_log hh0 (by linarith [hh_half, hN0])
              have h1 : (D.totient : ℝ) * Real.log N * Real.log h / h ≤
                  (d0 : ℝ) * (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h := by
                have hlog_prod : Real.log N * Real.log h ≤ (Real.log (3 * N)) ^ 2 := by
                  rw [sq]; exact mul_le_mul hlogN_le hlogh_le (Real.log_nonneg (by linarith)) hL_pos.le
                have hnum : (D.totient : ℝ) * (Real.log N * Real.log h) ≤
                    ((d0 : ℝ) * (Q : ℝ)) * (Real.log (3 * N)) ^ 2 :=
                  mul_le_mul hphi hlog_prod
                    (mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))
                    (by positivity)
                have hdiv := div_le_div_of_nonneg_right hnum hh0.le
                simpa only [mul_assoc] using hdiv
              linarith [hd0Q_err, h1_div_z]
            rw [hfiber]
            calc _ ≤ ∑ b ∈ B_set, Ccomp * (N / (D : ℝ)) * h ^ 2 * (SD_fn D (b : ℤ)) ^ 2 *
                      ((D.totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ)) :=
                    Finset.sum_le_sum hper_b
              _ = Ccomp * (N / (D : ℝ)) * h ^ 2 *
                    ((D.totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ)) *
                    (∑ b ∈ B_set, (SD_fn D (b : ℤ)) ^ 2) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ Ccomp * (N / (D : ℝ)) * h ^ 2 * (25 * E) *
                    (Real.exp 8 * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2) := by
                    have hsum_sq := sum_SD_sq_over_lift hd0_pos hQ_pos hQ_cop hQ_sq hQ_odd hr0
                    have hnn_sum : 0 ≤ ∑ b ∈ B_set, (SD_fn D (b : ℤ)) ^ 2 :=
                      Finset.sum_nonneg fun _ _ => sq_nonneg _
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_left herr_bd (by positivity))
                      hsum_sq hnn_sum (by positivity)
              _ = 25 * Real.exp 8 * Ccomp * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
                    have hD_cast : (D : ℝ) = (d0 : ℝ) * (Q : ℝ) := by dsimp [D]; push_cast; ring
                    rw [hD_cast]; field_simp [hd0R.ne', hQR.ne']
          -- Piece 2: `grh_prog_wheel_l2`
          have hGrh_app := hGrh_main N h hN hh16 hh_hi d0 Q r0 h2d0 hd0_pos hQ_pos hQ_cop hQ_sq hr0 heven_r0
            (by simpa [D] using hD_le_h4) lo hi lc rc hlo hlohi hhi
          have hpiece2_sgn : ∀ sgn : Bool,
              (∑ n ∈ NS0, (((D : ℝ) / (D.totient : ℝ)) *
                (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2) ≤
              16 * Cgrh * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
            intro sgn
            have hraw : (∑ n ∈ NS0, (((D : ℝ) / (D.totient : ℝ)) *
                  (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2) ≤
                Cgrh * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * (Real.log (3 * N)) ^ 2 := by
              cases sgn
              · simpa only [Bool.false_eq_true, ↓reduceIte, NS0, TS', D] using hGrh_app.2
              · simpa only [↓reduceIte, NS0, TS', D] using hGrh_app.1
            calc _ ≤ Cgrh * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * (Real.log (3 * N)) ^ 2 := hraw
              _ = Cgrh * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 *
                    ((d0 : ℝ) * (Q : ℝ) * (Real.log (3 * N)) ^ 2 / h) := by
                  field_simp [hd0R.ne', hh0.ne']
              _ ≤ Cgrh * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * (16 * E) :=
                  mul_le_mul_of_nonneg_left hd0Q_err (by positivity)
              _ = 16 * Cgrh * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by ring
          -- Piece 3: `sum_NS_S_sub_SD_sq_le`
          have hpiece3 : ∑ n ∈ NS0, ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) ^ 2 ≤
              200000 * Real.exp 18 * 9 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
            have hsing := sum_NS_S_sub_SD_sq_le hN_ge_16 hz8 h2d0 hd0_pos hr0 heven_r0 hN_large
            have heq : ∑ n ∈ NS0, ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) ^ 2 =
                (hi - lo) ^ 2 * ∑ n ∈ NS0, (S n - SD_fn D (n : ℤ)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            have hlen_sq : (hi - lo) ^ 2 ≤ h ^ 2 := by nlinarith only [hlo, hlohi, hhi]
            have hz2_le : 1 / (z : ℝ) ^ 2 ≤ 9 * E := by
              have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
              have h1 : 1 / (z : ℝ) ^ 2 ≤ 1 / (z : ℝ) := by
                rw [div_le_div_iff₀ (pow_pos hzR 2) hzR]; nlinarith only [hz_ge1]
              exact h1.trans h1_div_z
            rw [heq]
            calc (hi - lo) ^ 2 * ∑ n ∈ NS0, (S n - SD_fn D (n : ℤ)) ^ 2
                ≤ h ^ 2 * (200000 * Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2) :=
                  mul_le_mul hlen_sq hsing (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg h)
              _ = 200000 * Real.exp 18 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * (1 / (z : ℝ) ^ 2) := by ring
              _ ≤ 200000 * Real.exp 18 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * (9 * E) :=
                  mul_le_mul_of_nonneg_left hz2_le (by positivity)
              _ = 200000 * Real.exp 18 * 9 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by ring
          -- Combine Pieces 1 + 2 + 3
          have hcomb : ∀ sgn : Bool,
              (∑ n ∈ NS0, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2) ≤
                C_L2 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by
            intro sgn
            have hpt : ∀ n ∈ NS0,
                ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2 ≤
                3 * ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                  (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2 +
                3 * (((D : ℝ) / (D.totient : ℝ)) *
                  (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2 +
                3 * ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) ^ 2 := by
              intro n _
              have hid : (∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n =
                  ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                    (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) +
                  (((D : ℝ) / (D.totient : ℝ)) *
                    (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) +
                  ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) := by ring
              rw [hid]; exact sq_add_add_le_three _ _ _
            calc _ ≤ ∑ n ∈ NS0, (3 * ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                      (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2 +
                    3 * (((D : ℝ) / (D.totient : ℝ)) *
                      (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2 +
                    3 * ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) ^ 2) := Finset.sum_le_sum hpt
              _ = 3 * (∑ n ∈ NS0, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
                      (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2) +
                  3 * (∑ n ∈ NS0, (((D : ℝ) / (D.totient : ℝ)) *
                      (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2) +
                  3 * (∑ n ∈ NS0, ((hi - lo) * SD_fn D (n : ℤ) - (hi - lo) * S n) ^ 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ 3 * (25 * Real.exp 8 * Ccomp * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E) +
                  3 * (16 * Cgrh * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E) +
                  3 * (200000 * Real.exp 18 * 9 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E) := by
                    exact add_le_add (add_le_add
                      (mul_le_mul_of_nonneg_left (hpiece1_sgn sgn) (by norm_num))
                      (mul_le_mul_of_nonneg_left (hpiece2_sgn sgn) (by norm_num)))
                      (mul_le_mul_of_nonneg_left hpiece3 (by norm_num))
              _ = C_L2 * (N / (d0 : ℝ)) * h ^ 2 * (SD_fn d0 (r0 : ℤ)) ^ 2 * E := by dsimp [C_L2]; ring
          exact ⟨by simpa using hcomb true, by simpa using hcomb false⟩
        -- Deduce Part (ii) via uniform grid chaining + Markov, then `N / d0 ≤ N / d` and `C_main ≤ C_tot`!
        have hCL2_pos : 0 < C_L2 := by dsimp [C_L2]; positivity
        have hP2 := part_ii_from_part_i_prog hCL2_pos hN hh_lo hh_hi h2d0 hd0_pos hr0 heven_r0 hE_pos.le hPart1 ϑ hϑ0 hϑ1
        have hd_div : N / (d0 : ℝ) ≤ N / (d : ℝ) :=
          div_le_div_of_nonneg_left hN0.le hdR (by exact_mod_cast hd_le_d0)
        have hC_le : C_main ≤ C_tot := le_max_right _ _
        have hP2_le : ((NS0.filter (fun n : ℕ =>
            ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
              (let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
                ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                 (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))
               |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
               |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n))).card : ℝ) ≤
            C_main * (1 / ϑ ^ 3) * (N / (d0 : ℝ)) * E := by
          have hset_eq : NS0.filter (fun n : ℕ =>
              ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
                (let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
                  ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                   (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))
                 |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
                 |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)) =
            NS0.filter (fun n : ℕ =>
              ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
                (let TS := intSet h lo hi lc rc
                 |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
                 |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)) := by
            ext n
            simp only [Finset.mem_filter]
            refine and_congr_right fun _ => exists_congr fun lo => exists_congr fun hi =>
              exists_congr fun lc => exists_congr fun rc =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hTS_eq : (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
                ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                 (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) = intSet h lo hi lc rc := by
              ext t; simp only [intSet, Finset.mem_filter]
            rw [hTS_eq]
          rw [hset_eq]; exact hP2
        rw [hNS_eq]
        calc _ ≤ C_main * (1 / ϑ ^ 3) * (N / (d0 : ℝ)) * E := hP2_le
          _ ≤ C_tot * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
                have h1 : C_main * (1 / ϑ ^ 3) * (N / (d0 : ℝ)) * E ≤
                    C_main * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by gcongr
                have h2 : C_main * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E ≤
                    C_tot * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by gcongr
                exact h1.trans h2

end

end KcProgGrh

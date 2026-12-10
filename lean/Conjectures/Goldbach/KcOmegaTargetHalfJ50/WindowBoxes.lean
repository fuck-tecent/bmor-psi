import Conjectures.Goldbach.KcOmegaTargetHalfJ50.Bands
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronBox

namespace KcOmegaHalfJ50.WindowBoxes
open Finset Filter KcOmegaHalfJ50 GoldbachPowers113.PerronBoundary
open scoped Classical
noncomputable section

def Ucut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (3 / 50 : ℝ)⌋₊
def Vcut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊

/-! ### 1. General-window Perron box height lemma (no `Main` dependency) -/

private lemma log_subpower_local {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, K * (1 + Real.log L) ≤ L ^ a := by
  have h1 := (isLittleO_log_rpow_atTop ha).bound (show 0 < 1 / (2 * max |K| 1) by positivity)
  have h2 := (tendsto_rpow_atTop ha).eventually_ge_atTop (2 * max |K| 1)
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L hl hr hL1
  have hLpos : 0 < L := by linarith
  change ‖Real.log L‖ ≤ (1 / (2 * max |K| 1)) * ‖L ^ a‖ at hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
    Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le a)] at hl
  have hM : 0 < max |K| 1 := by positivity
  have hKM : K ≤ max |K| 1 := (le_abs_self K).trans (le_max_left _ _)
  have h1' : max |K| 1 ≤ L ^ a / 2 := by linarith
  have h2' : max |K| 1 * Real.log L ≤ L ^ a / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hl hM.le
    have heq : max |K| 1 * (1 / (2 * max |K| 1) * L ^ a) = L ^ a / 2 := by field_simp
    linarith
  have hlog0 : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL1]
  calc K * (1 + Real.log L) ≤ max |K| 1 * (1 + Real.log L) :=
         mul_le_mul_of_nonneg_right hKM hlog0
       _ = max |K| 1 + max |K| 1 * Real.log L := by ring
       _ ≤ L ^ a / 2 + L ^ a / 2 := add_le_add h1' h2'
       _ = L ^ a := by ring

private lemma tau_budget_local : ∀ᶠ N : ℕ in atTop,
    (∑ y ∈ Icc 1 N, (y.divisors.card : ℝ) ^ 2) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨K, hK, n0, h⟩ := KcMaj.tau_bound
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (n0 + 4), hl.eventually_ge_atTop (16 * K)] with N hN hL
  let X := N + n0 + 4
  let L := Real.log (N : ℝ)
  have hx : (X : ℝ) ≤ 2 * N := by exact_mod_cast (show X ≤ 2 * N by dsimp [X]; omega)
  have hp : 0 < (X : ℝ) := by dsimp [X]; positivity
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have he : Real.log X ≤ 2 * L := calc
    _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hp (hx.trans (by nlinarith only [hn, sq_nonneg ((N : ℝ) - 2)]))
    _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hxl : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  change 16 * K ≤ L at hL
  apply (h N).trans
  change K * X * Real.log X ^ 3 ≤ N * L ^ 4
  calc _ ≤ K * (2 * N) * (2 * L) ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left hx hK.le)
          (pow_le_pow_left₀ hxl he 3) (pow_nonneg hxl _) (by positivity)
       _ = (16 * K) * (N * L ^ 3) := by ring
       _ ≤ L * (N * L ^ 3) := mul_le_mul_of_nonneg_right hL (by dsimp [L]; positivity)
       _ = _ := by ring

private def edgeWidthLocal (N : ℕ) (d : ℝ) : ℕ := ⌈(N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 * d + 20))⌉₊

private lemma width_budget_local (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    let X := (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 * d + 20))
    1 ≤ X ∧ X ≤ edgeWidthLocal N d ∧ (edgeWidthLocal N d : ℝ) ≤ 2 * X := by
  have hf := (isLittleO_log_rpow_rpow_atTop (2 * d + 20) (by norm_num : (0 : ℝ) < 1)).bound zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop (2 : ℕ)] with N hn hN
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  change ‖L ^ (2 * d + 20)‖ ≤ 1 * ‖(N : ℝ) ^ (1 : ℝ)‖ at hn
  rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hn
  let X := (N : ℝ) * L ^ (-(2 * d + 20))
  have hX : 1 ≤ X := by
    dsimp [X]; rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hL _)).mpr hn
  exact ⟨hX, Nat.le_ceil X, (Nat.ceil_lt_add_one (by linarith : 0 ≤ X)).le.trans (by linarith)⟩

private lemma error_budget_local {N L d H S P A D : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hH : 1 ≤ N * L ^ (-(2 * d + 20))) (hlo : N * L ^ (-(2 * d + 20)) ≤ H)
    (hhi : H ≤ 2 * (N * L ^ (-(2 * d + 20)))) (hS : 0 ≤ S) (hS' : S ≤ N * L ^ 4)
    (_hP : 0 ≤ P) (hP' : P ≤ 4 * N) (_hA : 0 ≤ A) (hA' : A ≤ L)
    (hD : 0 ≤ D) (hD' : D ≤ L ^ d) :
    D * (A * Real.sqrt ((4 * H + 2) * S) + P * (4 * N / (L ^ (3 * d + 28) * H))) ≤
      32 * N * L ^ (-7 : ℝ) := by
  have hp : 0 < L := by linarith
  have hpH : 0 < H := by linarith
  have hpwr (s t : ℝ) := Real.rpow_add hp s t
  have hnear : Real.sqrt ((4 * H + 2) * S) ≤ 4 * N * L ^ (-d - 8) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul (by linarith only [hH, hhi] : 4 * H + 2 ≤ 10 * (N * L ^ (-(2 * d + 20))))
      hS' hS (by positivity)
    apply h.trans
    have e : L ^ (-(2 * d + 20)) * (L ^ 4) = (L ^ (-d - 8)) ^ 2 := by
      rw [← Real.rpow_natCast L 4, ← hpwr, ← Real.rpow_natCast (L ^ (-d - 8)) 2, ← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    calc _ = 10 * N ^ 2 * (L ^ (-(2 * d + 20)) * L ^ 4) := by ring
         _ ≤ _ := by rw [e]; nlinarith only [mul_nonneg (sq_nonneg N) (sq_nonneg (L ^ (-d - 8)))]
  have hfar : 4 * N / (L ^ (3 * d + 28) * H) ≤ 4 * L ^ (-d - 8) := by
    apply (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hpH)).mpr
    calc 4 * N = 4 * L ^ (-d - 8) * (L ^ (3 * d + 28) * (N * L ^ (-(2 * d + 20)))) := by
          have e : L ^ (-d - 8) * L ^ (3 * d + 28) * L ^ (-(2 * d + 20)) = 1 := by
            rw [← hpwr, ← hpwr, show -d - 8 + (3 * d + 28) + -(2 * d + 20) = 0 by ring, Real.rpow_zero]
          linear_combination -4 * N * e
         _ ≤ _ := by gcongr
  have hinner := add_le_add (mul_le_mul hA' hnear (Real.sqrt_nonneg _) hp.le)
    (mul_le_mul hP' hfar (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left hinner hD).trans
  apply (mul_le_mul_of_nonneg_right hD' (by positivity)).trans
  have e : L ^ d * L ^ (-d - 8) = L ^ (-8 : ℝ) := by rw [← hpwr]; congr 1; ring
  have e' : L * L ^ (-8 : ℝ) = L ^ (-7 : ℝ) := by
    nth_rw 1 [← Real.rpow_one L]; rw [← hpwr]; norm_num
  have e'' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-8 : ℝ) ≤ -7)
  calc _ = 4 * N * (L * (L ^ d * L ^ (-d - 8))) + 16 * N * (L ^ d * L ^ (-d - 8)) := by ring
       _ ≤ _ := by rw [e, e']; nlinarith only [mul_le_mul_of_nonneg_left e'' hN, mul_nonneg hN (Real.rpow_nonneg hp.le (-7))]

theorem box_with_height_window {η εp d : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hεp : 0 < εp) (hεp1 : εp ≤ 1) (hd : 0 ≤ d) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N : ℝ)
    ∀ (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ m ∈ s, 1 ≤ m) → (∀ n ∈ r, 1 ≤ n) → (∀ m ∈ s, ∀ n ∈ r, m * n ≤ N) →
    ((s.card : ℝ) * r.card ≤ 4 * (N : ℝ)) →
    (∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ L ^ d) →
    (∀ t : ℝ, |t| ≤ L ^ (3 * d + 28) →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n *
          ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B) →
    ‖∑ m ∈ s, ∑ n ∈ r, (if loWin N η ≤ m * n ∧ m * n ≤ hiWin N η then f m n else 0)‖ ≤
      L ^ εp * B + 32 * (N : ℝ) * L ^ (-7 : ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let G := 3 * d + 28
  have hG : 0 < G := by dsimp [G]; linarith
  let K := Real.log (2 / η) + 3 + 2 * G
  filter_upwards [tau_budget_local, width_budget_local d,
    hl.eventually (log_subpower_local hεp K), hl.eventually_ge_atTop 1,
    eventually_ge_atTop (⌈4 / η⌉₊ + 10)] with N hτ hH hK hL hN
  intro L s r f B hB hs hr hprod hcard hsup hmode
  have hlp : 0 < L := by change 1 ≤ L at hL; linarith
  have hN4 : 4 / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 / η⌉₊ ≤ N by omega))
  have hηN : 4 ≤ η * (N : ℝ) := by have := (div_le_iff₀ hη0).mp hN4; linarith
  have hlo1 : 1 ≤ loWin N η := by
    unfold loWin; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hlo_ge : η * (N : ℝ) ≤ (loWin N η : ℝ) := Nat.le_ceil _
  have hlo_ub : (loWin N η : ℝ) ≤ η * (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hhi_lb : (1 - η) * (N : ℝ) - 1 ≤ (hiWin N η : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - η) * (N : ℝ)); unfold hiWin; linarith
  have hhi_ub : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
  have hord : loWin N η ≤ hiWin N η := by
    have : (loWin N η : ℝ) ≤ (hiWin N η : ℝ) := by nlinarith
    exact_mod_cast this
  have hhiN : hiWin N η ≤ N := by
    have : (hiWin N η : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  let H := edgeWidthLocal N d
  let T := L ^ G
  let α := (loWin N η : ℝ) - 1 / 2
  let β := ((hiWin N η + 1 : ℕ) : ℝ) - 1 / 2
  let A := Real.log (β / α) + 2 * Real.log T + 3
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lo : (η / 2) * (N : ℝ) ≤ α := by dsimp [α]; linarith
  have hβ_hi : β ≤ (N : ℝ) := by dsimp [β]; push_cast; linarith
  have hαβ : α ≤ β := by
    dsimp [α, β]; push_cast
    have : (loWin N η : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast hord
    linarith
  have hrat : β / α ≤ 2 / η := by
    rw [div_le_div_iff₀ hα_pos hη0]
    nlinarith
  have hlog_ba : Real.log (β / α) ≤ Real.log (2 / η) :=
    Real.log_le_log (div_pos (hα_pos.trans_le hαβ) hα_pos) hrat
  have hlog_ba_nn : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hαβ)
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog_2η_nn : 0 ≤ Real.log (2 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  have hA0 : 0 ≤ A := by
    dsimp [A]; rw [Real.log_rpow hlp]; nlinarith [mul_nonneg hG.le hlL]
  have hA1 : A ≤ L ^ εp := by
    have hs' : A ≤ K * (1 + Real.log L) := by
      dsimp [A, K]; rw [Real.log_rpow hlp]
      nlinarith [hlog_ba, hG, hlL, mul_nonneg hlog_2η_nn hlL]
    exact hs'.trans hK
  have hAL : A ≤ L := hA1.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := L) hL hεp1)
  have hHH : (1 : ℝ) ≤ H := hH.1.trans hH.2.1
  have hp := perron_box (u := loWin N η) (v := hiWin N η) (H := H) s r f T B (L ^ d)
    hlo1 hord hhiN (by exact_mod_cast hHH) (Real.one_le_rpow hL hG.le) (by positivity) hs hr hprod hmode hsup
  apply hp.trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hA1] : A - 1 ≤ L ^ εp) hB)
    (error_budget_local (Nat.cast_nonneg N) hL hH.1 hH.2.1 hH.2.2 (sum_nonneg fun _ _ => sq_nonneg _) hτ
      (by positivity) hcard hA0 hAL (by positivity) le_rfl)

/-! ### 2. General-window fine dyadic cover (no `Main` dependency) -/

abbrev Axis := ℕ × ℕ
abbrev Box := Axis × Axis

def tickCount (η : ℝ) : ℕ := ⌈8 / η⌉₊
def widx (T n : ℕ) : Axis := (Nat.log 2 n, T * n / 2 ^ (Nat.log 2 n))
def wkey (T : ℕ) (t : ℕ × ℕ) : Box := (widx T t.1, widx T t.2)
def wbottom (T : ℕ) (b : Axis) : ℝ := b.2 * (2 : ℝ) ^ b.1 / (T : ℝ)
def wtop (T : ℕ) (b : Axis) : ℝ := (b.2 + 1) * (2 : ℝ) ^ b.1 / (T : ℝ)
def wactive (N : ℕ) (η : ℝ) := ((Ioc (Ucut N) N) ×ˢ (Ioc (Vcut N) N)).filter
  (fun t => loWin N η ≤ t.1 * t.2 ∧ t.1 * t.2 ≤ hiWin N η)
def wboxes (N : ℕ) (η : ℝ) := (wactive N η).image (wkey (tickCount η))
def wside (T minN maxN : ℕ) (b : Axis) := (Ioc minN maxN).filter (fun n => widx T n = b)
def wleftEnd (T lo : ℕ) (b : Axis) := max lo (⌈wbottom T b⌉₊ - 1)
def wrightEnd (T hi : ℕ) (b : Axis) := min hi (⌈wtop T b⌉₊ - 1)

private lemma waxis_facts {T n : ℕ} (hT : 1 ≤ T) (hn : 0 < n) :
    T ≤ (widx T n).2 ∧ (widx T n).2 < 2 * T ∧
    0 < wbottom T (widx T n) ∧ wbottom T (widx T n) ≤ (n : ℝ) ∧ (n : ℝ) < wtop T (widx T n) ∧
    wtop T (widx T n) ≤ (((T : ℝ) + 1) / (T : ℝ)) * wbottom T (widx T n) := by
  let P := 2 ^ Nat.log 2 n
  let t := T * n / P
  have pp : 0 < P := by dsimp [P]; positivity
  have lo : P ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hi : n < P * 2 := by simpa [P, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have tl : T ≤ t := (Nat.le_div_iff_mul_le pp).mpr (Nat.mul_le_mul_left T lo)
  have th : t < 2 * T := (Nat.div_lt_iff_lt_mul pp).mpr (by nlinarith)
  have lt : t * P ≤ T * n := Nat.div_mul_le_self ..
  have ut : T * n < (t + 1) * P := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self t)
  have br : wbottom T (widx T n) = (t : ℝ) * P / (T : ℝ) := by simp [wbottom, widx, P, t]
  have tr : wtop T (widx T n) = ((t : ℝ) + 1) * P / (T : ℝ) := by simp [wtop, widx, P, t]
  rw [br, tr]
  have pr : (0 : ℝ) < P := by exact_mod_cast pp
  have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have trl : (T : ℝ) ≤ t := by exact_mod_cast tl
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le hTr trl
  refine ⟨tl, th, by positivity, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hTr).mpr
    have hlt' : (t : ℝ) * P ≤ (T : ℝ) * n := by exact_mod_cast lt
    linarith
  · apply (lt_div_iff₀ hTr).mpr
    have hut' : (T : ℝ) * n < ((t : ℝ) + 1) * P := by exact_mod_cast ut
    linarith
  · rw [div_mul_div_comm, div_le_div_iff₀ hTr (mul_pos hTr hTr)]
    nlinarith [mul_nonneg (sub_nonneg.mpr trl) pr.le]

private lemma wside_range {T n lo hi : ℕ} {b : Axis} (hT : 1 ≤ T) (hn : n ∈ wside T lo hi b) :
    wbottom T b ≤ (n : ℝ) ∧ (n : ℝ) < wtop T b := by
  obtain ⟨h, e⟩ := Finset.mem_filter.mp hn
  have f := waxis_facts hT ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp h).1)
  rw [← e]
  exact ⟨f.2.2.2.1, f.2.2.2.2.1⟩

private lemma wside_eq_interval {T lo hi : ℕ} {b : Axis} (hT : 1 ≤ T)
    (hloT : T ≤ b.2) (hhiT : b.2 < 2 * T) :
    wside T lo hi b = (Ioc lo hi).filter (fun n : ℕ => wbottom T b ≤ (n : ℝ) ∧ (n : ℝ) < wtop T b) := by
  have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  ext n
  constructor
  · intro h; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, wside_range hT h⟩
  · intro h
    obtain ⟨hmem, hlo, hhi⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    let P := 2 ^ b.1
    have hp : 0 < P := by dsimp [P]; positivity
    have l : b.2 * P ≤ n * T := by exact_mod_cast (div_le_iff₀ hTr).mp hlo
    have u : n * T < (b.2 + 1) * P := by exact_mod_cast (lt_div_iff₀ hTr).mp hhi
    have pl : P ≤ n := by
      have e := (Nat.mul_le_mul_right P hloT).trans l
      exact Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using e) (by omega : 0 < T)
    have pu : n < 2 ^ (b.1 + 1) := by
      have e := u.trans_le (Nat.mul_le_mul_right P (show b.2 + 1 ≤ 2 * T by omega))
      rw [pow_succ]
      change n < P * 2
      have : n * T < (P * 2) * T := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    have logeq := Nat.log_eq_of_pow_le_of_lt_pow pl pu
    apply Prod.ext logeq
    change T * n / 2 ^ (Nat.log 2 n) = b.2
    rw [logeq]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm n T] using u)
    · apply (Nat.le_div_iff_mul_le hp).mpr
      simpa [Nat.mul_comm n T] using l

private lemma wside_Ioc {T lo hi : ℕ} {b : Axis} (hT : 1 ≤ T)
    (hloT : T ≤ b.2) (hhiT : b.2 < 2 * T) (hp : 0 < wbottom T b) (ht : 0 < wtop T b) :
    wside T lo hi b = Ioc (wleftEnd T lo b) (wrightEnd T hi b) := by
  rw [wside_eq_interval hT hloT hhiT]
  ext n
  have cp := Nat.ceil_pos.mpr hp
  have ct := Nat.ceil_pos.mpr ht
  simp only [Finset.mem_filter, Finset.mem_Ioc, wleftEnd, wrightEnd, max_lt_iff, le_min_iff]
  rw [← Nat.ceil_le, ← Nat.lt_ceil]
  omega

private lemma wsum_boxes {R : Type*} [AddCommMonoid R] (N : ℕ) (η : ℝ) (f : ℕ → ℕ → R)
    (hs : ∀ d ∈ Ioc (Ucut N) N, ∀ r ∈ Ioc (Vcut N) N,
      ¬ (loWin N η ≤ d * r ∧ d * r ≤ hiWin N η) → f d r = 0) :
    (∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N, f d r) =
      ∑ b ∈ wboxes N η, ∑ d ∈ wside (tickCount η) (Ucut N) N b.1,
        ∑ r ∈ wside (tickCount η) (Vcut N) N b.2, f d r := by
  let T := tickCount η
  let par := (Ioc (Ucut N) N) ×ˢ (Ioc (Vcut N) N)
  let F (t : ℕ × ℕ) := f t.1 t.2
  have van {t : ℕ × ℕ} (ht : t ∈ par) (hn : t ∉ wactive N η) : F t = 0 :=
    hs _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2
      (fun hc => hn (Finset.mem_filter.mpr ⟨ht, hc⟩))
  have fiber b : (wactive N η).filter (fun t => wkey T t = b) ⊆
      wside T (Ucut N) N b.1 ×ˢ wside T (Vcut N) N b.2 := by
    intro t ht
    obtain ⟨hact, he⟩ := Finset.mem_filter.mp ht
    have h := Finset.mem_product.mp (Finset.mem_filter.mp hact).1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h.1, congrArg Prod.fst he⟩,
      Finset.mem_filter.mpr ⟨h.2, congrArg Prod.snd he⟩⟩
  rw [← Finset.sum_product (f := F)]
  change ∑ t ∈ par, F t = _
  rw [← Finset.sum_subset (show wactive N η ⊆ par from Finset.filter_subset ..) (fun _ ht hn => van ht hn)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := wkey T) (t := wboxes N η)
    (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) F]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_product (f := F)]
  apply Finset.sum_subset (fiber b)
  intro t ht hn
  obtain ⟨hd, hr⟩ := Finset.mem_product.mp ht
  obtain ⟨hd, keyd⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr, keyr⟩ := Finset.mem_filter.mp hr
  exact van (Finset.mem_product.mpr ⟨hd, hr⟩)
    (fun ht => hn (Finset.mem_filter.mpr ⟨ht, Prod.ext keyd keyr⟩))

theorem spectral_cover_window {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : ℕ → ℕ → ℂ) (E : ℝ), 0 ≤ E →
      (∀ d ∈ Finset.Ioc (Ucut N) N, ∀ r ∈ Finset.Ioc (Vcut N) N,
        ¬ (loWin N η ≤ d * r ∧ d * r ≤ hiWin N η) → f d r = 0) →
      (∀ a b u v : ℕ, Ucut N ≤ a → b ≤ N → Vcut N ≤ u → v ≤ N →
        KcThm26.Ranges N (3 / 100) (η / 8) a u a b u v →
        ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v, f d r‖ ≤ E) →
      ‖∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N, f d r‖ ≤
        C * (Real.log (N : ℝ) / Real.log 2 + 1) * E := by
  let T := tickCount η
  have hT_ge : 8 / η ≤ (T : ℝ) := Nat.le_ceil _
  have hT32 : 32 ≤ T := by
    have : (32 : ℝ) ≤ (T : ℝ) := by
      have : (32 : ℝ) ≤ 8 / η := by rw [le_div_iff₀ hη0]; linarith
      exact this.trans hT_ge
    exact_mod_cast this
  have hT1 : 1 ≤ T := by omega
  let D := Nat.log 2 T + 4
  let C : ℝ := ((D * T * T : ℕ) : ℝ)
  have hC : 0 < C := by dsimp [C, D]; positivity
  refine ⟨C, hC, ?_⟩
  have gr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [gr.eventually_ge_atTop 4, eventually_ge_atTop (⌈4 / η⌉₊ + 10)] with N h4 hN
  change 4 ≤ (N : ℝ) ^ (3 / 100 : ℝ) at h4
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have oneN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hUcut_lo : (N : ℝ) ^ (3 / 100 : ℝ) ≤ (Ucut N : ℝ) := by
    have hsq : (N : ℝ) ^ (3 / 50 : ℝ) = ((N : ℝ) ^ (3 / 100 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]; norm_num
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 50 : ℝ))
    unfold Ucut; nlinarith [h4]
  have uv : Ucut N ≤ Vcut N := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le oneN (by norm_num : (3 / 50 : ℝ) ≤ 2 / 5))
  have hhi_leN : hiWin N η ≤ N := by
    have h1 : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
    have h2 : (hiWin N η : ℝ) ≤ (N : ℝ) := h1.trans (by nlinarith)
    exact_mod_cast h2
  have hlo_ge_ηN : η * (N : ℝ) ≤ (loWin N η : ℝ) := Nat.le_ceil _
  -- Box count bound: (wboxes N η).card ≤ C * (log N / log 2 + 1)
  have hcards : ((wboxes N η).card : ℝ) ≤ C * (Real.log (N : ℝ) / Real.log 2 + 1) := by
    let codes := range (Nat.log 2 N + 1) ×ˢ (range D ×ˢ (Ico T (2 * T) ×ˢ Ico T (2 * T)))
    let decode (i : ℕ × ℕ × ℕ × ℕ) : Box := ((i.1, i.2.2.1), (Nat.log 2 N - i.1 - i.2.1, i.2.2.2))
    have hsub : wboxes N η ⊆ codes.image decode := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hm, hlo_t, hhi_t⟩ := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp hm
      have dp := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp1.1).1
      have rp := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp1.2).1
      have df := waxis_facts hT1 dp
      have rf := waxis_facts hT1 rp
      let k := Nat.log 2 t.1
      let j := Nat.log 2 t.2
      let K := Nat.log 2 N
      have hmn : t.1 * t.2 ≤ N := hhi_t.trans hhi_leN
      have hkj_le : k + j ≤ K := by
        apply Nat.le_log_of_pow_le (by decide)
        rw [pow_add]
        exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 dp.ne') (Nat.pow_log_le_self 2 rp.ne')).trans hmn
      have hkj_gt : K < k + j + D := by
        by_contra! hge
        have h1 : 2 ^ (k + j + D) ≤ N :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans (Nat.pow_log_le_self 2 hNpos.ne')
        have hdu : t.1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hru : t.2 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hprod : t.1 * t.2 < 2 ^ (k + j + 2) := by
          convert Nat.mul_lt_mul_of_lt_of_lt hdu hru using 1; rw [← pow_add]; congr 1; omega
        have hTlt : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by decide) T
        have hpow_eq : 2 ^ (k + j + D) = 2 ^ (k + j + 2) * 2 ^ (Nat.log 2 T + 2) := by
          rw [← pow_add]; congr 1; dsimp [D]; omega
        have hTN : (N : ℝ) ≤ (T : ℝ) * (t.1 * t.2 : ℕ) := by
          have h1' : (8 : ℝ) ≤ η * (T : ℝ) := by have := (div_le_iff₀ hη0).mp hT_ge; linarith
          have h2' : η * (N : ℝ) ≤ (t.1 * t.2 : ℕ) := hlo_ge_ηN.trans (by exact_mod_cast hlo_t)
          nlinarith
        have hTN_nat : N ≤ T * (t.1 * t.2) := by exact_mod_cast hTN
        have hbig : T * (t.1 * t.2) < 2 ^ (k + j + D) := by
          rw [hpow_eq]
          have h2T : T < 2 ^ (Nat.log 2 T + 2) := hTlt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
          calc T * (t.1 * t.2) < 2 ^ (Nat.log 2 T + 2) * 2 ^ (k + j + 2) :=
                 Nat.mul_lt_mul_of_lt_of_lt h2T hprod
            _ = 2 ^ (k + j + 2) * 2 ^ (Nat.log 2 T + 2) := mul_comm _ _
        omega
      have hk_lt : k < K + 1 := by omega
      have hdiff_lt : K - (k + j) < D := by omega
      refine Finset.mem_image.mpr ⟨(k, K - (k + j), (widx T t.1).2, (widx T t.2).2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiff_lt,
            Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨df.1, df.2.1⟩, Finset.mem_Ico.mpr ⟨rf.1, rf.2.1⟩⟩⟩⟩
      · have eq : K - k - (K - (k + j)) = j := by omega
        change ((k, (widx T t.1).2), (K - k - (K - (k + j)), (widx T t.2).2)) = _
        rw [eq]; rfl
    have hc_nat : (wboxes N η).card ≤ (D * T * T) * (Nat.log 2 N + 1) := by
      calc (wboxes N η).card ≤ (codes.image decode).card := Finset.card_le_card hsub
        _ ≤ codes.card := Finset.card_image_le
        _ = (D * T * T) * (Nat.log 2 N + 1) := by
            simp only [codes, Finset.card_product, Finset.card_range, Nat.card_Ico, show 2 * T - T = T by omega]
            ring
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N)
      (show (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hNpos.ne')
    rw [Real.log_pow] at hlog
    have hbd := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
    calc ((wboxes N η).card : ℝ) ≤ C * ((Nat.log 2 N : ℝ) + 1) := by dsimp [C]; exact_mod_cast hc_nat
      _ ≤ C * (Real.log (N : ℝ) / Real.log 2 + 1) := by gcongr
  intro f E hE hsupp hbox
  rw [wsum_boxes N η f hsupp]
  apply (norm_sum_le _ _).trans
  have heach : ∀ b ∈ wboxes N η,
      ‖∑ d ∈ wside T (Ucut N) N b.1, ∑ r ∈ wside T (Vcut N) N b.2, f d r‖ ≤ E := by
    intro b hb
    obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp hb
    obtain ⟨pa, tl, tu⟩ := Finset.mem_filter.mp ht
    have mem := Finset.mem_product.mp pa
    have df := waxis_facts hT1 ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp mem.1).1)
    have rf := waxis_facts hT1 ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp mem.2).1)
    have tik1 : T ≤ b.1.2 ∧ b.1.2 < 2 * T := by rw [← eq]; exact ⟨df.1, df.2.1⟩
    have tik2 : T ≤ b.2.2 ∧ b.2.2 < 2 * T := by rw [← eq]; exact ⟨rf.1, rf.2.1⟩
    have bp1 : 0 < wbottom T b.1 := by rw [← eq]; exact df.2.2.1
    have bp2 : 0 < wbottom T b.2 := by rw [← eq]; exact rf.2.2.1
    have short1 : wtop T b.1 ≤ (((T : ℝ) + 1) / (T : ℝ)) * wbottom T b.1 := by rw [← eq]; exact df.2.2.2.2.2
    have short2 : wtop T b.2 ≤ (((T : ℝ) + 1) / (T : ℝ)) * wbottom T b.2 := by rw [← eq]; exact rf.2.2.2.2.2
    have md : t.1 ∈ wside T (Ucut N) N b.1 := Finset.mem_filter.mpr ⟨mem.1, congrArg Prod.fst eq⟩
    have mr : t.2 ∈ wside T (Vcut N) N b.2 := Finset.mem_filter.mpr ⟨mem.2, congrArg Prod.snd eq⟩
    have d := wside_range hT1 md
    have r := wside_range hT1 mr
    have dt : 0 < wtop T b.1 := lt_of_le_of_lt (Nat.cast_nonneg _) d.2
    have rt : 0 < wtop T b.2 := lt_of_le_of_lt (Nat.cast_nonneg _) r.2
    have de := wside_Ioc (lo := Ucut N) (hi := N) hT1 tik1.1 tik1.2 bp1 dt
    have re := wside_Ioc (lo := Vcut N) (hi := N) hT1 tik2.1 tik2.2 bp2 rt
    have dl := Finset.mem_Ioc.mp (de ▸ md)
    have rl := Finset.mem_Ioc.mp (re ▸ mr)
    have expo {lo : ℕ} (b' : Axis) (hle : Ucut N ≤ lo) : (N : ℝ) ^ (3 / 100 : ℝ) ≤ wleftEnd T lo b' :=
      hUcut_lo.trans (by exact_mod_cast hle.trans (le_max_left lo _))
    have hfrac : ((T : ℝ) + 1) / (T : ℝ) ≤ 9 / 8 := by
      have hTr : (32 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT32
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have dob {lo : ℕ} (b' : Axis) (hle : Ucut N ≤ lo) (bp : 0 < wbottom T b') (tp : 0 < wtop T b')
        (short : wtop T b' ≤ (((T : ℝ) + 1) / (T : ℝ)) * wbottom T b') :
        wrightEnd T N b' ≤ 2 * wleftEnd T lo b' := by
      let m := wleftEnd T lo b'
      have m4 : (4 : ℝ) ≤ m := h4.trans (expo b' hle)
      have cp : 0 < ⌈wbottom T b'⌉₊ := Nat.ceil_pos.mpr bp
      have order : ⌈wbottom T b'⌉₊ ≤ m + 1 := by
        have e := le_max_right lo (⌈wbottom T b'⌉₊ - 1); dsimp [m, wleftEnd]; omega
      have z := (Nat.le_ceil (wbottom T b')).trans (show (⌈wbottom T b'⌉₊ : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast order)
      have ce : wrightEnd T N b' < ⌈wtop T b'⌉₊ := by have e := Nat.ceil_pos.mpr tp; unfold wrightEnd; omega
      have up := Nat.lt_ceil.mp ce
      have s98 : wtop T b' ≤ (9 / 8 : ℝ) * wbottom T b' := short.trans (mul_le_mul_of_nonneg_right hfrac bp.le)
      exact_mod_cast (show (wrightEnd T N b' : ℝ) ≤ 2 * m by linarith)
    have dd := dob b.1 le_rfl bp1 dt short1
    have rr := dob b.2 uv bp2 rt short2
    have htop_prod : wtop T b.1 * wtop T b.2 ≤ (1 - η / 8) * (N : ℝ) := by
      have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have hT32r : (32 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT32
      have hsq_le : (((T : ℝ) + 1) / (T : ℝ)) ^ 2 ≤ 1 + 3 * η / 8 := by
        have h1 : (((T : ℝ) + 1) / (T : ℝ)) ^ 2 = 1 + 2 / (T : ℝ) + 1 / (T : ℝ) ^ 2 := by field_simp; ring
        have h2 : 1 / (T : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hTr]; nlinarith
        have h3 : 3 / (T : ℝ) ≤ 3 * η / 8 := by
          have : 8 ≤ η * (T : ℝ) := by have := (div_le_iff₀ hη0).mp hT_ge; linarith
          rw [div_le_div_iff₀ hTr (by norm_num)]; linarith
        have h23 : 2 / (T : ℝ) + 1 / (T : ℝ) = 3 / (T : ℝ) := by ring
        linarith only [h1, h2, h3, h23]
      have hprod_t : (t.1 : ℝ) * (t.2 : ℝ) ≤ (1 - η) * (N : ℝ) := by
        have h1 : ((t.1 * t.2 : ℕ) : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast tu
        have h2 : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (mul_nonneg (by linarith) hNr.le)
        rw [Nat.cast_mul] at h1; linarith only [h1, h2]
      have hd_top : wtop T b.1 ≤ (((T : ℝ) + 1) / (T : ℝ)) * (t.1 : ℝ) :=
        short1.trans (mul_le_mul_of_nonneg_left d.1 (by positivity))
      have hr_top : wtop T b.2 ≤ (((T : ℝ) + 1) / (T : ℝ)) * (t.2 : ℝ) :=
        short2.trans (mul_le_mul_of_nonneg_left r.1 (by positivity))
      calc wtop T b.1 * wtop T b.2
          ≤ ((((T : ℝ) + 1) / (T : ℝ)) * (t.1 : ℝ)) * ((((T : ℝ) + 1) / (T : ℝ)) * (t.2 : ℝ)) :=
            mul_le_mul hd_top hr_top rt.le (by positivity)
        _ = (((T : ℝ) + 1) / (T : ℝ)) ^ 2 * ((t.1 : ℝ) * (t.2 : ℝ)) := by ring
        _ ≤ (1 + 3 * η / 8) * ((1 - η) * (N : ℝ)) :=
            mul_le_mul hsq_le hprod_t (by positivity) (by positivity)
        _ = ((1 + 3 * η / 8) * (1 - η)) * (N : ℝ) := by ring
        _ ≤ (1 - η / 8) * (N : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith only [hη0, hη4]) hNr.le
    rw [de, re]
    apply hbox _ _ _ _ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
    refine ⟨expo _ le_rfl, expo _ uv, ?_, ?_, le_rfl, dd, le_rfl, rr, ?_⟩
    · have h1 : (loWin N η : ℝ) ≤ (t.1 : ℝ) * (t.2 : ℝ) := by exact_mod_cast tl
      have h2 : (t.1 : ℝ) ≤ 2 * (wleftEnd T (Ucut N) b.1 : ℝ) := by exact_mod_cast dl.2.trans dd
      have h3 : (t.2 : ℝ) ≤ 2 * (wleftEnd T (Vcut N) b.2 : ℝ) := by exact_mod_cast rl.2.trans rr
      have h4' : (t.1 : ℝ) * (t.2 : ℝ) ≤ 4 * ((wleftEnd T (Ucut N) b.1 : ℝ) * (wleftEnd T (Vcut N) b.2 : ℝ)) := by
        nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) t.1, Nat.cast_nonneg (α := ℝ) t.2]
      have hηN_nn : 0 ≤ η * (N : ℝ) := mul_nonneg hη0.le hNr.le
      change (η / 8) * (N : ℝ) ≤ (wleftEnd T (Ucut N) b.1 : ℝ) * (wleftEnd T (Vcut N) b.2 : ℝ)
      linarith only [h1, h4', hlo_ge_ηN, hηN_nn]
    · have sl : t.1 * t.2 ≤ N := tu.trans hhi_leN
      exact_mod_cast (Nat.mul_le_mul dl.1.le rl.1.le).trans sl
    · intro m hm n hn
      have md' := (wside_range hT1 (de.symm ▸ hm)).2
      have nr' := (wside_range hT1 (re.symm ▸ hn)).2
      exact (mul_le_mul md'.le nr'.le (by positivity) dt.le).trans htop_prod
  calc ∑ b ∈ wboxes N η, ‖∑ d ∈ wside T (Ucut N) N b.1, ∑ r ∈ wside T (Vcut N) N b.2, f d r‖
      ≤ ∑ _b ∈ wboxes N η, E := Finset.sum_le_sum heach
    _ = ((wboxes N η).card : ℝ) * E := by simp
    _ ≤ C * (Real.log (N : ℝ) / Real.log 2 + 1) * E := mul_le_mul_of_nonneg_right hcards hE

end
end KcOmegaHalfJ50.WindowBoxes

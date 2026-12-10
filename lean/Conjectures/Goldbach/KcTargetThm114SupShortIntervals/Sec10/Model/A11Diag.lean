import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.PartsW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Cell

/-! Section 10, block (a1): Proposition A.11, unlinked (diagonal) part with cell weight `cellW`.

Using `unlinked_mainP` (with `pos = posOne`), multiplier compression `opBound_compress`, and
the double staircase bound `KcSec10.Cells.cell_mask_opBd`, we show that for `A₀ ≥ t + d₁ + 3`
and `B₀ ≥ BfunA11 k t A₀ d₁`, the diagonal part of the cell-weighted model has operator norm
at most `L^(-t - d₁) / 3`. -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Explicit mark-scale lower bound of Proposition A.11: `B♮₁ = 10 (c₀ + t + d₁ + 2)`.
When `d₁ = 0` this coincides with `BfunA10 k t A₀`. -/
def BfunA11 (k : ℕ) (t A₀ d₁ : ℝ) : ℝ :=
  10 * (c0of k A₀ + t + d₁ + 2)

theorem BfunA11_zero (k : ℕ) (t A₀ : ℝ) : BfunA11 k t A₀ 0 = BfunA10 k t A₀ := by
  unfold BfunA11 BfunA10; ring

theorem BfunA10_le_BfunA11 (k : ℕ) (t A₀ d₁ : ℝ) (hd₁ : 0 ≤ d₁) :
    BfunA10 k (t + d₁) A₀ ≤ BfunA11 k t A₀ d₁ := by
  unfold BfunA10 BfunA11; linarith

/-- Convert `OpBound` on a finite set `S` into `Cells.OpBd` on the subtype `{p // p ∈ S}`. -/
theorem opBd_of_opBound {α : Type*} (S : Finset α) (K : α → α → ℂ) {B : ℝ}
    (h : OpBound S K B) :
    KcSec10.Cells.OpBd (fun i j : {p // p ∈ S} => K i.val j.val) B := by
  intro x y
  let g₁ : α → ℂ := fun a => if ha : a ∈ S then star (x ⟨a, ha⟩) else 0
  let g₂ : α → ℂ := fun b => if hb : b ∈ S then y ⟨b, hb⟩ else 0
  have hsum :
      (∑ i : {p // p ∈ S}, ∑ j : {p // p ∈ S}, x i * K i.val j.val * y j) =
      ∑ u ∈ S, ∑ v ∈ S, star (g₁ u) * g₂ v * K u v := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g₁, g₂, i.property, j.property, dite_true, star_star]
    ring
  have hx : ∑ u ∈ S, ‖g₁ u‖ ^ 2 = ∑ i : {p // p ∈ S}, ‖x i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g₁, i.property, dite_true, norm_star]
  have hy : ∑ v ∈ S, ‖g₂ v‖ ^ 2 = ∑ j : {p // p ∈ S}, ‖y j‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g₂, j.property, dite_true]
  rw [hsum, ← hx, ← hy]
  exact h g₁ g₂

/-- Convert `Cells.OpBd` on `{p // p ∈ S}` back into `OpBound` on `S`. -/
theorem opBound_of_opBd {α : Type*} (S : Finset α) (K : α → α → ℂ) {B : ℝ}
    (h : KcSec10.Cells.OpBd (fun i j : {p // p ∈ S} => K i.val j.val) B) :
    OpBound S K B := by
  intro g₁ g₂
  let x : {p // p ∈ S} → ℂ := fun i => star (g₁ i.val)
  let y : {p // p ∈ S} → ℂ := fun j => g₂ j.val
  have hsum :
      (∑ u ∈ S, ∑ v ∈ S, star (g₁ u) * g₂ v * K u v) =
      ∑ i : {p // p ∈ S}, ∑ j : {p // p ∈ S}, x i * K i.val j.val * y j := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x, y]
    try ring
  have hx : ∑ i : {p // p ∈ S}, ‖x i‖ ^ 2 = ∑ u ∈ S, ‖g₁ u‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, norm_star]
  have hy : ∑ j : {p // p ∈ S}, ‖y j‖ ^ 2 = ∑ v ∈ S, ‖g₂ v‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
  rw [hsum, ← hx, ← hy]
  exact h x y

/-- Cardinality bound for the unlinked block index set `WgoodP × Ad`. -/
theorem block_card_le (pos : Point → Prop) (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ)
    (Y D d : ℕ) (s r : ℝ) (v : Point) (hY : 1 ≤ Y) (hD : 1 ≤ D) :
    (((WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam H Jp Y d).card : ℕ) : ℝ) ≤
      5000000 * (D : ℝ) ^ 2 * (Y : ℝ) ^ 3 := by
  have hWsub : WgoodP pos Y D d s r v ⊆
      Finset.Icc (-Wbd D Y) (Wbd D Y) ×ˢ Finset.Icc (-Wbd D Y) (Wbd D Y) :=
    Finset.filter_subset _ _
  have hWcard : (WgoodP pos Y D d s r v).card ≤ (1100 * D * Y) ^ 2 := by
    have h1 := Finset.card_le_card hWsub
    rw [Finset.card_product, Int.card_Icc] at h1
    have h2 : (Wbd D Y + 1 - -Wbd D Y).toNat ≤ 1100 * D * Y := by
      have hDY : 1 ≤ D * Y := Nat.mul_pos hD hY
      have hW : Wbd D Y + 1 - -Wbd D Y = ((1040 * (D * Y) + 41 : ℕ) : ℤ) := by
        unfold Wbd; push_cast; ring
      rw [hW, Int.toNat_natCast]
      have h3 : 1100 * D * Y = 1100 * (D * Y) := by ring
      omega
    calc (WgoodP pos Y D d s r v).card
        ≤ (Wbd D Y + 1 - -Wbd D Y).toNat * (Wbd D Y + 1 - -Wbd D Y).toNat := h1
      _ ≤ (1100 * D * Y) * (1100 * D * Y) := Nat.mul_le_mul h2 h2
      _ = (1100 * D * Y) ^ 2 := (sq _).symm
  have hAsub : KcThm26.CM.Ad lam H Jp Y d ⊆ Finset.Icc Y (4 * Y) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hAcard : (KcThm26.CM.Ad lam H Jp Y d).card ≤ 4 * Y := by
    have h1 := Finset.card_le_card hAsub
    rw [Nat.card_Icc] at h1
    omega
  rw [Finset.card_product]
  have htot : (WgoodP pos Y D d s r v).card * (KcThm26.CM.Ad lam H Jp Y d).card ≤
      (1100 * D * Y) ^ 2 * (4 * Y) := Nat.mul_le_mul hWcard hAcard
  have hR : (((WgoodP pos Y D d s r v).card * (KcThm26.CM.Ad lam H Jp Y d).card : ℕ) : ℝ) ≤
      (((1100 * D * Y) ^ 2 * (4 * Y) : ℕ) : ℝ) := by exact_mod_cast htot
  push_cast at hR ⊢
  have hDY0 : (0 : ℝ) ≤ (D : ℝ) ^ 2 * (Y : ℝ) ^ 3 := by positivity
  nlinarith

/-- Logarithmic bound for the staircase factor `(2 (log₂ m + 2))² ≤ L²`. -/
theorem staircase_factor_le_sq {θ₂ ι : ℝ} (hθ₂ : 0 < θ₂) (hι : 0 < ι)
    {L : ℝ} (hL1 : 1 ≤ L) (hL20 : Real.exp 20 ≤ L) (hLgap : 220 ≤ L ^ (1 - (θ₂ + ι)))
    {Y D m : ℕ} (hY : 1 ≤ Y) (hD : 1 ≤ D)
    (hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂)
    (hDhi : D ≤ (4 * Y) ^ (2 * ⌊L ^ ι⌋₊))
    (hm : (m : ℝ) ≤ 5000000 * (D : ℝ) ^ 2 * (Y : ℝ) ^ 3) :
    ((2 * (Nat.log 2 m + 2 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
  have hLpos : 0 < L := by linarith
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι.le
  have hLθι : L ^ θ₂ * L ^ ι = L ^ (θ₂ + ι) := (Real.rpow_add hLpos θ₂ ι).symm
  have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL1 (by linarith)
  have hlogm : (Nat.log 2 m : ℝ) ≤ 104 * L ^ (θ₂ + ι) := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.log_zero_right, Nat.cast_zero]; positivity
    · have h2pow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hmpos.ne'
      have h2pos : (0 : ℝ) < ((2 ^ Nat.log 2 m : ℕ) : ℝ) := by positivity
      have hlog1 : Real.log ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log h2pos h2pow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog1
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have hlogD : Real.log (D : ℝ) ≤ (2 * L ^ ι) * (2 + 4 * L ^ θ₂) := by
        have hDR : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * ⌊L ^ ι⌋₊) := by exact_mod_cast hDhi
        have hlD := Real.log_le_log hDpos hDR
        rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at hlD
        have hlog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_lt_d9]
        have hfl : (⌊L ^ ι⌋₊ : ℝ) ≤ L ^ ι := Nat.floor_le (by positivity)
        have h2fl : ((2 * ⌊L ^ ι⌋₊ : ℕ) : ℝ) ≤ 2 * L ^ ι := by push_cast; linarith
        have h4Y0 : 0 ≤ Real.log 4 + Real.log (Y : ℝ) := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by exact_mod_cast hY))
        calc Real.log (D : ℝ) ≤ ((2 * ⌊L ^ ι⌋₊ : ℕ) : ℝ) * (Real.log 4 + Real.log (Y : ℝ)) := hlD
          _ ≤ (2 * L ^ ι) * (2 + 4 * L ^ θ₂) :=
              mul_le_mul h2fl (by linarith) h4Y0 (by positivity)
      have hlog5e6 : Real.log (5000000 : ℝ) ≤ 16 := by
        have h5 : (5000000 : ℝ) ≤ Real.exp 16 := by
          have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h16]
          have h2 : (2.718 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) he.le 16
          norm_num at h2
          linarith
        have := Real.log_le_log (by norm_num) h5
        rwa [Real.log_exp] at this
      have hlogM : Real.log (m : ℝ) ≤ 52 * L ^ (θ₂ + ι) := by
        have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
        have hl := Real.log_le_log hmposR hm
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        have h1 : (2 : ℝ) * ((2 * L ^ ι) * (2 + 4 * L ^ θ₂)) =
            8 * L ^ ι + 16 * (L ^ θ₂ * L ^ ι) := by ring
        rw [hLθι] at h1
        have hLιle : L ^ ι ≤ L ^ (θ₂ + ι) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hLθle : L ^ θ₂ ≤ L ^ (θ₂ + ι) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hlogY' : 3 * Real.log (Y : ℝ) ≤ 12 * L ^ θ₂ := by linarith
        linarith
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
  have hbase : (2 * (Nat.log 2 m + 2 : ℕ) : ℝ) ≤ L := by
    have hsplit : L ^ (1 - (θ₂ + ι)) * L ^ (θ₂ + ι) = L := by
      rw [← Real.rpow_add hLpos]; ring_nf; exact Real.rpow_one L
    have hmul := mul_le_mul_of_nonneg_right hLgap (by positivity : 0 ≤ L ^ (θ₂ + ι))
    rw [hsplit] at hmul
    push_cast
    linarith
  exact pow_le_pow_left₀ (by positivity) hbase 2

set_option maxHeartbeats 40000000 in
/-- Proposition A.11, unlinked (diagonal) part: with `ew = cellW U T x y N r` and
`pos = posOne`, the diagonal operator norm is at most `L^(-t - d₁) / 3`. -/
theorem diag_boundW_cell {θ₂ ι ϱ t A₀ d₁ B₀ : ℝ}
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι) (hθι : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (ht : 0 < t) (hd₁ : 0 ≤ d₁) (hA₀ : t + d₁ + 3 ≤ A₀) (k : ℕ)
    (hBf : BfunA11 k t A₀ d₁ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ (lam : ℕ → ℝ) (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ)
      (test : ℤ × ℤ → ℕ → Prop) (U : Finset ℕ) (l : ℝ) (T : ℕ → ℝ × ℝ),
      N₀ ≤ N → 1 ≤ M₁ → 1 ≤ M₂ → D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
      KcThm114.IsCells N l T →
      let x := ((D * Y * M₁ : ℕ) : ℝ) * s
      let y := (M₂ : ℝ) * t₀
      let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test
        (cellW U T x y (N : ℝ) r) (posOne N M₁ M₂ Y D s t₀ r)
      EdgeHypW P θ₂ ι ϱ B₀ → ∀ m : ℕ,
        weightedBound P.weight (P.diagMatrix m) (Real.log (N : ℝ) ^ (-t - d₁) / 3) := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, _hψe, _hψb⟩ := hψ
  unfold BfunA11 c0of at hBf
  have hA0 : 0 < A₀ := by linarith
  obtain ⟨Cu, hCu, hun⟩ := unlinked_mainP hA0 k η hηb ψ hψs hψ0
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ z : ℝ in Filter.atTop,
      30 * Cu ≤ z ^ (1 - θ₂) ∧ 220 ≤ z ^ (1 - (θ₂ + ι)) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - (θ₂ + ι))).eventually_ge_atTop _)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hev)
  refine ⟨Ne, ?_⟩
  intro lam N M₁ M₂ Y D s t₀ r test U l T hN hM₁ hM₂ hDhi hcells x y P h m
  obtain ⟨hLC, hLgap⟩ := hNe N hN
  set L := Real.log (N : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := h.hL
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY1 : 1 ≤ Y := h.sc.yOne
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := h.hYlow
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := h.hlogY
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hYpow : ∀ e : ℝ, 0 < e → (Y : ℝ) ^ (-e) ≤ L ^ (-(B₀ - 2) * e) := by
    intro e he
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlow
      (by linarith : -e ≤ 0)
    rw [← Real.rpow_mul hLpos.le] at hpow
    calc (Y : ℝ) ^ (-e) ≤ L ^ ((B₀ - 2) * -e) := hpow
      _ = L ^ (-(B₀ - 2) * e) := by ring_nf
  set K₀ : ℝ := Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
    positivity
  have hL2K₀ : L ^ 2 * K₀ ≤ L ^ (-t - d₁) / 3 := by
    have h1 : L ^ (-A₀) ≤ L ^ (-t - d₁ - 3) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ L ^ (-t - d₁ - 3) := by
      have := hYpow (1 / 10) (by norm_num)
      rw [show -(1 : ℝ) / 10 = -(1 / 10) by ring]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h3 : Real.log (Y : ℝ) + 1 ≤ 5 * L ^ θ₂ := by linarith
    have hlog0 : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ Y); linarith
    have hL2pow : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
    have e1 : L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂) * L ^ (1 - θ₂) = L ^ (-t - d₁) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    have hab : 0 ≤ L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by positivity
    have hKle : K₀ ≤ 10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by
      unfold K₀
      have hy0 : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
      have hA0' : 0 ≤ L ^ (-A₀) := Real.rpow_nonneg hLpos.le _
      calc Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)
          ≤ Cu * (L ^ (-t - d₁ - 3) + L ^ (-t - d₁ - 3)) * (5 * L ^ θ₂) := by gcongr
        _ = 10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by ring
    calc L ^ 2 * K₀
        ≤ L ^ (2 : ℝ) * (10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂)) := by
          rw [hL2pow]; exact mul_le_mul_of_nonneg_left hKle (by positivity)
      _ = 10 * Cu * (L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂)) := by ring
      _ ≤ L ^ (-t - d₁) / 3 := by
          rw [← e1]
          nlinarith [mul_le_mul_of_nonneg_right hLC hab]
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 hA0.le
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have h1 : L ^ (A₀ + 1) ≤ L ^ (B₀ - 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : L ^ (A₀ + 1) = L ^ A₀ * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
    have h3 : 0 ≤ L ^ A₀ := by positivity
    nlinarith
  have hD1 : 1 ≤ D := h.sc.dOne
  have hs : s ∈ Set.Icc (1 : ℝ) 16 := h.sc.sRange
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := h.sc.rRange
  have hN4 : 4 ≤ N := h.hH
  have hcard : (P.Jp).card = k := h.sc.card
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj lam N j := h.hv
  have hM₂ne : (M₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : M₂ ≠ 0)
  have hM₂pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
  refine P.global_unlinked_bound m hN4 hD1 hcard h.hV (by positivity) ?_
  intro d _ hDd _ v hvg
  have hdpos : 0 < d := lt_of_lt_of_le (by omega) hDd
  set S := WgoodP (posOne N M₁ M₂ Y D s t₀ r) Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d
  have hOB0' : OpBound (WgoodP (posOne N M₁ M₂ Y D s t₀ r) Y D d s r v ×ˢ
        KcThm26.CM.Ad lam N P.Jp Y d) (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ)
      (Cu * (LL N ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) := by
    intro g₁ g₂
    simpa only [KcThm26.CM.unlinkKernel, ChowlaRMC.det, Finset.sum_filter, mul_ite, mul_zero,
      mul_assoc] using
      hun lam N hN4 P.Jp hcard hv (posOne N M₁ M₂ Y D s t₀ r) M₁ M₂ Y D hY1 hP1 hPY hD1
        s hs t₀ r hr d hDd v hvg g₁ g₂
  have hOB0 : OpBound S (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ) K₀ := hOB0'
  have hcomp : OpBound S (fun u v' =>
      (@ite ℂ (u.2 ∈ U ∧ v'.2 ∈ U)
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 0) *
      KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ u v') K₀ :=
    opBound_compress S (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ) hK₀0 hOB0 (fun p => p.2 ∈ U)
  have hOpBd0 := opBd_of_opBound S _ hcomp
  let f : {p // p ∈ S} → ℝ := fun i => u1Pt M₁ Y D s r i.val.1 / ((i.val.2 * d : ℕ) : ℝ)
  let g : {p // p ∈ S} → ℝ := fun j => u2Pt N M₁ M₂ Y D s t₀ r j.val.1
  have hu2pos : ∀ i : {p // p ∈ S}, 0 < u2Pt N M₁ M₂ Y D s t₀ r i.val.1 := by
    intro i
    have hw : i.val.1 ∈ WgoodP (posOne N M₁ M₂ Y D s t₀ r) Y D d s r v :=
      (Finset.mem_product.mp i.property).1
    have hpos : posOne N M₁ M₂ Y D s t₀ r i.val.1 :=
      (Finset.mem_filter.mp hw).2.2.2.2.1
    unfold posOne tRow at hpos
    unfold u2Pt
    exact mul_pos hM₂pos (by linarith [hpos.1])
  have hmask := KcSec10.Cells.cell_mask_opBd hK₀0 hOpBd0
    f g hu2pos (fun j => (T j.val.2).1) (fun j => (T j.val.2).2)
    (fun j => (hcells.2.2 j.val.2).2.1)
    g f hu2pos (fun i => (T i.val.2).1) (fun i => (T i.val.2).2)
    (fun i => (hcells.2.2 i.val.2).2.1)
  have hcongr : KcSec10.Cells.OpBd (fun i j : {p // p ∈ S} => P.wUnlinkKernel d i.val j.val)
      ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ)) ^ 2 * K₀) := by
    refine hmask.congr fun i j => ?_
    unfold GW.MomentParams.wUnlinkKernel KcThm26.CM.unlinkKernel
    by_cases hcop : Nat.Coprime i.val.2 j.val.2
    · have hgcd : Nat.gcd (i.val.2 * d) (j.val.2 * d) = d := by
        rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
      have hi : (i.val.2 * d) / Nat.gcd (i.val.2 * d) (j.val.2 * d) = i.val.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      have hj : (j.val.2 * d) / Nat.gcd (i.val.2 * d) (j.val.2 * d) = j.val.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      have hp1 : f i * g j = cellPt x y (N : ℝ) r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d) := by
        simp only [f, g, x, y]
        exact (cellPt_eq_u1_u2 N M₁ M₂ Y D s t₀ r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d)
          hM₂ne).symm
      have hp2 : g i * f j = cellPt x y (N : ℝ) r (j.val.1, j.val.2 * d) (i.val.1, i.val.2 * d) := by
        simp only [f, g, x, y]
        rw [mul_comm]
        exact (cellPt_eq_u1_u2 N M₁ M₂ Y D s t₀ r (j.val.1, j.val.2 * d) (i.val.1, i.val.2 * d)
          hM₂ne).symm
      change (if ((T j.val.2).1 ≤ f i * g j ∧ f i * g j ≤ (T j.val.2).2) ∧
          ((T i.val.2).1 ≤ g i * f j ∧ g i * f j ≤ (T i.val.2).2) then
          (@ite ℂ (i.val.2 ∈ U ∧ j.val.2 ∈ U)
            (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 0) *
            _ else 0) =
        ((cellInd U T x y (N : ℝ) r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d) : ℝ) : ℂ) * _
      unfold cellInd multInd inCell
      simp only [hi, hj, ← hp1, ← hp2]
      by_cases hU : i.val.2 ∈ U ∧ j.val.2 ∈ U <;>
        by_cases hc1 : (T j.val.2).1 ≤ f i * g j ∧ f i * g j ≤ (T j.val.2).2 <;>
        by_cases hc2 : (T i.val.2).1 ≤ g i * f j ∧ g i * f j ≤ (T i.val.2).2 <;>
        simp [hU, hc1, hc2] <;> rfl
    · simp [hcop]
  have hcardS : Fintype.card {p // p ∈ S} = S.card := Fintype.card_coe S
  have hst : ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
    rw [hcardS]
    exact staircase_factor_le_sq hθ₂ hι hL1 hL20 hLgap hY1 hD1 hlogY hDhi
      (block_card_le (posOne N M₁ M₂ Y D s t₀ r) lam N P.Jp Y D d s r v hY1 hD1)
  have hbd : ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 * K₀ ≤
      L ^ (-t - d₁) / 3 := by
    calc ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 * K₀
        ≤ L ^ 2 * K₀ := mul_le_mul_of_nonneg_right hst hK₀0
      _ ≤ L ^ (-t - d₁) / 3 := hL2K₀
  exact opBound_of_opBd S (P.wUnlinkKernel d) (hcongr.mono hbd)

end

end KcSec10.MW

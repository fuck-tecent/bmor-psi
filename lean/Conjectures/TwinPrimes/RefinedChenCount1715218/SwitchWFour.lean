import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchFourier
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSkew
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDispMoments
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartWFourDiagonalCount

open Finset
open scoped Classical

namespace ChenSwitch

/-- The coordinates are the crossed pairs (h₁,s₂) and (h₂,s₁). -/
def crossDiagonal (side : Finset ℕ) (freq : Finset ℤ) :
    Finset ((ℤ × ℕ) × (ℤ × ℕ)) :=
  ((freq ×ˢ side) ×ˢ (freq ×ˢ side)).filter
    fun p => p.1.1*(p.1.2:ℤ) = p.2.1*(p.2.2:ℤ)

private lemma card_cross_fibre_le {side : Finset ℕ} {freq : Finset ℤ} {h : ℤ} {s : ℕ}
    (hh : h ≠ 0) (hs : 0 < s) (hside : ∀ t ∈ side, 0 < t) :
    ((freq ×ˢ side).filter (fun p => h*(s:ℤ) = p.1*(p.2:ℤ))).card ≤
      (h.natAbs*s).divisors.card := by
  have hp0 : h.natAbs*s ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Int.natAbs_pos.mpr hh) hs)
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨k,t⟩ hp
    have he := (mem_filter.mp hp).2
    change h*(s:ℤ) = k*(t:ℤ) at he
    have ha := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at ha
    exact Nat.mem_divisors.mpr ⟨⟨k.natAbs,ha.trans (mul_comm _ _)⟩,hp0⟩
  · rintro ⟨k,t⟩ hp ⟨k',t'⟩ hp' (he : t = t')
    subst t'
    have ht := hside t (mem_product.mp (mem_filter.mp hp).1).2
    have ht' : (t:ℤ) ≠ 0 := by exact_mod_cast ht.ne'
    have hh₀ : h*(s:ℤ) = k*(t:ℤ) := (mem_filter.mp hp).2
    have hh₁ : h*(s:ℤ) = k'*(t:ℤ) := (mem_filter.mp hp').2
    exact Prod.ext (mul_right_cancel₀ ht' (hh₀.symm.trans hh₁)) rfl

/-- Given one crossed pair, the other denominator is a divisor of its
nonzero product and determines the other frequency. -/
theorem card_crossDiagonal_le (side : Finset ℕ) (freq : Finset ℤ) (K : ℕ)
    (hside : ∀ s ∈ side, 0 < s) (hfreq : ∀ h ∈ freq, h ≠ 0)
    (hτ : ∀ h ∈ freq, ∀ s ∈ side, (h.natAbs*s).divisors.card ≤ K) :
    (crossDiagonal side freq).card ≤ freq.card*side.card*K := by
  calc
    _ = ∑ p ∈ freq ×ˢ side, ((freq ×ˢ side).filter
          (fun q => p.1*(p.2:ℤ) = q.1*(q.2:ℤ))).card := by
        unfold crossDiagonal
        simp only [card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _p ∈ freq ×ˢ side, K := by
      apply sum_le_sum
      rintro ⟨h,s⟩ hp
      obtain ⟨hh,hs⟩ := mem_product.mp hp
      exact (card_cross_fibre_le (hfreq h hh) (hside s hs) hside).trans (hτ h hh s hs)
    _ = _ := by simp [card_product]

lemma positiveFreq_ne_zero {H : ℕ} {h : ℤ} (hh : h ∈ positiveFreq H) : h ≠ 0 := by
  have h₁ := (mem_Icc.mp hh).1
  omega

lemma positiveFreq_card (H : ℕ) : (positiveFreq H).card = 2*H := by
  simp [positiveFreq, Int.card_Icc]
  omega

theorem card_crossDiagonal_positive (S H K : ℕ) (hS : 0 < S)
    (hτ : ∀ d : ℕ, d ≤ 4*H*S → d.divisors.card ≤ K) :
    (crossDiagonal (Icc S (2*S)) (positiveFreq H)).card ≤ 4*S*H*K := by
  have hb := card_crossDiagonal_le (Icc S (2*S)) (positiveFreq H) K
    (fun s hs => hS.trans_le (mem_Icc.mp hs).1) (fun _ hh => positiveFreq_ne_zero hh) (by
      intro h hh s hs
      have h₁ := (mem_Icc.mp hh).1
      have h₂ := (mem_Icc.mp hh).2
      have hN : h.natAbs ≤ 2*H := by omega
      apply hτ
      have hM := Nat.mul_le_mul hN (mem_Icc.mp hs).2
      convert hM using 1; ring)
  have hs : (Icc S (2*S)).card ≤ 2*S := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ _ := hb
    _ ≤ (2*H)*(2*S)*K := by rw [positiveFreq_card]; gcongr
    _ = _ := by ring

end ChenSwitch

end PartWFourDiagonalCount

section PartSmoothFour

open Finset TwinSwitch.RChenETwo Erdos287
open scoped Classical

namespace ChenSwitch

noncomputable section

/-- Majorize a factor-four box by the actual smooth kernel cutoff. -/
theorem smooth_cover {D : ℕ} (hD : 0 < D) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ n ∈ Icc D (4*D), F n ≤
      ∑ n ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, spectralWeight D n * F n := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hu : 4*D ≤ ⌈5*(D:ℝ)⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    linarith
  refine le_trans (b := ∑ n ∈ Icc D (4*D), spectralWeight D n * F n) ?_
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hD hu)
      (fun n _ _ => mul_nonneg (spectralWeight_bounds _ _).1 (hF n)))
  apply sum_le_sum
  intro n hn
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  have he : spectralWeight D n = 1 := by
    refine DICutoff.phi_eq_one ⟨(le_div_iff₀ hD').mpr ?_, (div_le_iff₀ hD').mpr ?_⟩
    · rw [one_mul]; exact_mod_cast hl
    · exact_mod_cast hh
  rw [he,one_mul]

theorem smooth_cover_twice {D : ℕ} (hD : 0 < D) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ n ∈ Icc D (8*D), F n ≤
      (∑ n ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, spectralWeight D n * F n) +
      ∑ n ∈ Icc 1 ⌈5*((2*D:ℕ):ℝ)⌉₊, spectralWeight ((2*D:ℕ):ℝ) n * F n := by
  have he : Icc D (8*D) = Icc D (4*D) ∪ Icc (2*D) (4*(2*D)) := by
    ext n
    simp only [mem_union,mem_Icc]
    omega
  rw [he]
  refine le_trans ?_ (add_le_add (smooth_cover hD F hF)
    (smooth_cover (D := 2*D) (by omega) F hF))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun n _ => hF n))

def smoothFour (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) : ℝ :=
  ∑ c ∈ Icc 1 ⌈5*C⌉₊, spectralWeight C c *
    ∑ b ∈ Icc 1 ⌈5*D⌉₊, spectralWeight D b *
      if t.Coprime c then ‖wFourInner S freq v g f b c‖^2 else 0

theorem box_le_smooth {D C : ℕ} (hD : 0 < D) (hC : 0 < C)
    (F : ℕ → ℕ → ℝ) (hF : ∀ b c, 0 ≤ F b c) :
    (∑ b ∈ Icc D (4*D), ∑ c ∈ Icc C (8*C), F b c) ≤
      (∑ c ∈ Icc 1 ⌈5*(C:ℝ)⌉₊, spectralWeight C c *
        ∑ b ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, spectralWeight D b * F b c) +
      ∑ c ∈ Icc 1 ⌈5*((2*C:ℕ):ℝ)⌉₊, spectralWeight ((2*C:ℕ):ℝ) c *
        ∑ b ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, spectralWeight D b * F b c := by
  rw [sum_comm]
  refine le_trans ?_ (smooth_cover_twice hC
    (fun c => ∑ b ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, spectralWeight D b * F b c)
    (fun c => sum_nonneg fun b _ => mul_nonneg (spectralWeight_bounds _ _).1 (hF b c)))
  apply sum_le_sum
  intro c _
  exact smooth_cover hD (fun b => F b c) (fun b => hF b c)

theorem pad_box_le {D C : ℕ} (hD : 0 < D) (hC : 0 < C)
    (T : Finset ℕ) (hT : ∀ c ∈ Icc C (8*C), ∃ t ∈ T, t.Coprime c)
    (S f : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) :
    (∑ b ∈ Icc D (4*D), ∑ c ∈ Icc C (8*C), ‖wFourInner S freq v g f b c‖^2) ≤
    ∑ t ∈ T, (smoothFour D C S t f freq v g + smoothFour D ((2*C:ℕ):ℝ) S t f freq v g) := by
  let F (t b c : ℕ) := if t.Coprime c then ‖wFourInner S freq v g f b c‖^2 else 0
  have hF (t b c : ℕ) : 0 ≤ F t b c := by unfold F; split <;> positivity
  refine le_trans (b := ∑ t ∈ T, ∑ b ∈ Icc D (4*D), ∑ c ∈ Icc C (8*C), F t b c)
    ?_ (sum_le_sum fun t _ => box_le_smooth hD hC (F t) (hF t))
  rw [sum_comm (s := T)]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm (s := T)]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨t,ht,hcop⟩ := hT c hc
  exact le_trans (le_of_eq (if_pos hcop : F t b c = _).symm)
    (single_le_sum (f := fun t => F t b c) (fun t _ => hF t b c) ht)

theorem wFour_le_smooth {N Q R S : ℕ} (hN : 0 < N) (hR : 0 < R) (hS : 0 < S)
    (T : Finset ℕ) (hT : ∀ c ∈ Icc (N*R*S) (8*(N*R*S)), ∃ t ∈ T, t.Coprime c)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) :
    wFour N Q R S freq v g ≤
    ∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (smoothFour ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f freq v g +
        smoothFour ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f freq v g) := by
  simp only [wFour,DispLabel.keyWindow,sum_product]
  exact sum_le_sum fun f _ => pad_box_le (Nat.mul_pos hN hR)
    (Nat.mul_pos (Nat.mul_pos hN hR) hS) T hT S f freq v g

end
end ChenSwitch

end PartSmoothFour

section PartWFourDiagonal

open Finset TwinSwitch.RChenETwo Erdos287 SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

/-- The crossed coordinates store (h,s₂) and (k,s₁). -/
def wFourCrossTerm (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) (c b : ℕ) : ℂ :=
  let h := p.1.1
  let k := p.2.1
  let s₁ := p.2.2
  let s₂ := p.1.2
  if t.Coprime c ∧ b.Coprime c ∧ s₁.Coprime c ∧ s₂.Coprime c then
    (spectralWeight C c:ℂ)*spectralWeight D b*
      (v s₁*g h*phaseInv (b*s₁) c (2*h*f)) *
      conj (v s₂*g k*phaseInv (b*s₂) c (2*k*f))
  else 0

def wFourCrossKernel (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) : ℂ :=
  ∑ c ∈ Icc 1 ⌈5*C⌉₊, ∑ b ∈ Icc 1 ⌈5*D⌉₊, wFourCrossTerm D C t f v g p c b

def smoothFourDiagonal (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) : ℂ :=
  ∑ p ∈ crossDiagonal (Icc S (2*S)) freq, wFourCrossKernel D C t f v g p

def smoothFourPositive (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) : ℂ :=
  ∑ p ∈ ((freq ×ˢ Icc S (2*S)) ×ˢ (freq ×ˢ Icc S (2*S))).filter
      (fun p => p.2.1*(p.2.2:ℤ) < p.1.1*(p.1.2:ℤ)),
    wFourCrossKernel D C t f v g p

end

end ChenSwitch

end PartWFourDiagonal

section PartWFourWindow

open Filter Erdos287 Erdos287.ClassicalDI

namespace ChenSwitch

noncomputable section

def wFourUScale (B : ℝ) (k : Fin 3) : ℝ :=
  (B / 2) * 2 ^ k.val

def wFourUIndex (B q : ℝ) : Fin 3 :=
  if q < B then 0 else if q < 2 * B then 1 else 2

theorem wFourUScale_caps {B : ℝ} (hB : 0 ≤ B) (k : Fin 3) :
    B / 2 ≤ wFourUScale B k ∧ wFourUScale B k ≤ 2 * B := by
  fin_cases k <;> constructor <;> norm_num [wFourUScale] <;> linarith

theorem wFourUIndex_bounds {B q : ℝ} (hq₁ : B / 2 ≤ q) (hq₂ : q ≤ 4 * B) :
    wFourUScale B (wFourUIndex B q) ≤ q ∧ q ≤ 2 * wFourUScale B (wFourUIndex B q) := by
  unfold wFourUIndex
  split
  · rename_i h
    norm_num [wFourUScale]
    constructor <;> linarith
  · rename_i h
    split <;> rename_i h' <;> norm_num [wFourUScale] <;> constructor <;> linarith

theorem wFour_lcm_window {S G g s₁ s₂ : ℝ}
    (hS : 0 < S) (hG : 0 < G)
    (hGg : G ≤ g) (hgG : g ≤ 2 * G) (hg₁ : g ≤ s₁)
    (h₁ : S ≤ s₁) (h₂ : S ≤ s₂) (h₁' : s₁ ≤ 2 * S) (h₂' : s₂ ≤ 2 * S) :
    let L := max 1 (S / G)
    S * L / 2 ≤ s₁ * s₂ / g ∧ s₁ * s₂ / g ≤ 4 * S * L := by
  dsimp only
  have hg : 0 < g := hG.trans_le hGg
  have hs₁ : 0 < s₁ := hS.trans_le h₁
  have hs₂ : 0 < s₂ := hS.trans_le h₂
  have hq₀ : S ≤ s₁ * s₂ / g := by
    apply (le_div_iff₀ hg).mpr
    calc
      S * g ≤ s₂ * s₁ := mul_le_mul h₂ hg₁ hg.le (hS.trans_le h₂).le
      _ = _ := by ring
  have hq₁ : S * (S / G) / 2 ≤ s₁ * s₂ / g := by
    apply (le_div_iff₀ hg).mpr
    calc
      (S * (S / G) / 2) * g ≤ (S * (S / G) / 2) * (2 * G) := by gcongr
      _ = S * S := by field_simp
      _ ≤ _ := by gcongr
  constructor
  · by_cases hy : 1 ≤ S / G
    · rw [max_eq_right hy]
      exact hq₁
    · rw [max_eq_left (le_of_not_ge hy), mul_one]
      exact (div_le_self hS.le (by norm_num)).trans hq₀
  · calc
      _ ≤ (2 * S) * (2 * S) / g := by gcongr
      _ ≤ (2 * S) * (2 * S) / G := div_le_div_of_nonneg_left (by positivity) hG hGg
      _ = 4 * S * (S / G) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem skewKSq_scaled_window_le {U U₀ W C B Y Y₀ A : ℝ}
    (hU : 0 ≤ U) (hU₀ : 0 ≤ U₀) (hW : 0 ≤ W) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hY : 0 < Y) (hY₀ : 0 < Y₀) (hA : 1 ≤ A)
    (hUcap : U ≤ A * U₀) (hYcap : Y₀ ≤ A ^ 2 * Y) :
    skewKSq U 1 W C B (C / Real.sqrt Y) ≤
      A ^ 2 * skewKSq U₀ 1 W C B (C / Real.sqrt Y₀) := by
  have hYsqrt : Real.sqrt Y₀ ≤ A * Real.sqrt Y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hY.le] using hYcap
  have hZ : C / Real.sqrt Y ≤ A * (C / Real.sqrt Y₀) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hY₀)).mpr
    calc
      _ ≤ (C / Real.sqrt Y) * (A * Real.sqrt Y) := by gcongr
      _ = _ := by field_simp
  unfold skewKSq skewNonzero
  simp only [one_pow, mul_one, Real.sqrt_one]
  let d := C / Real.sqrt Y₀
  have hD : 0 ≤ d := by dsimp [d]; positivity
  have hUcap' : U ≤ A ^ 2 * U₀ := hUcap.trans
    (mul_le_mul_of_nonneg_right (by nlinarith : A ≤ A ^ 2) hU₀)
  calc
    _ ≤ C * B * (A * U₀) ^ 2 +
        C * (A * d) * B * (A * U₀) + B ^ 2 * W * (A ^ 2 * U₀) := by gcongr
    _ = _ := by dsimp [d]; ring

theorem wFour_scaled_fixed_norm {x B C F F₀ G H H₀ L P S t U W Y Y₀ E K A η δ σ Nrm : ℝ}
    (hx : 1 ≤ x) (hB : 0 < B) (hC : 0 ≤ C) (hCS : C ≤ B * (t * S))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G) (hH : 0 < H)
    (hH₀ : H ≤ H₀) (hF₀ : F₀ ≤ H₀) (hL : 1 ≤ L)
    (hS : 1 ≤ S) (hGL : G * L = S) (hFS : F₀ * H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x ^ (2 * η)) (hηδ : η ≤ δ / 2)
    (hpressure : F₀ * H₀ * Real.sqrt S / B ≤ x ^ (-δ / 2))
    (hP : 0 ≤ P) (hPH : P ≤ H * L) (hW : 0 ≤ W) (hWU : W ≤ (t * S) * L)
    (hY : 0 < Y) (hY₀ : 0 < Y₀) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hA : 1 ≤ A) (hUcap : U ≤ A * ((t * S) * L)) (hYcap : Y₀ ≤ A ^ 2 * Y)
    (hEbudget : E ≤ K * ((1 + F / H) * ((t * G) * P * H * L * (1 + H / L))))
    (hgain : (P ≤ L ∧ P ≤ Y₀ * L) ∨
      (F * L ≤ t * S ∧ P ≤ Y₀ * L) ∨ F * P ≤ Y₀ * L)
    (hNrm : 0 ≤ Nrm)
    (hphysical : Nrm ^ 2 ≤ Threshold.spectralConstant * x ^ σ *
      skewKSq U 1 W C B (C / Real.sqrt Y) * E) :
    F * Nrm ≤ Real.sqrt (12 * (A ^ 2 * K) * Threshold.spectralConstant) *
      (B ^ 2 * S ^ 3) * x ^ ((σ + (14 * η - δ / 2)) / 2) := by
  have hcost := skewKSq_scaled_window_le hU
    (show 0 ≤ (t * S) * L by positivity) hW hC hB.le hY hY₀ hA hUcap hYcap
  have hpay := skew_fixed_f_padded hx hB hC hCS hF hFtop hG hH hH₀ hF₀ hL hS hGL hFS
    ht htx hηδ hpressure hP hPH hW hWU hY₀ hE hK hEbudget hgain
  apply skew_norm_payment (zero_lt_one.trans_le hx) hB.le (zero_le_one.trans hS)
    (zero_le_one.trans hF) hNrm (by positivity) hphysical
  calc
    _ ≤ F ^ 2 * (A ^ 2 * skewKSq ((t * S) * L) 1 W C B (C / Real.sqrt Y₀)) * E := by gcongr
    _ = A ^ 2 * (F ^ 2 * skewKSq ((t * S) * L) 1 W C B (C / Real.sqrt Y₀) * E) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpay (sq_nonneg A)).trans_eq (by ring)

end

end ChenSwitch

end PartWFourWindow

section PartWFourSum

open Finset
open scoped Classical

namespace ChenSwitch

noncomputable section

def wFourFBlock (D j : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun f => Nat.log 2 f = j)

theorem wFourFBlock_bounds {D j f : ℕ} (hf : f ∈ wFourFBlock D j) :
    f ∈ Icc 1 D ∧ 2 ^ j ≤ f ∧ f < 2 * 2 ^ j := by
  simp only [wFourFBlock, mem_filter] at hf
  obtain ⟨hf, he⟩ := hf
  subst j
  exact ⟨hf, Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hf).1),
    by simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) f⟩

theorem wFourFBlock_card_le (D j : ℕ) : (wFourFBlock D j).card ≤ 2 ^ j := by
  have hh : wFourFBlock D j ⊆ Ico (2 ^ j) (2 * 2 ^ j) := by
    intro f hf
    exact mem_Ico.mpr (wFourFBlock_bounds hf).2
  calc
    _ ≤ (Ico (2 ^ j) (2 * 2 ^ j)).card := card_le_card hh
    _ = 2 ^ j := by rw [Nat.card_Ico]; omega

theorem sum_wFourFBlock {A : Type*} [AddCommMonoid A] (D : ℕ) (a : ℕ → A) :
    (∑ f ∈ Icc 1 D, a f) =
      ∑ j ∈ range (Nat.log 2 D + 1), ∑ f ∈ wFourFBlock D j, a f := by
  have hh : ∀ f ∈ Icc 1 D, Nat.log 2 f ∈ range (Nat.log 2 D + 1) := by
    intro f hf
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hf).2))
  exact (sum_fiberwise_of_maps_to hh a).symm

def wFourBlockCost (I J : Finset ℕ) (cost : ℕ → ℕ → Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ k : Fin 3, cost i j k

theorem wFourBlockCost_le {I J : Finset ℕ} {cost : ℕ → ℕ → Fin 3 → ℝ} {F A : ℝ}
    (hF : 0 < F) (h : ∀ i ∈ I, ∀ j ∈ J, ∀ k : Fin 3, F * cost i j k ≤ A) :
    wFourBlockCost I J cost ≤ (I.card : ℝ) * (J.card : ℝ) * 3 * (A / F) := by
  unfold wFourBlockCost
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, ∑ _k : Fin 3, A / F := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact sum_le_sum fun k _ => (le_div_iff₀ hF).mpr (by simpa only [mul_comm] using h i hi j hj k)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem wFourBlockCost_combine {D : ℕ} (T I J : Finset ℕ)
    (cost₁ cost₂ : ℕ → ℕ → ℕ → ℕ → Fin 3 → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j ∈ range (Nat.log 2 D + 1), ∀ f ∈ wFourFBlock D j, ∀ t ∈ T,
      ∀ i ∈ I, ∀ l ∈ J, ∀ k : Fin 3,
        (2 : ℝ) ^ j * cost₁ f t i l k ≤ A ∧ (2 : ℝ) ^ j * cost₂ f t i l k ≤ A) :
    (∑ f ∈ Icc 1 D, ∑ t ∈ T, (wFourBlockCost I J (cost₁ f t) + wFourBlockCost I J (cost₂ f t))) ≤
      6 * (T.card : ℝ) * (Nat.log 2 D + 1 : ℕ) * (I.card : ℝ) * (J.card : ℝ) * A := by
  rw [sum_wFourFBlock]
  have houter (j : ℕ) (hj : j ∈ range (Nat.log 2 D + 1)) :
      (∑ f ∈ wFourFBlock D j, ∑ t ∈ T,
        (wFourBlockCost I J (cost₁ f t) + wFourBlockCost I J (cost₂ f t))) ≤
        6 * (T.card : ℝ) * (I.card : ℝ) * (J.card : ℝ) * A := by
    let F : ℝ := (2 : ℝ) ^ j
    have hF : 0 < F := by dsimp [F]; positivity
    have hfun (f : ℕ) (hf : f ∈ wFourFBlock D j) (t : ℕ) (ht : t ∈ T) :
        wFourBlockCost I J (cost₁ f t) + wFourBlockCost I J (cost₂ f t) ≤
          6 * (I.card : ℝ) * (J.card : ℝ) * (A / F) := by
      have h₁ := wFourBlockCost_le hF (fun i hi l hl k => (h j hj f hf t ht i hi l hl k).1)
      have h₂ := wFourBlockCost_le hF (fun i hi l hl k => (h j hj f hf t ht i hi l hl k).2)
      linarith only [h₁, h₂]
    have hcard : ((wFourFBlock D j).card : ℝ) ≤ F := by
      dsimp only [F]
      exact_mod_cast wFourFBlock_card_le D j
    calc
      _ ≤ ∑ _f ∈ wFourFBlock D j, ∑ _t ∈ T,
          6 * (I.card : ℝ) * (J.card : ℝ) * (A / F) := by
        exact sum_le_sum fun f hf => sum_le_sum fun t ht => hfun f hf t ht
      _ = ((wFourFBlock D j).card : ℝ) * (T.card : ℝ) *
          (6 * (I.card : ℝ) * (J.card : ℝ) * (A / F)) := by
        simp only [sum_const, nsmul_eq_mul]
        ring
      _ ≤ F * (T.card : ℝ) * (6 * (I.card : ℝ) * (J.card : ℝ) * (A / F)) := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 D + 1),
       6 * (T.card : ℝ) * (I.card : ℝ) * (J.card : ℝ) * A := sum_le_sum houter
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

set_option maxHeartbeats 1000000 in
theorem wFour_le_diagonal_blocks {N Q R S : ℕ} (hN : 0 < N) (hR : 0 < R) (hS : 0 < S)
    (T I J : Finset ℕ) (hT : ∀ c ∈ Icc (N * R * S) (8 * (N * R * S)), ∃ t ∈ T, t.Coprime c)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (diagonal : ℝ → ℕ → ℕ → ℝ)
    (cost : ℝ → ℕ → ℕ → ℕ → ℕ → Fin 3 → ℝ) {A diagonalBudget : ℝ} (hA : 0 ≤ A)
    (hdecomp : ∀ f ∈ Icc 1 (2 * N / Q), ∀ t ∈ T,
      ∀ C ∈ ({((N * R * S : ℕ) : ℝ), ((2 * (N * R * S) : ℕ) : ℝ)} : Finset ℝ),
        smoothFour ((N * R : ℕ) : ℝ) C S t f freq v g ≤
          diagonal C t f + wFourBlockCost I J (cost C t f))
    (hdiag : (∑ f ∈ Icc 1 (2 * N / Q), ∑ t ∈ T,
      (diagonal ((N * R * S : ℕ) : ℝ) t f + diagonal ((2 * (N * R * S) : ℕ) : ℝ) t f)) ≤ diagonalBudget)
    (hcost : ∀ j ∈ range (Nat.log 2 (2 * N / Q) + 1), ∀ f ∈ wFourFBlock (2 * N / Q) j,
      ∀ t ∈ T, ∀ C ∈ ({((N * R * S : ℕ) : ℝ), ((2 * (N * R * S) : ℕ) : ℝ)} : Finset ℝ),
        ∀ i ∈ I, ∀ l ∈ J, ∀ k : Fin 3, (2 : ℝ) ^ j * cost C t f i l k ≤ A) :
    wFour N Q R S freq v g ≤ diagonalBudget +
      6 * (T.card : ℝ) * (Nat.log 2 (2 * N / Q) + 1 : ℕ) * (I.card : ℝ) * (J.card : ℝ) * A := by
  let C₁ : ℝ := ((N * R * S : ℕ) : ℝ)
  let C₂ : ℝ := ((2 * (N * R * S) : ℕ) : ℝ)
  have hc₁ : C₁ ∈ ({C₁,C₂} : Finset ℝ) := mem_insert_self _ _
  have hc₂ : C₂ ∈ ({C₁,C₂} : Finset ℝ) := mem_insert_of_mem (mem_singleton_self _)
  have hd : ∀ f ∈ Icc 1 (2 * N / Q), ∀ t ∈ T,
      smoothFour ((N * R : ℕ) : ℝ) C₁ S t f freq v g +
        smoothFour ((N * R : ℕ) : ℝ) C₂ S t f freq v g ≤
      (diagonal C₁ t f + diagonal C₂ t f) +
        (wFourBlockCost I J (cost C₁ t f) + wFourBlockCost I J (cost C₂ t f)) := by
    intro f hf t ht
    exact (add_le_add (hdecomp f hf t ht C₁ hc₁) (hdecomp f hf t ht C₂ hc₂)).trans_eq
      (by ring)
  have hblock := wFourBlockCost_combine T I J (fun f t => cost C₁ t f) (fun f t => cost C₂ t f)
    hA (fun j hj f hf t ht i hi l hl k =>
      ⟨hcost j hj f hf t ht C₁ hc₁ i hi l hl k, hcost j hj f hf t ht C₂ hc₂ i hi l hl k⟩)
  apply (wFour_le_smooth hN hR hS T hT freq v g).trans
  have hh := sum_le_sum (fun f hf => sum_le_sum (fun t ht => hd f hf t ht))
  refine hh.trans ?_
  simpa only [sum_add_distrib] using add_le_add hdiag hblock

end

end ChenSwitch

end PartWFourSum

section PartWFourExpand

open Finset TwinSwitch.RChenETwo Erdos287
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

private def crossPairs (S : ℕ) (freq : Finset ℤ) : Finset ((ℤ × ℕ) × (ℤ × ℕ)) :=
  (freq ×ˢ Icc S (2*S)) ×ˢ (freq ×ˢ Icc S (2*S))

private lemma sum_cross_reindex (side : Finset ℕ) (freq : Finset ℤ)
    (F : (ℤ × ℕ) × (ℤ × ℕ) → ℂ) :
    (∑ p ∈ (side ×ˢ freq) ×ˢ (side ×ˢ freq), F ((p.1.2,p.2.1),(p.2.2,p.1.1))) =
      ∑ p ∈ (freq ×ˢ side) ×ˢ (freq ×ˢ side), F p := by
  refine sum_bij (fun p _ => ((p.1.2,p.2.1),(p.2.2,p.1.1))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨s,h⟩,u,k⟩ hp
    simp only [mem_product] at hp ⊢
    exact ⟨⟨hp.1.2,hp.2.1⟩,⟨hp.2.2,hp.1.1⟩⟩
  · rintro ⟨⟨s,h⟩,u,k⟩ _ ⟨⟨s',h'⟩,u',k'⟩ _ he
    have h₁ := Prod.mk.inj (Prod.mk.inj he).1
    have h₂ := Prod.mk.inj (Prod.mk.inj he).2
    exact Prod.ext (Prod.ext h₂.2 h₁.1) (Prod.ext h₁.2 h₂.1)
  · rintro ⟨⟨h,u⟩,k,s⟩ hp
    simp only [mem_product] at hp
    exact ⟨((s,h),(u,k)),mem_product.mpr
      ⟨mem_product.mpr ⟨hp.2.2,hp.1.1⟩,mem_product.mpr ⟨hp.1.2,hp.2.1⟩⟩,rfl⟩
  · intros; rfl

private lemma smooth_cell_eq (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) (c b : ℕ) :
    (((spectralWeight C c * (spectralWeight D b *
      (if t.Coprime c then ‖wFourInner S freq v g f b c‖^2 else 0)) : ℝ)) : ℂ) =
      ∑ p ∈ crossPairs S freq, wFourCrossTerm D C t f v g p c b := by
  let A : ℕ → ℤ → ℂ := fun s h =>
    if s.Coprime c then v s*g h*phaseInv (b*s) c (2*h*f) else 0
  by_cases ht : t.Coprime c
  · by_cases hb : b.Coprime c
    · have hinner : wFourInner S freq v g f b c =
          ∑ p ∈ Icc S (2*S) ×ˢ freq, A p.1 p.2 := by
        rw [wFourInner, ite_eq_left hb, sum_product]
        apply sum_congr rfl
        intro s _
        by_cases hs : s.Coprime c
        · rw [ite_eq_left hs, mul_sum]
          exact sum_congr rfl fun h _ => by simp [A, hs, mul_assoc]
        · simp [A, hs]
      rw [ite_eq_left ht, hinner, Complex.ofReal_mul, Complex.ofReal_mul,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
      rw [crossPairs, ← sum_cross_reindex]
      simp only [mul_sum, sum_mul]
      rw [sum_comm (s := Icc S (2*S) ×ˢ freq)]
      conv_rhs => rw [sum_product]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      let z (p : ℕ × ℤ) := v p.1 * g p.2 * phaseInv (b*p.1) c (2*p.2*f)
      change (spectralWeight C c:ℂ) * ((spectralWeight D b:ℂ) *
        ((if p.1.Coprime c then z p else 0) * conj (if q.1.Coprime c then z q else 0))) =
        (if t.Coprime c ∧ b.Coprime c ∧ p.1.Coprime c ∧ q.1.Coprime c then
          (spectralWeight C c:ℂ) * spectralWeight D b * z p * conj (z q) else 0)
      by_cases hp : p.1.Coprime c
      · rw [ite_eq_left hp]
        by_cases hq : q.1.Coprime c
        · rw [ite_eq_left hq, ite_eq_left ⟨ht,hb,hp,hq⟩]
          ring
        · have hf : ¬ (t.Coprime c ∧ b.Coprime c ∧ p.1.Coprime c ∧ q.1.Coprime c) :=
            fun h => hq h.2.2.2
          rw [ite_eq_right hq, ite_eq_right hf, map_zero]
          simp only [mul_zero]
      · have hf : ¬ (t.Coprime c ∧ b.Coprime c ∧ p.1.Coprime c ∧ q.1.Coprime c) :=
          fun h => hp h.2.2.1
        rw [ite_eq_right hp, ite_eq_right hf]
        simp only [zero_mul, mul_zero]
    · simp [wFourInner,hb,wFourCrossTerm]
  · simp [ht,wFourCrossTerm]

private lemma smoothFour_eq_crossSum (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) :
    (smoothFour D C S t f freq v g : ℂ) =
      ∑ p ∈ crossPairs S freq, wFourCrossKernel D C t f v g p := by
  unfold smoothFour
  simp only [mul_sum, Complex.ofReal_sum]
  simp_rw [smooth_cell_eq]
  simp_rw [sum_comm (s := Icc 1 ⌈5*D⌉₊) (t := crossPairs S freq)]
  rw [sum_comm]
  rfl

private lemma crossTerm_swap (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) (c b : ℕ) :
    wFourCrossTerm D C t f v g p.swap c b =
      conj (wFourCrossTerm D C t f v g p c b) := by
  unfold wFourCrossTerm
  change (if t.Coprime c ∧ b.Coprime c ∧ p.1.2.Coprime c ∧ p.2.2.Coprime c then _ else 0) =
    conj (if t.Coprime c ∧ b.Coprime c ∧ p.2.2.Coprime c ∧ p.1.2.Coprime c then _ else 0)
  by_cases h : t.Coprime c ∧ b.Coprime c ∧ p.2.2.Coprime c ∧ p.1.2.Coprime c
  · have hs : t.Coprime c ∧ b.Coprime c ∧ p.1.2.Coprime c ∧ p.2.2.Coprime c :=
      ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
    rw [ite_eq_left hs, ite_eq_left h]
    simp only [Prod.swap, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · have hs : ¬ (t.Coprime c ∧ b.Coprime c ∧ p.1.2.Coprime c ∧ p.2.2.Coprime c) :=
      fun hs => h ⟨hs.1,hs.2.1,hs.2.2.2,hs.2.2.1⟩
    rw [ite_eq_right hs, ite_eq_right h, map_zero]


private lemma crossKernel_swap (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) :
    wFourCrossKernel D C t f v g p.swap =
      conj (wFourCrossKernel D C t f v g p) := by
  simp only [wFourCrossKernel, map_sum, crossTerm_swap]

private lemma negative_eq_conj_positive (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) :
    (∑ p ∈ (crossPairs S freq).filter (fun p => p.1.1*(p.1.2:ℤ) < p.2.1*(p.2.2:ℤ)),
      wFourCrossKernel D C t f v g p) =
        conj (smoothFourPositive D C S t f freq v g) := by
  rw [smoothFourPositive, map_sum]
  refine sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨p,q⟩ hp
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hmem).symm,hlt⟩
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ he
    exact Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1
  · rintro ⟨p,q⟩ hp
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hp
    exact ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hmem).symm,hlt⟩,rfl⟩
  · intro p _
    rw [crossKernel_swap, Complex.conj_conj]

/-- Opening the smooth square gives its diagonal and twice the real part
of the positive difference. -/
theorem smoothFour_eq_diagonal_positive (D C : ℝ) (S t f : ℕ) (freq : Finset ℤ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) :
    smoothFour D C S t f freq v g =
      (smoothFourDiagonal D C S t f freq v g).re +
        2*(smoothFourPositive D C S t f freq v g).re := by
  let U := crossPairs S freq
  let F := wFourCrossKernel D C t f v g
  let E (p : (ℤ × ℕ) × (ℤ × ℕ)) : Prop := p.1.1*(p.1.2:ℤ) = p.2.1*(p.2.2:ℤ)
  let P (p : (ℤ × ℕ) × (ℤ × ℕ)) : Prop := p.2.1*(p.2.2:ℤ) < p.1.1*(p.1.2:ℤ)
  let N (p : (ℤ × ℕ) × (ℤ × ℕ)) : Prop := p.1.1*(p.1.2:ℤ) < p.2.1*(p.2.2:ℤ)
  have hp : (U.filter fun p => ¬ E p).filter P = U.filter P := by
    ext p
    simp only [mem_filter, E, P]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ne_of_gt h.2⟩,h.2⟩⟩
  have hn : (U.filter fun p => ¬ E p).filter (fun p => ¬ P p) = U.filter N := by
    ext p
    simp only [mem_filter,E,P,N]
    exact ⟨fun h => ⟨h.1.1,lt_of_le_of_ne (le_of_not_gt h.2) h.1.2⟩,
      fun h => ⟨⟨h.1,ne_of_lt h.2⟩,not_lt_of_ge h.2.le⟩⟩
  have hfull : (∑ p ∈ U, F p) = (∑ p ∈ U.filter E, F p) +
      (∑ p ∈ U.filter P, F p) + (∑ p ∈ U.filter N, F p) := by
    rw [← sum_filter_add_sum_filter_not U E, ← sum_filter_add_sum_filter_not (U.filter fun p => ¬ E p) P,
      hp,hn,add_assoc]
  have hdiag : (∑ p ∈ U.filter E, F p) = smoothFourDiagonal D C S t f freq v g := rfl
  have hpos : (∑ p ∈ U.filter P, F p) = smoothFourPositive D C S t f freq v g := rfl
  have hneg : (∑ p ∈ U.filter N, F p) = conj (smoothFourPositive D C S t f freq v g) :=
    negative_eq_conj_positive D C S t f freq v g
  have h := smoothFour_eq_crossSum D C S t f freq v g
  change ((smoothFour D C S t f freq v g:ℝ):ℂ) = ∑ p ∈ U, F p at h
  rw [hfull,hdiag,hpos,hneg] at h
  have he := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at he
  linarith

end

end ChenSwitch

end PartWFourExpand

section PartWFourBaseRange

open Filter Erdos287 Erdos287.ClassicalDI TwinSwitch.RChenDisp

namespace ChenSwitch

noncomputable section

theorem wFour_high_factor_ratio {x N Q R S μ : ℝ}
    (hx : 0 < x) (hN : 0 < N) (hQ : 0 < Q) (hR : 0 < R) (_hS : 0 < S)
    (hhigh : x ^ (1 / 2 - μ / 10000) ≤ 8 * Q * R * S) :
    N / Q ≤ (64 * x ^ (μ / 5000)) * (N * Q * R ^ 2 * S ^ 2 / x) := by
  have hsq : x ^ (1 - μ / 5000) ≤ 64 * (Q * R * S) ^ 2 := by
    have h := pow_le_pow_left₀
      (Real.rpow_nonneg hx.le (1 / 2 - μ / 10000)) hhigh 2
    rwa [← Real.rpow_mul_natCast hx.le,
      show (1 / 2 - μ / 10000) * (2 : ℕ) = 1 - μ / 5000 by push_cast; ring,
      show (8 * Q * R * S) ^ 2 = 64 * (Q * R * S) ^ 2 by ring] at h
  have hmod : x ≤ (64 * x ^ (μ / 5000)) * (Q * R * S) ^ 2 := by
    calc
      x = x ^ (μ / 5000) * x ^ (1 - μ / 5000) := by
        rw [← Real.rpow_add hx, show μ / 5000 + (1 - μ / 5000) = 1 by ring, Real.rpow_one]
      _ ≤ x ^ (μ / 5000) * (64 * (Q * R * S) ^ 2) := by gcongr
      _ = _ := by ring
  calc
    N / Q = (N * x) / (Q * x) := by field_simp
    _ ≤ (N * ((64 * x ^ (μ / 5000)) * (Q * R * S) ^ 2)) / (Q * x) := by gcongr
    _ = _ := by field_simp

theorem wFour_shape_raw {x N R S t r s μ : ℝ}
    (hx : 0 < x) (hN : 0 ≤ N) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hx1 : 1 ≤ x) (hNx : N ≤ 2 * x ^ t) (hRx : R ≤ 2 * x ^ r) (hSx : S ≤ 2 * x ^ s)
    (hdiag : 2 * t + 2 * r + s + μ ≤ 1) (hoff : 2 * t + 2 * r + 5 * s + μ ≤ 2) :
    N ^ 2 * R ^ 2 * S ≤ 32 * x ^ (1 - μ) ∧
      N ^ 2 * R ^ 2 * S ^ 5 ≤ 512 * x ^ (2 - μ) := by
  constructor
  · calc
      _ ≤ (2 * x ^ t) ^ 2 * (2 * x ^ r) ^ 2 * (2 * x ^ s) := by gcongr
      _ = 32 * x ^ (2 * t + 2 * r + s) := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le]
        rw [show 2 * t + 2 * r + s = (t * (2 : ℕ) + r * (2 : ℕ)) + s by push_cast; ring]
        simp only [Real.rpow_add hx]
        ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (2 * x ^ t) ^ 2 * (2 * x ^ r) ^ 2 * (2 * x ^ s) ^ 5 := by gcongr
      _ = 512 * x ^ (2 * t + 2 * r + 5 * s) := by
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hx.le,
          ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le]
        rw [show 2 * t + 2 * r + 5 * s = (t * (2 : ℕ) + r * (2 : ℕ)) + s * (5 : ℕ) by push_cast; ring]
        simp only [Real.rpow_add hx]
        ring
      _ ≤ _ := by gcongr; linarith

def wFourHCap (x μ N Q R S : ℝ) : ℝ :=
  x ^ (μ / 50) * (N * Q * R ^ 2 * S ^ 2 / x)

theorem wFour_core_payment {x N Q R S H M μ : ℝ}
    (hx : 1 ≤ x) (hμ : 0 < μ)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S) (hM : 0 < M)
    (hNm : x / 3 ≤ N * M)
    (hH : H ≤ 2 * x ^ (μ / 100) * (Q * R ^ 2 * S ^ 2) / M)
    (hhigh : x ^ (1 / 2 - μ / 10000) ≤ 8 * Q * R * S)
    (hgap₁ : N ^ 2 * R ^ 2 * S ≤ 32 * x ^ (1 - μ))
    (hgap₂ : N ^ 2 * R ^ 2 * S ^ 5 ≤ 512 * x ^ (2 - μ))
    (habsorb : 8192 ≤ x ^ (μ / 100)) :
    let F₀ := 2 * N / Q
    let H₀ := wFourHCap x μ N Q R S
    F₀ ≤ H₀ ∧ 16 * H ≤ H₀ ∧ 128 * F₀ * H₀ ≤ S ∧
      F₀ * H₀ * Real.sqrt S / (N * R) ≤ x ^ (-(17 * μ / 40)) := by
  dsimp only
  have hx0 := zero_lt_one.trans_le hx
  have hN0 := zero_lt_one.trans_le hN
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have hS0 := zero_lt_one.trans_le hS
  let H₁ := N * Q * R ^ 2 * S ^ 2 / x
  have hH₁ : 0 < H₁ := by dsimp [H₁]; positivity
  have hFH₁ := wFour_high_factor_ratio hx0 hN0 hQ0 hR0 hS0 hhigh
  have hf₀ : 2 * N / Q ≤ wFourHCap x μ N Q R S := by
    unfold wFourHCap
    change 2 * N / Q ≤ x ^ (μ / 50) * H₁
    calc
      _ = 2 * (N / Q) := by ring
      _ ≤ 2 * ((64 * x ^ (μ / 5000)) * H₁) := by gcongr
      _ = (128 * x ^ (μ / 5000)) * H₁ := by ring
      _ ≤ x ^ (μ / 50) * H₁ := by
        apply mul_le_mul_of_nonneg_right _ hH₁.le
        calc
          _ ≤ x ^ (μ / 100) * x ^ (μ / 5000) := by gcongr; linarith
          _ ≤ _ := by rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h16H : 16 * H ≤ wFourHCap x μ N Q R S := by
    have hM' : 1 / M ≤ 3 * N / x := by
      apply (le_div_iff₀ hx0).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hM).mpr
      linarith only [hNm]
    unfold wFourHCap
    change 16 * H ≤ x ^ (μ / 50) * H₁
    calc
      _ ≤ 16 * (2 * x ^ (μ / 100) * (Q * R ^ 2 * S ^ 2) / M) := by gcongr
      _ = 32 * x ^ (μ / 100) * (Q * R ^ 2 * S ^ 2) * (1 / M) := by ring
      _ ≤ 32 * x ^ (μ / 100) * (Q * R ^ 2 * S ^ 2) * (3 * N / x) := by gcongr
      _ = (96 * x ^ (μ / 100)) * H₁ := by dsimp [H₁]; ring
      _ ≤ x ^ (μ / 50) * H₁ := by
        apply mul_le_mul_of_nonneg_right _ hH₁.le
        calc
          _ ≤ x ^ (μ / 100) * x ^ (μ / 100) := by gcongr; linarith
          _ = _ := by rw [← Real.rpow_add hx0, show μ / 100 + μ / 100 = μ / 50 by ring]
  have hFH : 128 * (2 * N / Q) * wFourHCap x μ N Q R S ≤ S := by
    unfold wFourHCap
    calc
      _ = 256 * x ^ (μ / 50) * (N ^ 2 * R ^ 2 * S) * S / x := by field_simp; ring
      _ ≤ 256 * x ^ (μ / 50) * (32 * x ^ (1 - μ)) * S / x := by gcongr
      _ = (8192 * x ^ (μ / 50) * x ^ (-μ)) * S := by
        rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
        field_simp
        norm_num
      _ ≤ (x ^ (μ / 100) * x ^ (μ / 50) * x ^ (-μ)) * S := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        apply le_of_le_of_eq (mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)) hS0.le)
        ring
  have hPressure : (2 * N / Q) * wFourHCap x μ N Q R S * Real.sqrt S / (N * R) ≤
      x ^ (-(17 * μ / 40)) := by
    apply (sq_le_sq₀ (by unfold wFourHCap; positivity) (by positivity)).mp
    unfold wFourHCap
    calc
      _ = 4 * (x ^ (μ / 50)) ^ 2 * (N ^ 2 * R ^ 2 * S ^ 5) / x ^ (2 : ℕ) := by
        simp only [mul_pow, div_pow, Real.sq_sqrt hS0.le]
        field_simp
        norm_num
      _ ≤ 4 * (x ^ (μ / 50)) ^ 2 * (512 * x ^ (2 - μ)) / x ^ (2 : ℕ) := by gcongr
      _ = 2048 * x ^ (-(24 * μ / 25)) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_natCast x,
          sub_eq_add_neg, Real.rpow_add hx0]
        have he : μ / 50 * (2 : ℕ) = μ / 25 := by push_cast; ring
        rw [he, show -(24 * μ / 25) = μ / 25 + -μ by ring, Real.rpow_add hx0, Real.rpow_natCast]
        field_simp
        norm_num
        exact mul_comm _ _
      _ ≤ x ^ (μ / 100) * x ^ (-(24 * μ / 25)) := by gcongr; linarith
      _ ≤ _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_mul_natCast hx0.le]
        exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  exact ⟨hf₀, h16H, hFH, hPressure⟩


structure WFourGeometry (x μ N Q R S H : ℝ) : Prop where
  factor_le : 2 * N / Q ≤ wFourHCap x μ N Q R S
  frequency_le : 16 * H ≤ wFourHCap x μ N Q R S
  small_frequency : 128 * (2 * N / Q) * wFourHCap x μ N Q R S ≤ S
  pressure : (2 * N / Q) * wFourHCap x μ N Q R S * Real.sqrt S / (N * R) ≤
    x ^ (-(17 * μ / 40))
  lower_B : 3200 * Real.exp 6 * x ^ spectralLoss ≤ N * R
  shape : N ^ 2 * R ^ 2 * S ^ 5 ≤ x ^ (2 - (99 / 100) * μ)
  factor_count : 2 * N ≤ x ^ (3 : ℝ)
  gcd_count : 2 * S ≤ x ^ (3 : ℝ)
  frequency_count : 16 * H * S ≤ x ^ (3 : ℝ)
  rounding : 60 * x ^ spectralLoss ≤ x ^ (μ / 10000)
  pad_two : (2 : ℝ) ≤ x ^ (μ / 10000)
  ambient : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x
  absorb : 8192 ≤ x ^ (μ / 100)
  large : 8192 ≤ x

structure WFourPaddedGeometry (x B S t : ℝ) : Prop where
  window : 2 * t * S * S ≤ x
  lower_pad : 60 * x ^ spectralLoss ≤ t
  cutoff : 2 * (B * S) ≤ x
  pad_cover : 8 * (B * S) ≤ x ^ (3 : ℕ)

set_option maxHeartbeats 2000000 in
theorem wFour_geometry_eventually (μ : ℝ) (hμlo : (1 / 10 ^ 8 : ℝ) ≤ μ) (_hμhi : μ ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r s : ℝ} {N Q R S M H : ℕ},
      28 / 100 ≤ n → n ≤ 44 / 100 → ChenTriangle.TripleShape μ n q r s →
      x ^ n / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * x ^ n →
      x / 3 ≤ (N : ℝ) * M →
      (Q : ℝ) ≤ 2 * x ^ q → (R : ℝ) ≤ 2 * x ^ r → (S : ℝ) ≤ 2 * x ^ s →
      1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ M →
      (H : ℝ) ≤ 2 * dispY x μ * baseModulus Q R S / M →
      x ^ (1 / 2 - μ / 10000) ≤ 8 * (Q : ℝ) * R * S →
      WFourGeometry x μ N Q R S H := by
  have hμ : 0 < μ := lt_of_lt_of_le (by norm_num) hμlo
  have hη : spectralLoss < μ / 10000 := by
    unfold spectralLoss
    norm_num at hμlo ⊢
    linarith
  have habs := (tendsto_rpow_atTop (show 0 < μ / 100 by positivity)).eventually
    (eventually_ge_atTop (8192 : ℝ))
  have hNabs := (tendsto_rpow_atTop (show 0 < (3 / 100 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hTabs := (tendsto_rpow_atTop (show 0 < μ / 10000 by positivity)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (8192 : ℝ), habs, hNabs, hTabs,
    skew_scale_eventually 60 (μ / 10000) hη,
    skew_scale_eventually (3200 * Real.exp 6) (1 / 4) (by norm_num [spectralLoss]),
    eventually_ge_atTop ((ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ))]
    with x hx habs hNabs hTabs hpad hBabs hM0
  intro n q r s N Q R S M H hn hn' hs hNlo hNhi hNM hQ hR hS hN1 hQ1 hR1 hS1 hM1 hH hhigh
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hN1' : 1 ≤ (N : ℝ) := by exact_mod_cast hN1
  have hQ1' : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hR1' : 1 ≤ (R : ℝ) := by exact_mod_cast hR1
  have hS1' : 1 ≤ (S : ℝ) := by exact_mod_cast hS1
  have hM0' : 0 < (M : ℝ) := by exact_mod_cast hM1
  have hH' : (H : ℝ) ≤ 2 * x ^ (μ / 100) * ((Q : ℝ) * R ^ 2 * S ^ 2) / M := hH
  have hshape := wFour_shape_raw hx0 (Nat.cast_nonneg N) (Nat.cast_nonneg R)
    (Nat.cast_nonneg S) hx1 hNhi hR hS hs.diagonal hs.offDiagonal
  have hCore := wFour_core_payment hx1 hμ hN1' hQ1' hR1' hS1' hM0' hNM hH' hhigh hshape.1 hshape.2 habs
  have hgap₂ : (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * (S : ℝ) ^ 5 ≤ x ^ (2 - (99 / 100) * μ) := by
    calc
      _ ≤ 512 * x ^ (2 - μ) := hshape.2
      _ ≤ x ^ (μ / 100) * x ^ (2 - μ) := by gcongr; linarith
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hNlower : x ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
    apply le_trans _ hNlo
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 100 : ℝ) := by gcongr
      _ = x ^ (28 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hn
  have hB : 3200 * Real.exp 6 * x ^ spectralLoss ≤ (N : ℝ) * R :=
    (hBabs.trans hNlower).trans (le_mul_of_one_le_right (Nat.cast_nonneg N) hR1')
  have hSpower : (S : ℝ) ≤ 2 * x := hS.trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show s ≤ 1 by
        linarith only [hs.diagonal, hs.r_nonneg, hμ, hn])) (by norm_num))
  have hx4 : 4 * x ≤ x ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ x ^ (2 : ℕ) by nlinarith) hx0.le]
  have hNcap : 2 * (N : ℝ) ≤ x ^ (3 : ℝ) := by
    have hh : (N : ℝ) ≤ 2 * x := hNhi.trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (show n ≤ 1 by linarith)) (by norm_num))
    exact (show 2 * (N : ℝ) ≤ 4 * x by linarith).trans hx4
  have hScap : 2 * (S : ℝ) ≤ x ^ (3 : ℝ) := by
    exact (by linarith : 2 * (S : ℝ) ≤ 4 * x).trans hx4
  have hHScap : 16 * (H : ℝ) * S ≤ x ^ (3 : ℝ) := by
    have hF₁ : 1 ≤ 2 * (N : ℝ) / Q := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hQ1')).mpr
      have hf : 4 ≤ x ^ μ := (show 4 ≤ x ^ (μ / 100) by linarith).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      have hh : (Q : ℝ) ≤ (N : ℝ) := by
        calc
          _ ≤ 2 * x ^ q := hQ
          _ ≤ 2 * (x ^ q * x ^ μ / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
            gcongr
          _ = x ^ (q + μ) / 2 := by rw [Real.rpow_add hx0]; ring
          _ ≤ x ^ n / 2 := by gcongr; exact hs.short
          _ ≤ _ := hNlo
      simpa only [one_mul] using hh.trans (by linarith)
    have hcap0 : 0 ≤ wFourHCap x μ N Q R S := (zero_le_one.trans hF₁).trans hCore.1
    have hHbound : 16 * (H : ℝ) ≤ S := hCore.2.1.trans
      ((le_mul_of_one_le_left hcap0 (show 1 ≤ 128 * (2 * (N : ℝ) / Q) by nlinarith)).trans
        hCore.2.2.1)
    calc
      _ ≤ (S : ℝ) * S := mul_le_mul_of_nonneg_right hHbound (Nat.cast_nonneg S)
      _ ≤ (2 * x) ^ 2 := by rw [pow_two]; gcongr
      _ ≤ _ := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ x by linarith) (sq_nonneg x)]
  exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, hB, hgap₂,
    hNcap, hScap, hHScap, hpad, hTabs, hM0, habs, hx⟩

theorem wFour_padded_geometry {x μ N Q R S H t : ℝ}
    (hμlo : (1 / 10 ^ 8 : ℝ) ≤ μ) (hμhi : μ ≤ 1)
    (hB : 1 ≤ N * R) (hS : 1 ≤ S) (hT : x ^ (μ / 10000) ≤ t) (hTx : t ≤ x ^ (2 * (μ / 10000)))
    (hgeo : WFourGeometry x μ N Q R S H) :
    WFourPaddedGeometry x (N * R) S t := by
  have hx := hgeo.large
  have habs := hgeo.absorb
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hμ : 0 < μ := lt_of_lt_of_le (by norm_num) hμlo
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hx0.le _).trans hT
  have hshape : (N * R) ^ 2 * S ^ 5 ≤ x ^ (2 - (99 / 100) * μ) := by
    simpa only [mul_pow] using hgeo.shape
  have h2 : 2 ≤ x ^ (((99 / 100) * μ) / 2) :=
    (show (2 : ℝ) ≤ x ^ (μ / 100) by linarith).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hcap := skew_geometry_caps hx1 hB hS ht0 (show 0 ≤ S by linarith) le_rfl
    (show 2 * (μ / 10000) ≤ 1 / 5 by linarith) (show 0 ≤ (99 / 100) * μ by positivity)
    hTx h2 hshape
  have hpt : 2 * t ≤ x ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ x ^ (μ / 100) * x ^ (2 * (μ / 10000)) := by gcongr; linarith
      _ ≤ _ := by rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcap' := skew_geometry_caps hx1 hB hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0)
    (show 0 ≤ S by linarith) le_rfl (show 2 * (1 / 10 : ℝ) ≤ 1 / 5 by norm_num)
    (show 0 ≤ (99 / 100) * μ by positivity) (by norm_num at hpt ⊢; exact hpt) h2 hshape
  have hsC : 2 * (N * R * S) ≤ x := by linarith only [hcap.2]
  refine ⟨hcap'.1, hgeo.rounding.trans hT, hsC, ?_⟩
  calc
    _ ≤ 4 * x := by linarith only [hsC]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ x ^ (2 : ℕ) by nlinarith) hx0.le]

end

end ChenSwitch

end PartWFourBaseRange

section PartWFourDiagonalEstimate

open Finset TwinSwitch.RChenETwo Erdos287 SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenSwitch

lemma norm_positiveFreqWeight_le_one (H : ℕ) (ω : ℝ) (h : ℤ) :
    ‖positiveFreqWeight H ω h‖ ≤ 1 := by
  rw [positiveFreqWeight, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  unfold dyadPhi
  exact ⟨by linarith [freqCutoff.nonneg (x := (h:ℝ)/H), freqCutoff.le_one (x := 2*((h:ℝ)/H))],
    by linarith [freqCutoff.le_one (x := (h:ℝ)/H), freqCutoff.nonneg (x := 2*((h:ℝ)/H))]⟩

private lemma norm_cross_term_le (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) (c b : ℕ)
    (hv₁ : ‖v p.2.2‖ ≤ 1) (hv₂ : ‖v p.1.2‖ ≤ 1)
    (hg₁ : ‖g p.1.1‖ ≤ 1) (hg₂ : ‖g p.2.1‖ ≤ 1) :
    ‖wFourCrossTerm D C t f v g p c b‖ ≤ 1 := by
  unfold wFourCrossTerm
  dsimp only
  split_ifs
  · simp only [norm_mul, Complex.norm_real, RCLike.norm_conj, phaseInv, norm_eC, mul_one,
      Real.norm_of_nonneg (spectralWeight_bounds _ _).1]
    calc
      _ ≤ 1*1*(1*1)*(1*1) := by
        gcongr <;> first | exact (spectralWeight_bounds _ _).1 | exact (spectralWeight_bounds _ _).2 | assumption
      _ = (1:ℝ) := by norm_num
  · simp

/-- The zero difference in one smoothed square, before taking its real part. -/
theorem norm_smoothFourDiagonal_le (D C S H t f K : ℕ) (hS : 0 < S)
    (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hg : ∀ h ∈ positiveFreq H, ‖g h‖ ≤ 1)
    (hτ : ∀ d : ℕ, d ≤ 4*H*S → d.divisors.card ≤ K) :
    ‖smoothFourDiagonal D C S t f (positiveFreq H) v g‖ ≤
      100*(D:ℝ)*C*S*H*K := by
  let A := crossDiagonal (Icc S (2*S)) (positiveFreq H)
  have hA : (A.card:ℝ) ≤ 4*(S:ℝ)*H*K := by
    exact_mod_cast card_crossDiagonal_positive S H K hS hτ
  have hcard (F : ℕ) : (Icc 1 ⌈5*(F:ℝ)⌉₊).card = 5*F := by
    rw [show 5*(F:ℝ) = ((5*F:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast, Nat.card_Icc]
    omega
  have hpoint (p : (ℤ × ℕ) × (ℤ × ℕ)) (hp : p ∈ A) :
      ‖wFourCrossKernel D C t f v g p‖ ≤ (5*(C:ℝ))*(5*(D:ℝ)) := by
    obtain ⟨hP,hQ⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hh,hs₂⟩ := mem_product.mp hP
    obtain ⟨hk,hs₁⟩ := mem_product.mp hQ
    unfold wFourCrossKernel
    calc
      _ ≤ ∑ c ∈ Icc 1 ⌈5*(C:ℝ)⌉₊, ∑ b ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, (1:ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun b _ =>
          norm_cross_term_le _ _ t f v g p c b (hv _ hs₁) (hv _ hs₂) (hg _ hh) (hg _ hk))
      _ = _ := by simp [hcard]
  have hct : 0 ≤ (5*(C:ℝ))*(5*(D:ℝ)) := by positivity
  unfold smoothFourDiagonal
  change ‖∑ p ∈ A, _‖ ≤ _
  calc
    _ ≤ ∑ _p ∈ A, (5*(C:ℝ))*(5*(D:ℝ)) := (norm_sum_le _ _).trans (sum_le_sum hpoint)
    _ = (A.card:ℝ)*((5*(C:ℝ))*(5*(D:ℝ))) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4*(S:ℝ)*H*K)*((5*(C:ℝ))*(5*(D:ℝ))) := mul_le_mul_of_nonneg_right hA hct
    _ = _ := by ring

/-- Both smooth majorants, summed over the complementary factor and padding. -/
theorem sum_smoothFourDiagonal_le (N Q R S H K₀ : ℕ) (_hQ : 0 < Q) (hS : 0 < S)
    (T : Finset ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hg : ∀ h ∈ positiveFreq H, ‖g h‖ ≤ 1)
    (hτ : ∀ d : ℕ, d ≤ 4*H*S → d.divisors.card ≤ K₀) :
    (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v g‖ +
      ‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v g‖)) ≤
      600*(N:ℝ)^2*R^2*S^2*((N:ℝ)/Q)*(H:ℝ)*K₀*T.card := by
  let E := 300*(N:ℝ)^2*R^2*S^2*H*K₀
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : ((Icc 1 (2*N/Q)).card:ℝ) ≤ (2*(N:ℝ))/Q := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h : (((2*N/Q):ℕ):ℝ) ≤ (((2*N):ℕ):ℝ)/(Q:ℝ) := Nat.cast_div_le
    push_cast at h
    exact h
  calc
    _ ≤ ∑ _f ∈ Icc 1 (2*N/Q), ∑ _t ∈ T, E := by
      refine sum_le_sum fun f _ => sum_le_sum fun t _ => ?_
      refine (add_le_add (norm_smoothFourDiagonal_le (N*R) (N*R*S) S H t f K₀ hS v g hv hg hτ)
        (norm_smoothFourDiagonal_le (N*R) (2*(N*R*S)) S H t f K₀ hS v g hv hg hτ)).trans_eq ?_
      dsimp [E]
      push_cast
      ring
    _ = ((Icc 1 (2*N/Q)).card:ℝ)*(T.card*E) := by simp [nsmul_eq_mul]
    _ ≤ (2*(N:ℝ)/Q)*(T.card*E) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by dsimp [E]; ring

end ChenSwitch

end PartWFourDiagonalEstimate

section PartWFourDiagonalPower

open Filter Finset TwinSwitch.RChenDisp TwinSwitch.RChenETwo Erdos287 SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenSwitch

private lemma norm_cross_term_amp_le (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (p : (ℤ × ℕ) × (ℤ × ℕ)) (c b : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (hv₁ : ‖v p.2.2‖ ≤ A) (hv₂ : ‖v p.1.2‖ ≤ A)
    (hg₁ : ‖g p.1.1‖ ≤ 1) (hg₂ : ‖g p.2.1‖ ≤ 1) :
    ‖wFourCrossTerm D C t f v g p c b‖ ≤ A^2 := by
  unfold wFourCrossTerm
  dsimp only
  split_ifs
  · simp only [norm_mul, Complex.norm_real, RCLike.norm_conj, phaseInv, norm_eC, mul_one,
      Real.norm_of_nonneg (spectralWeight_bounds _ _).1]
    calc
      _ ≤ 1*1*(A*1)*(A*1) := by
        gcongr <;> first | exact (spectralWeight_bounds _ _).1 | exact (spectralWeight_bounds _ _).2
      _ = A^2 := by ring
  · simp
    positivity

/-- The zero difference in one smoothed square, before taking its real part. -/
theorem norm_smoothFourDiagonal_amp_le (D C S H t f K : ℕ) (hS : 0 < S)
    (v : ℕ → ℂ) (g : ℤ → ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ V) (hg : ∀ h ∈ positiveFreq H, ‖g h‖ ≤ 1)
    (hτ : ∀ d : ℕ, d ≤ 4*H*S → d.divisors.card ≤ K) :
    ‖smoothFourDiagonal D C S t f (positiveFreq H) v g‖ ≤
      100*(D:ℝ)*C*S*H*K*V^2 := by
  let A := crossDiagonal (Icc S (2*S)) (positiveFreq H)
  have hA : (A.card:ℝ) ≤ 4*(S:ℝ)*H*K := by
    exact_mod_cast card_crossDiagonal_positive S H K hS hτ
  have hcard (F : ℕ) : (Icc 1 ⌈5*(F:ℝ)⌉₊).card = 5*F := by
    rw [show 5*(F:ℝ) = ((5*F:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast, Nat.card_Icc]
    omega
  have hpoint (p : (ℤ × ℕ) × (ℤ × ℕ)) (hp : p ∈ A) :
      ‖wFourCrossKernel D C t f v g p‖ ≤ (5*(C:ℝ))*(5*(D:ℝ))*V^2 := by
    obtain ⟨hP,hQ⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hh,hs₂⟩ := mem_product.mp hP
    obtain ⟨hk,hs₁⟩ := mem_product.mp hQ
    unfold wFourCrossKernel
    calc
      _ ≤ ∑ c ∈ Icc 1 ⌈5*(C:ℝ)⌉₊, ∑ b ∈ Icc 1 ⌈5*(D:ℝ)⌉₊, V^2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun b _ =>
          norm_cross_term_amp_le _ _ t f v g p c b hV (hv _ hs₁) (hv _ hs₂) (hg _ hh) (hg _ hk))
      _ = _ := by simp [hcard, mul_assoc]
  have hct : 0 ≤ (5*(C:ℝ))*(5*(D:ℝ))*V^2 := by positivity
  unfold smoothFourDiagonal
  change ‖∑ p ∈ A, _‖ ≤ _
  calc
    _ ≤ ∑ _p ∈ A, (5*(C:ℝ))*(5*(D:ℝ))*V^2 := (norm_sum_le _ _).trans (sum_le_sum hpoint)
    _ = (A.card:ℝ)*((5*(C:ℝ))*(5*(D:ℝ))*V^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4*(S:ℝ)*H*K)*((5*(C:ℝ))*(5*(D:ℝ))*V^2) := mul_le_mul_of_nonneg_right hA hct
    _ = _ := by ring

/-- Both smooth majorants, summed over the complementary factor and padding. -/
theorem sum_smoothFourDiagonal_amp_le (N Q R S H K₀ : ℕ) (_hQ : 0 < Q) (hS : 0 < S)
    (T : Finset ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ V) (hg : ∀ h ∈ positiveFreq H, ‖g h‖ ≤ 1)
    (hτ : ∀ d : ℕ, d ≤ 4*H*S → d.divisors.card ≤ K₀) :
    (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v g‖ +
      ‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v g‖)) ≤
      600*(N:ℝ)^2*R^2*S^2*((N:ℝ)/Q)*(H:ℝ)*K₀*T.card*V^2 := by
  let E := 300*(N:ℝ)^2*R^2*S^2*H*K₀*V^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : ((Icc 1 (2*N/Q)).card:ℝ) ≤ (2*(N:ℝ))/Q := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h : (((2*N/Q):ℕ):ℝ) ≤ (((2*N):ℕ):ℝ)/(Q:ℝ) := Nat.cast_div_le
    push_cast at h
    exact h
  calc
    _ ≤ ∑ _f ∈ Icc 1 (2*N/Q), ∑ _t ∈ T, E := by
      refine sum_le_sum fun f _ => sum_le_sum fun t _ => ?_
      refine (add_le_add (norm_smoothFourDiagonal_amp_le (N*R) (N*R*S) S H t f K₀ hS v g hV hv hg hτ)
        (norm_smoothFourDiagonal_amp_le (N*R) (2*(N*R*S)) S H t f K₀ hS v g hV hv hg hτ)).trans_eq ?_
      dsimp [E]
      push_cast
      ring
    _ = ((Icc 1 (2*N/Q)).card:ℝ)*(T.card*E) := by simp [nsmul_eq_mul]
    _ ≤ (2*(N:ℝ)/Q)*(T.card*E) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by dsimp [E]; ring

/-- Normalize the two diagonal smooth sums under the first triply factorable
inequality. Only the divisor estimate uses the bound on the product (HS). -/
theorem wFour_diagonal_power (margin : ℝ) (hm : 0 < margin) :
    ∀ᶠ x : ℝ in atTop, ∀ {N Q R S M H : ℕ},
      0 < N → 0 < Q → 0 < S → 0 < M →
      x/3 ≤ (N:ℝ)*M → (N:ℝ)^2*R^2*S ≤ 32*x^(1-margin) →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      ((4*H*S:ℕ):ℝ) ≤ x^10 →
      ∀ (T : Finset ℕ) (v : ℕ → ℂ) (A ω : ℝ), 0 ≤ A →
      (∀ s ∈ Icc S (2*S), ‖v s‖ ≤ A) →
      (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
        ((smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re +
        (smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re)) ≤
      600*(T.card:ℝ)*A^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10)) := by
  have hδ : dispDelta margin margin = margin/10000 := min_self _
  have hp : 0 < margin/2 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (384:ℝ)),
    eventually_divisor_power_divK (j:=1) hm hm] with x hx hxlarge hτ
  intro N Q R S M H hN hQ hS hM hNM hgeom hH hu T v A ω hA hv
  have hx0 := zero_lt_one.trans_le hx
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  let K := dispK x margin margin
  let Y := dispY x margin
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hx0.le _
  have hK : (K:ℝ) ≤ 2*x^(margin/10000) := by
    have h : (K:ℝ) < x^(margin/10000)+1 := by
      dsimp [K,dispK]
      rw [hδ]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith only [h,Real.one_le_rpow hx (show 0 ≤ margin/10000 by positivity)]
  have hdiv (d : ℕ) (hd : d ≤ 4*H*S) : d.divisors.card ≤ K := by
    simpa [K] using hτ d ((Nat.cast_le.mpr hd).trans hu)
  have hratio : (N:ℝ)/Q*(H:ℝ) ≤ 192*(S:ℝ)*x^(margin/100-margin) := by
    unfold baseModulus at hH
    calc
      _ ≤ ((N:ℝ)/Q)*(2*Y*((Q:ℝ)*R^2*S^2)/M) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 2*Y*((N:ℝ)^2*R^2*S)*(S:ℝ)/((N:ℝ)*M) := by
        field_simp
      _ ≤ 2*Y*(32*x^(1-margin))*(S:ℝ)/(x/3) := by
        refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ (N:ℝ)*M)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hNM)
        gcongr
      _ = _ := by
        dsimp [Y,dispY]
        rw [show (1:ℝ)-margin = 1+(-margin) by ring,Real.rpow_add hx0,Real.rpow_one,
          show margin/100-margin = margin/100+(-margin) by ring,Real.rpow_add hx0]
        field_simp
        ring
  have hpay : (N:ℝ)/Q*(H:ℝ)*(K:ℝ) ≤ (S:ℝ)*x^(-(margin/10)) := by
    calc
      _ ≤ (192*(S:ℝ)*x^(margin/100-margin))*(2*x^(margin/10000)) :=
        mul_le_mul hratio hK (Nat.cast_nonneg _) (by positivity)
      _ = (S:ℝ)*(384*x^(margin/100-margin+margin/10000)) := by
        rw [Real.rpow_add hx0]
        ring
      _ ≤ (S:ℝ)*x^(-(margin/10)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ x^(margin/2)*x^(margin/100-margin+margin/10000) :=
            mul_le_mul_of_nonneg_right hxlarge (by positivity)
          _ ≤ _ := by
            rw [← Real.rpow_add hx0]
            exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ ∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v
        (positiveFreqWeight H ω)‖ +
      ‖smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v
        (positiveFreqWeight H ω)‖) := by
      exact sum_le_sum fun f _ => sum_le_sum fun t _ =>
        by exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ 600*(N:ℝ)^2*R^2*S^2*((N:ℝ)/Q)*(H:ℝ)*K*T.card*A^2 :=
      sum_smoothFourDiagonal_amp_le N Q R S H K hQ hS T v _ hA hv
        (fun h _ => norm_positiveFreqWeight_le_one H ω h) hdiv
    _ = (600*(T.card:ℝ)*A^2*(N:ℝ)^2*R^2*S^2)*((N:ℝ)/Q*(H:ℝ)*K) := by ring
    _ ≤ (600*(T.card:ℝ)*A^2*(N:ℝ)^2*R^2*S^2)*((S:ℝ)*x^(-(margin/10))) :=
      mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = _ := by ring

/-- The geometric hypotheses already used in the full fourth moment
suffice for the diagonal budget. -/
theorem wFour_diagonal_of_shape (margin : ℝ) (hm : 0 < margin) (hm' : margin ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {t q r s : ℝ} {N Q R S M H : ℕ},
      28/100 ≤ t → t ≤ 44/100 → ChenTriangle.TripleShape margin t q r s →
      (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M →
      (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
      1 ≤ N → 1 ≤ Q → 1 ≤ S → 1 ≤ M →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      ∀ (T : Finset ℕ) (v : ℕ → ℂ) (A ω : ℝ), 0 ≤ A →
      (∀ s ∈ Icc S (2*S), ‖v s‖ ≤ A) →
      (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
        ((smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re +
        (smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re)) ≤
      600*(T.card:ℝ)*A^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10)) := by
  filter_upwards [eventually_ge_atTop (512:ℝ),wFour_diagonal_power margin hm] with x hx h
  intro t q r s N Q R S M H ht ht' hs hN hNM hQ hR hS hn hq hs' hm₀ hH T v A ω hA hv
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hGeom : (N:ℝ)^2*R^2*S ≤ 32*x^(1-margin) := by
    calc
      _ ≤ (2*x^t)^2*(2*x^r)^2*(2*x^s) := by gcongr
      _ = 32*x^(2*t+2*r+s) := by
        rw [Real.rpow_add hx0, Real.rpow_add hx0]
        rw [show 2*t = t+t by ring, show 2*r = r+r by ring, Real.rpow_add hx0, Real.rpow_add hx0]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith [hs.diagonal])) (by norm_num)
  have hrange : q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 := by
    have hq' := hs.short
    have h₁ := hs.diagonal
    have hr' := hs.r_nonneg
    have hs'' := hs.s_nonneg
    refine ⟨by linarith,by linarith,by linarith⟩
  have hqr : (Q:ℝ) ≤ 2*x := hQ.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.1)
  have hrr : (R:ℝ) ≤ 2*x := hR.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.2.1)
  have hsr : (S:ℝ) ≤ 2*x := hS.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.2.2)
  have hY : dispY x margin ≤ x := by
    unfold dispY
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show margin/100 ≤ 1 by linarith)
  have hH' : (H:ℝ) ≤ 64*x^6 := by
    refine hH.trans ?_
    unfold baseModulus
    calc
      _ ≤ (2*dispY x margin*((Q:ℝ)*R^2*S^2)) :=
        div_le_self (by unfold dispY; positivity) (by exact_mod_cast hm₀)
      _ ≤ 2*x*(2*x*(2*x)^2*(2*x)^2) := by gcongr
      _ = _ := by ring
  have hHS : ((4*H*S:ℕ):ℝ) ≤ x^10 := by
    push_cast
    calc
      _ ≤ 4*(64*x^6)*(2*x) := by gcongr
      _ = 512*x^7 := by ring
      _ ≤ x*x^7 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  exact h hn hq hs' hm₀ hNM hGeom hH hHS T v A ω hA hv

end ChenSwitch

end PartWFourDiagonalPower

section PartWFourNormalize

open Finset
open scoped Classical

namespace ChenSwitch

lemma wFourInner_smul (S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (a : ℂ) (f b c : ℕ) :
    wFourInner S freq (fun s => a*v s) g f b c = a*wFourInner S freq v g f b c := by
  unfold wFourInner
  split_ifs with hb
  · rw [mul_sum]
    apply sum_congr rfl
    intro s _
    split_ifs
    · ring
    · rw [mul_zero]
  · rw [mul_zero]

lemma wFour_smul (N Q R S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (a : ℂ) :
    wFour N Q R S freq (fun s => a*v s) g = ‖a‖^2*wFour N Q R S freq v g := by
  unfold wFour
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [wFourInner_smul,norm_mul,mul_pow]

lemma wFour_eq_on (N Q R S : ℕ) (freq : Finset ℤ) (v₁ v₂ : ℕ → ℂ) (g : ℤ → ℂ)
    (he : ∀ s ∈ Icc S (2*S), v₁ s = v₂ s) :
    wFour N Q R S freq v₁ g = wFour N Q R S freq v₂ g := by
  unfold wFour
  apply sum_congr rfl
  intro k _
  congr 2
  unfold wFourInner
  split_ifs
  · exact sum_congr rfl fun s hs => by rw [he s hs]
  · rfl

/-- A uniform bound for unit-amplitude coefficients scales quadratically. -/
theorem wFour_le_of_unit (N Q R S : ℕ) (freq : Finset ℤ) (g : ℤ → ℂ)
    {E : ℝ} (hE : ∀ v : ℕ → ℂ, (∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) →
      wFour N Q R S freq v g ≤ E)
    (v : ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D) (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ D) :
    wFour N Q R S freq v g ≤ D^2*E := by
  by_cases hd : D = 0
  · have he (s : ℕ) (hs : s ∈ Icc S (2*S)) : v s = (0:ℂ) :=
      norm_eq_zero.mp (le_antisymm ((hv s hs).trans_eq hd) (norm_nonneg _))
    rw [wFour_eq_on N Q R S freq v (fun _ => (0:ℂ)) g he, hd]
    have h := wFour_smul N Q R S freq v g (0:ℂ)
    simp only [zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h ⊢
    exact le_of_eq h
  · have hd' : 0 < D := lt_of_le_of_ne hD (Ne.symm hd)
    let u : ℕ → ℂ := fun s => (D:ℂ)⁻¹*v s
    have hu (s : ℕ) (hs : s ∈ Icc S (2*S)) : ‖u s‖ ≤ 1 := by
      rw [show u s = v s/(D:ℂ) by dsimp [u]; ring, norm_div,Complex.norm_real,Real.norm_of_nonneg hD]
      exact (div_le_one hd').mpr (hv s hs)
    have hDC : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have he (s : ℕ) (_hs : s ∈ Icc S (2*S)) : v s = (D:ℂ)*u s := by
      dsimp [u]
      rw [← mul_assoc, mul_inv_cancel₀ hDC, one_mul]
    rw [wFour_eq_on N Q R S freq v (fun s => (D:ℂ)*u s) g he,
      wFour_smul, Complex.norm_real, Real.norm_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left (hE u hu) (sq_nonneg D)

end ChenSwitch

end PartWFourNormalize

section PartWFourCount

open Filter

namespace ChenSwitch

noncomputable section

def wFourBandCount (H S : ℕ) : ℕ :=
  ⌊Real.logb (3 / 2) (16 * (H : ℝ) * S)⌋₊ + 1

theorem wFourBandCount_cover {H S : ℕ} (hH : 0 < H) (hS : 0 < S) :
    16 * (H : ℝ) * S ≤ (3 / 2 : ℝ) ^ wFourBandCount H S := by
  have hpos : 0 < 16 * (H : ℝ) * S := by positivity
  have hlog : Real.logb (3 / 2) (16 * (H : ℝ) * S) < (wFourBandCount H S : ℝ) := by
    unfold wFourBandCount
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hh := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3 / 2) hpos).mp hlog
  simpa only [Real.rpow_natCast] using hh.le

theorem logb_floor_count_eventually (b a ε : ℝ) (hb : 1 < b) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {M : ℝ}, 1 ≤ M → M ≤ x ^ a →
      ((⌊Real.logb b M⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ ε := by
  let c := a / Real.log b + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (div_nonneg ha (Real.log_pos hb).le) zero_lt_one
  have hsmall := (isLittleO_log_rpow_atTop hε).def (inv_pos.mpr hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), hsmall] with x hx hlog hxsmall
  intro M hM hMx
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hlogM := Real.logb_le_logb_of_le hb hM0 hMx
  have hlogc : c * Real.log x ≤ x ^ ε := by
    rw [Real.norm_of_nonneg (zero_le_one.trans hlog), Real.norm_of_nonneg (by positivity)] at hxsmall
    have hh := (le_div_iff₀ hc).mp (by simpa only [div_eq_inv_mul] using hxsmall :
      Real.log x ≤ x ^ ε / c)
    simpa only [mul_comm c (Real.log x)] using hh
  calc
    _ ≤ Real.logb b M + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (Real.logb_nonneg hb hM)) 1
    _ ≤ Real.logb b (x ^ a) + 1 := by linarith
    _ ≤ c * Real.log x := by
      rw [Real.logb, Real.log_rpow hx]
      dsimp [c]
      calc
        _ = (a / Real.log b) * Real.log x + 1 := by ring
        _ ≤ _ := by linarith
    _ ≤ _ := hlogc

theorem logTwo_count_eventually (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {D : ℕ}, (D : ℝ) ≤ x ^ a →
      ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ x ^ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    logb_floor_count_eventually 2 a ε (by norm_num) ha hε] with x hx hh
  intro D hDx
  by_cases hD : D = 0
  · subst D
    simpa only [Nat.log_zero_right, zero_add, Nat.cast_one] using Real.one_le_rpow hx hε.le
  · have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
    have hEq : ⌊Real.logb 2 (D : ℝ)⌋₊ = Nat.log 2 D := Real.natFloor_logb_natCast 2 D
    simpa only [hEq] using hh hD1 hDx

theorem wFour_block_count_eventually (μ : ℝ) (hμ : 0 < μ) :
    ∀ᶠ x : ℝ in atTop, ∀ {N Q S H K : ℕ}, 0 < H → 0 < S →
      ((2 * N / Q : ℕ) : ℝ) ≤ x ^ (3 : ℝ) →
      ((2 * S : ℕ) : ℝ) ≤ x ^ (3 : ℝ) → 16 * (H : ℝ) * S ≤ x ^ (3 : ℝ) →
      16 * (H : ℝ) * S ≤ (3 / 2 : ℝ) ^ wFourBandCount H S ∧
      6 * (K : ℝ) * (Nat.log 2 (2 * N / Q) + 1 : ℕ) * (Nat.log 2 (2 * S) + 1 : ℕ) *
        wFourBandCount H S * 2 ≤ 12 * K * x ^ (μ * 5 / 100) := by
  have hε : 0 < μ / 60 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    logTwo_count_eventually 3 (μ / 60) (by norm_num) hε,
    logb_floor_count_eventually (3 / 2) 3 (μ / 60) (by norm_num) (by norm_num) hε]
    with x hx hlog hband
  intro N Q S H K hH hS hN hSx hHS
  have hH1 : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hS1 : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  have h1 : 1 ≤ 16 * (H : ℝ) * S := by nlinarith
  have hcnt : (wFourBandCount H S : ℝ) ≤ x ^ (μ / 60) := hband h1 hHS
  refine ⟨wFourBandCount_cover hH hS, ?_⟩
  calc
    _ ≤ 6 * (K : ℝ) * x ^ (μ / 60) * x ^ (μ / 60) * x ^ (μ / 60) * 2 := by
      have hN' := hlog hN
      have hS' := hlog hSx
      gcongr
    _ = 12 * K * x ^ (μ * 5 / 100) := by
      calc
        _ = 12 * K * (x ^ (μ / 60) * x ^ (μ / 60) * x ^ (μ / 60)) := by ring
        _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx,
          show μ / 60 + μ / 60 + μ / 60 = μ * 5 / 100 by ring]

end

end ChenSwitch

end PartWFourCount

section PartWFourPayment

namespace ChenSwitch

theorem wFour_combined_bound {x μ E diagonal total : ℝ} {N Q S H K : ℕ}
    (hx : 0 < x) (hE : 0 ≤ E)
    (hcount : 6 * (K : ℝ) * (Nat.log 2 (2 * N / Q) + 1 : ℕ) *
        (Nat.log 2 (2 * S) + 1 : ℕ) * wFourBandCount H S * 2 ≤
      12 * K * x ^ (μ * 5 / 100))
    (hdiag : diagonal ≤ 600 * K * E * x ^ (-(μ / 10)))
    (htotal : total ≤ diagonal +
      (6 * (K : ℝ) * (Nat.log 2 (2 * N / Q) + 1 : ℕ) *
        (Nat.log 2 (2 * S) + 1 : ℕ) * wFourBandCount H S * 2) *
        (E * x ^ (-(μ * 15 / 100)))) :
    total ≤ (612 * K) * E * x ^ (-(μ / 10)) := by
  have hfund : x ^ (μ * 5 / 100) * x ^ (-(μ * 15 / 100)) =
      x ^ (-(μ / 10)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ 600 * K * E * x ^ (-(μ / 10)) +
        (12 * K * x ^ (μ * 5 / 100)) * (E * x ^ (-(μ * 15 / 100))) :=
      htotal.trans (add_le_add hdiag (mul_le_mul_of_nonneg_right hcount (by positivity)))
    _ = 600 * K * E * x ^ (-(μ / 10)) +
        (12 * K * E) * (x ^ (μ * 5 / 100) * x ^ (-(μ * 15 / 100))) := by ring
    _ = _ := by rw [hfund]; ring

end ChenSwitch

end PartWFourPayment

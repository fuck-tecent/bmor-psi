import Conjectures.LonelyRunner.ThreeSupportRelationRanks
import Conjectures.LonelyRunner.TenOpenFaceCompression.Bad
open Finset
open scoped Classical
noncomputable section
namespace TFace
-- Coprimality is not required for the character averages in ThreeSupportRelationRanks.
-- We use the pair of distinct large periods to cancel all nonconstant modes.
lemma period_cancel {h a : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a)
    {k : ℤ} (hk : k.natAbs ≤ 29) (hz : (k:ZMod h)*(a:ZMod h)=0) : k = 0 := by
  have hz' : k • (a : ZMod h) = 0 := by simpa only [zsmul_eq_mul] using hz
  have dv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz'
  rw [ZMod.addOrderOf_coe a hh.ne'] at dv
  have hn : h / Nat.gcd h a ∣ k.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hn
  omega

theorem sep_of_sparse {h a b : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a)
    (hb : 12100<h/Nat.gcd h b)
    (hs : ∀ p q : ℤ, 0 < p.natAbs → 0 < q.natAbs → p.natAbs ≤ 29 → q.natAbs ≤ 29 →
      ¬ ((h:ℤ) ∣ p * a + q * b)) : ∀ p q : ℤ, p.natAbs ≤ 29 → q.natAbs ≤ 29 → (p:ZMod h)*a+(q:ZMod h)*b=0 → p=0 ∧ q=0 := by
  intro p q hp hq e
  by_cases h1 : p = 0
  · exact ⟨h1,period_cancel hh hb hq (by simpa [h1] using e)⟩
  by_cases h2 : q = 0
  · exact ⟨period_cancel hh ha hp (by simpa [h2] using e),h2⟩
  exfalso
  apply hs p q (Int.natAbs_pos.mpr h1) (Int.natAbs_pos.mpr h2) hp hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using e


variable {p : ℕ} [NeZero p]
open RankThree (I V poly ePhase band polyReal badInd badInd_binary inBand arcI)
def Wave (H : ℕ) (v : ZMod p) (f : ZMod p → ℝ) (m : ℝ) : Prop :=
  ∃ c : ℤ → ℂ, c 0 = (m : ℂ) ∧ ∀ l, (f l : ℂ) =
    ∑ k ∈ band H, c k * ZMod.stdAddChar ((k : ZMod p)*v*l)


lemma wave_poly {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k))
    {m : ℝ} (hm : c 0 = (m : ℂ)) (v : ZMod p) (z : ℝ) :
    Wave H v (fun l => poly H c (z + ((l*v).val : ℝ)/(p : ℝ))) m := by
  refine ⟨fun k => c k * ePhase ((k : ℝ)*z), by simp [ePhase,hm], fun l => ?_⟩
  rw [polyReal hc]
  refine sum_congr rfl fun k _ => ?_
  rw [RankThree.mode_eq_phase, mul_assoc]
  unfold ePhase
  rw [← Complex.exp_add]
  push_cast
  congr 2; ring

lemma char_total (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)


lemma freq_cancel {α : Type} (T : Finset α) (a₀ : α) (h₀ : a₀ ∈ T)
    (t : α → ZMod p) (c : α → ℂ) (hz : t a₀ = 0)
    (ht : ∀ a ∈ T, t a = 0 → a = a₀) :
    (∑ l : ZMod p, ∑ a ∈ T, c a * ZMod.stdAddChar (t a * l)) = c a₀ * p := by
  rw [sum_comm, sum_eq_single_of_mem a₀ h₀]
  · rw [← mul_sum, char_total, ite_eq_left hz]
  · intro a ha hne
    rw [← mul_sum, char_total, ite_eq_right (mt (ht a ha) hne), mul_zero]


lemma pairAvg {u w : ZMod p} {H : ℕ}
    (sep : ∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H → (a : ZMod p)*u + (b:ZMod p)*w=0 → a=0 ∧ b=0)
    {f g : ZMod p → ℝ} {m n : ℝ}
    (hf : Wave H u f m) (hg : Wave H w g n) :
    ∑ l, f l * g l = m * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u + (a.2 : ZMod p)*w
  let wt := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t wt (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := sep a b (inBand h₁) (inBand h₂) he
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, show c 0 * d 0 = wt (0,0) from rfl, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [wt,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl



omit [NeZero p] in
def X (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  z i + ((l*u i).val : ℝ)/(p : ℝ)

omit [NeZero p] in
def B (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ := badInd (X u z i l)


lemma sandwich (u : V p) (z : I → ℝ) (H K : ℕ) (hk : 1 ≤ K) (he : 10*K = H+1) :
    ∃ v q : I → ZMod p → ℝ,
      (∀ i, Wave H (u i) (v i) (1/10)) ∧
      (∀ i, Wave H (u i) (q i) (1/((H:ℝ)+1))) ∧
      ∀ l i, (B u z i l = 0 ∨ B u z i l = 1) ∧
        0 ≤ v i l ∧ v i l ≤ 1 ∧ |B u z i l - v i l| ≤ q i l := by
  obtain ⟨a,b,ha,hb,hc,-,-,h⟩ :=
    RankThree.Sandwich.1 (H+1) K hk (by omega) (-1/20)
  have hn : (K : ℝ) / ((H+1:ℕ) : ℝ) = 1/10 := by
    rw [← he]; push_cast
    have : (0:ℝ) < K := by exact_mod_cast hk
    field_simp
  refine ⟨fun i l => poly H a (X u z i l), fun i l => poly H b (X u z i l),
    fun i => wave_poly (fun k => (hc k).1) ?_ (u i) (z i),
    fun i => wave_poly (fun k => (hc k).2) ?_ (u i) (z i), fun l i => ?_⟩
  · rw [ha, ← hn]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · refine ⟨badInd_binary _, ?_⟩
    have hs := h (X u z i l)
    dsimp only [B,poly,band,ePhase]
    rw [arcI]
    rw [hn, show 1 - ((H+1:ℕ) : ℤ) = -(H:ℤ) by omega,
      show ((H+1:ℕ) : ℤ) - 1 = (H:ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs



private lemma eqbad (h a k : ℕ) [NeZero h] (φ : ℚ) :
    badInd ((φ:ℝ) + (((k:ZMod h)*(a:ZMod h)).val : ℝ)/h) =
      (bad 1 (φ + (k:ℚ)*a/h):ℝ) := by
  have eq : Int.fract ((φ:ℝ) + (((k:ZMod h)*(a:ZMod h)).val : ℝ)/h) =
      ((Int.fract (φ + (k:ℚ)*a/h) : ℚ) : ℝ) := by
    rw [← Nat.cast_mul, ZMod.val_natCast, Rat.cast_fract]
    refine Int.fract_eq_fract.mpr ⟨-((k*a / h : ℕ) : ℤ),?_⟩
    have he := congrArg (fun v : ℕ => (v:ℝ)) (Nat.mod_add_div (k*a) h)
    rw [Int.cast_neg, Int.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
    have hh : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
    field_simp
    push_cast at he
    linarith
  rw [badOne, badInd, RankThree.arcBad, eq]
  generalize Int.fract (φ + (k:ℚ)*a/h) = y
  have cmp : (1/20 < y ∧ y < 19/20) ↔ ((1:ℝ)/20 < y ∧ (y:ℝ) < 19/20) := by
    rw [← Rat.cast_lt (K := ℝ), ← Rat.cast_lt (K := ℝ) (p := y)]
    push_cast
    rfl
  simp only [cmp]
  split_ifs <;> norm_num <;> grind

theorem fourier {h a b : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a)
    (hb : 12100<h/Nat.gcd h b) (φ ψ : ℚ)
    (hs : ∀ p q : ℤ, 0 < p.natAbs → 0 < q.natAbs → p.natAbs ≤ 29 → q.natAbs ≤ 29 →
      ¬ ((h:ℤ) ∣ p * a + q * b)) :
    (h:ℤ) ≤ 1210 * ∑ k ∈ Finset.range h, bad 1 (φ + (k:ℚ)*a/h) * bad 1 (ψ + (k:ℚ)*b/h) := by
  let : NeZero h := ⟨hh.ne'⟩
  let u : V h := fun i => if i = 0 then a else b
  let z : I → ℝ := fun i => if i = 0 then φ else ψ
  obtain ⟨v,q,hv,hq,hvQ⟩ := sandwich u z 29 3 (by decide) (by decide)
  have sep : ∀ p q : ℤ, p.natAbs ≤ 29 → q.natAbs ≤ 29 →
      (p:ZMod h)*u 0+(q:ZMod h)*u 1=0 → p=0 ∧ q=0 := sep_of_sparse hh ha hb hs
  have line (l : ZMod h) : v 0 l * v 1 l - q 0 l * v 1 l - v 0 l * q 1 l ≤
      B u z 0 l * B u z 1 l := by
    have aux := RankThree.Sandwich.2 11 0 {1} (fun i => B u z i l)
      (fun i => v i l) (fun i => q i l) (by decide) (hvQ l)
    simp only [sum_singleton,filter_singleton,lt_self_iff_false,↓reduceIte,sum_empty,
      sub_zero,exists_eq_left,mem_singleton] at aux
    rw [mul_comm (v 0 l) (q 1 l)]
    refine aux.trans ?_
    rcases (hvQ l 0).1 with e|e <;> rcases (hvQ l 1).1 with f|f <;> simp [e,f]
  have bd := sum_le_sum (s := univ) (fun l _ => line l)
  rw [sum_sub_distrib,sum_sub_distrib,pairAvg sep (hv 0) (hv 1),
    pairAvg sep (hq 0) (hv 1),pairAvg sep (hv 0) (hq 1)] at bd
  have conv : (∑ l, B u z 0 l * B u z 1 l) =
      ∑ k ∈ range h, (bad 1 (φ + (k:ℚ)*a/h):ℝ) * (bad 1 (ψ + (k:ℚ)*b/h):ℝ) := by
    symm
    apply sum_bij (fun (k : ℕ) _ => (k:ZMod h))
    · simp
    · intro k hk m hm eq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk),ZMod.val_natCast_of_lt
        (mem_range.mp hm)] using congrArg ZMod.val eq
    · exact fun l _ => ⟨l.val,mem_range.mpr (ZMod.val_lt _), ZMod.natCast_zmod_val _⟩
    · intro k _
      exact congrArg₂ (· * ·) (eqbad h a k φ).symm (eqbad h b k ψ).symm
  rw [conv] at bd
  apply Int.cast_le (R := ℝ) |>.mp
  push_cast
  norm_num at bd
  linarith only [bd,show (0:ℝ)<h by exact_mod_cast hh]
end TFace

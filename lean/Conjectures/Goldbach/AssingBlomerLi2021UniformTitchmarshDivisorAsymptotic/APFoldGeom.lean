import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryChar
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Selberg

/-! Selberg's two transformations preserve an arbitrary residue restriction.
We encode the actual modulus in the argument of the test function in the
bilateral sum. After scaling it is recovered exactly on the positive lattice. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold

variable {R H s m n b : ℕ} {C V : ℝ}

def window (R s : ℕ) (A : ZMod H → Prop) (C : ℝ) : Finset ℕ :=
  (Icc 1 ⌊3*C⌋₊).filter (fun t : ℕ => s ∣ t ∧ R.Coprime t ∧ A (t:ZMod H))

def block (R s : ℕ) (σ : ℤ) (A : ZMod H → Prop) (C : ℝ) (m n : ℕ) (B : ℝ → ℂ) : ℂ :=
  ∑ t ∈ window R s A C,
    Geo.K R m (σ*n) t * B ((t:ℝ)/C) / ((t:ℝ) * Real.sqrt R : ℝ)

def wave (A : ZMod H → Prop) (C V : ℝ) (B : ℝ → ℂ) (x : ℝ) : ℂ :=
  if A (⌊V / x⌋₊ : ZMod H) then B (V / x / C) else 0

def scale (R m n : ℕ) : ℝ := 4*Real.pi*Real.sqrt ((m:ℝ)*n)/Real.sqrt R

theorem scale_pos (hr : 0 < R) (hm : 0 < m) (hn : 0 < n) : 0 < scale R m n := by
  unfold scale
  positivity

theorem wave_zero (A : ZMod H → Prop) {B : ℝ → ℂ}
    (hsupp : Function.support B ⊆ Set.Icc (1/2:ℝ) 3) (hV : 0 < V) (hC : 0 < C) :
    ∀ x < V/(3*C), wave A C V B x = 0 := by
  intro x hx
  unfold wave
  split
  · by_contra h
    have hv := hsupp h
    obtain ⟨h1,h2⟩ := Set.mem_Icc.mp hv
    rcases le_or_gt x 0 with hneg|hpos
    · have hlt := div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos hV.le hneg) hC.le
      linarith
    · have hlt := (lt_div_iff₀ (show 0 < 3*C by positivity)).mp hx
      have hge := (div_le_iff₀ hpos).mp ((div_le_iff₀ hC).mp h2)
      linarith
  · rfl

private theorem scaled_wave (A : ZMod H → Prop) (B : ℝ → ℂ) (c : ℕ)
    (hV : 0 < V) (hv : V = b * scale R m n) :
    wave A C V B (4*Real.pi*Real.sqrt ((m:ℝ)*n)/((s*c:ℕ)*Real.sqrt R)) =
    if A ((b:ZMod H) * ((s*c:ℕ):ZMod H)) then B (((s*c:ℕ):ℝ)/(C/b)) else 0 := by
  have hz : scale R m n ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact hV.ne' hv
  have h : V / (4*Real.pi*Real.sqrt ((m:ℝ)*n)/((s*c:ℕ)*Real.sqrt R)) =
      ((b * (s*c):ℕ):ℝ) := by
    rw [show 4*Real.pi*Real.sqrt ((m:ℝ)*n)/((s*c:ℕ)*Real.sqrt R) =
        scale R m n / ((s*c:ℕ):ℝ) by rw [scale, div_div, mul_comm ((s*c:ℕ):ℝ)],
      hv, Nat.cast_mul b, div_div_eq_mul_div]
    field_simp
  rw [wave, h, Nat.floor_natCast, Nat.cast_mul b, Nat.cast_mul b, div_div_eq_mul_div,
    mul_comm (b:ℝ)]

private theorem geom_term (A : ZMod H → Prop) (B : ℝ → ℂ) (σ : ℤ) (c : ℕ)
    (hsc : 0 < s*c) (hV : 0 < V) (hv : V = b * scale R m n)
    (hc : R.Coprime (s*c)) :
    geomTerm R s c σ (wave A C V B) m n =
    if A ((b:ZMod H) * ((s*c:ℕ):ZMod H)) then
      Geo.K R m (σ*n) (s*c:ℕ) * B (((s*c:ℕ):ℝ)/(C/b)) / (((s*c:ℕ):ℝ) * Real.sqrt R : ℝ)
    else 0 := by
  let inst : NeZero (s*c) := ⟨hsc.ne'⟩
  rw [geomTerm, dite_eq_left ⟨hc,hsc.ne'⟩]
  dsimp only
  rw [scaled_wave A B c hV hv]
  split
  · rw [Geo.K_nat hsc hc, kloostermanSum, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime,
      Int.cast_natCast, Int.cast_mul, Int.cast_natCast, mul_comm (B _)]
    simp only [mul_comm ((R:ZMod (s*c))⁻¹) ((σ:ZMod (s*c)) * (n:ZMod (s*c)))]
  · rw [zero_mul, zero_div]

theorem geom_block {B : ℝ → ℂ} (A : ZMod H → Prop) (σ : ℤ)
    (hs : 0 < s) (hV : 0 < V) (hv : V = b * scale R m n)
    (hC : 0 < C) (hb : 0 < b) (hB : Function.support B ⊆ Set.Icc (1/2:ℝ) 3) :
    geom R s σ (wave A C V B) m n =
    block R s σ (fun z => A ((b:ZMod H)*z)) (C/b) m n B := by
  let W := window R s (fun z => A ((b:ZMod H)*z)) (C/b)
  let E := (Icc 1 ⌊3*(C/b)⌋₊).filter (fun c => s*c ∈ W)
  have iffE (c : ℕ) : c ∈ E ↔ s*c ∈ W := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_mul_of_pos_left _ hs).trans h2⟩
  unfold geom block
  rw [tsum_eq_sum (s:=E)]
  · refine sum_bij (fun c _ => s*c) (fun c hc => (iffE c).mp hc)
      (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hs eq) ?_ ?_
    · intro t ht
      obtain ⟨c,rfl⟩ := (mem_filter.mp ht).2.1
      exact ⟨c,(iffE c).mpr ht,rfl⟩
    · intro c hc
      obtain ⟨h,_,hr,ha⟩ := mem_filter.mp ((iffE c).mp hc)
      rw [geom_term A B σ c (mem_Icc.mp h).1 hV hv hr, ite_eq_left ha]
  · intro c hc
    rw [iffE] at hc
    by_cases h : R.Coprime (s*c) ∧ s*c ≠ 0
    · have hp := Nat.pos_of_ne_zero h.2
      rw [geom_term A B σ c hp hV hv h.1]
      split
      next ha =>
        have hzero : B (((s*c:ℕ):ℝ)/(C/b)) = 0 := by
          by_contra hn
          have hu := (div_le_iff₀ (show 0 < C/b by positivity)).mp (hB hn).2
          exact hc (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_floor hu⟩,
            dvd_mul_right s c,h.1,ha⟩)
        rw [hzero,mul_zero,zero_div]
      next => rfl
    · rw [geomTerm,dite_eq_right h]

theorem product_scale {L d j : ℕ} {p : ℕ × ℕ} (h : Good R L d j p) :
    p.1 * (L * p.2) = (d*j)^2 * (sing L d j * value L d j p) := by
  have hv := value_spec h
  have hL : L.gcd d * (j * sing L d j) = L := by
    rw [sing, Nat.mul_div_cancel' h.2.2.2.2.1,cut,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hd : L.gcd d * stride L d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  calc
    _ = L * (p.1*p.2) := by ring
    _ = (L.gcd d * (j * sing L d j)) * (factor L d j * value L d j p) := by rw [hv,hL]
    _ = (L.gcd d * stride L d) * d * j^2 * (sing L d j * value L d j p) := by
      unfold factor
      ring
    _ = _ := by rw [hd]; ring

theorem block_shift {L k X : ℕ} {σ : ℤ} (A : ZMod H → Prop) {B : ℝ → ℂ}
    (hr : 0 < R) (hs : 0 < s) (hL : 0 < L) (hm : 0 < m) (hk : 0 < k) (hmX : m ≤ X)
    (hσ : |σ| = 1) (hC : 0 < C) (hB : Function.support B ⊆ Set.Icc (1/2:ℝ) 3) :
    block R s σ A C m (L*k) B =
      ∑ d ∈ Icc 1 X, ∑ j ∈ L.divisors, if Good R L d j (m,k) then
        coeff true j * block R (moduli s d j) σ (fun z => A (((d*j:ℕ):ZMod H)*z))
          (C / ((d*j:ℕ):ℝ)) (sing L d j) (value L d j (m,k)) B else 0 := by
  have hv := scale_pos hr hm (Nat.mul_pos hL hk)
  have h₀ := geom_block A σ hs hv (b:=1) (by rw [Nat.cast_one, one_mul]) hC Nat.one_pos hB
  simp only [Nat.cast_one,one_mul,div_one] at h₀
  rw [← h₀, WeakChenS1.Geo.shift hr hs hL hm hmX σ hσ (by positivity) (wave_zero A hB hv hC)]
  refine sum_congr rfl fun d hd => sum_congr rfl fun j hj => ?_
  split
  next h =>
    have hid : (m:ℝ)*(L*k:ℕ) = ((d*j:ℕ):ℝ)^2 * ((sing L d j:ℝ) * value L d j (m,k)) := by
      exact_mod_cast product_scale h
    have he : scale R m (L*k) = ((d*j:ℕ):ℝ) * scale R (sing L d j) (value L d j (m,k)) := by
      rw [scale, hid,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),scale]
      ring
    rw [geom_block A σ (moduli_pos hs d j) hv he hC
      (Nat.mul_pos (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hj)) hB]
  next => rfl

end TDAP.Fold
end

import Conjectures.Legendre.RedAExactDivisorModel.CertCurveCacheReserve
import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.GridCurve
import Conjectures.Legendre.RedAExactDivisorModel.Projection

section PartCertExtra

open Finset

namespace LegendreFloor.RedA.Cert

noncomputable section

def reserveAt (p : ProjectionData) (j h t : ℕ) : ℝ :=
  if j ≤ p.N ∧ p.K ≤ t ∧ t ≤ p.T then p.L (j+h) t else 0

def extraC (p : ProjectionData) (j h t : ℕ) : ℝ :=
  ∑ f ∈ range (p.T/p.A+1), ∑ v ∈ range (p.T+1),
    p.W f v * reserveAt p j (h+f) (t+v)

/-- Convolution against the translated reserve node values. -/
def extraB (p : ProjectionData) (j h t b : ℕ) : ℝ :=
  ∑ f ∈ range (p.T/p.A+1), ∑ v ∈ range (p.T+1),
    p.W f v * reserveAt p j (h+f) (t+v) *
      ((zBinNat j (h+f) (t+v) b : ℝ) / (nodeDen : ℝ))

theorem extra_split (p : ProjectionData) (hZ : p.Z = z) (j s h y : ℕ) :
    p.extra j s h y = extraB p j h (s+y) (s/140) -
      extraC p j h (s+y) * (p.pilot j s + 1) := by
  unfold ProjectionData.extra extraB extraC
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  have h : s + (y + v) = s + y + v := by omega
  simp only [ProjectionData.correction, h, reserveAt, hZ]
  split_ifs with hc
  · rw [z, zNat_eq_bin (by omega : s ≤ s+y+v)]
    ring
  · ring

end

end LegendreFloor.RedA.Cert

end PartCertExtra

section PartCertExtraBounds

open Finset

namespace LegendreFloor.RedA.Cert

def extraLowerIndex (f t : ℕ) : ℕ := max (126*f) (280-t)

def extraUpperIndex (f t : ℕ) : ℕ :=
  min (if f = 0 then 1 else if f = 1 then 280 else 396) (396-t)

def extraNumerator (t : ℕ) (F : ℕ → ℕ → ℕ) : ℕ :=
  sumNatIco 0 4 fun f => sumNatIco (extraLowerIndex f t) (extraUpperIndex f t) (F f)

/-- The same reserve guard used in the projection, with the confirmed curve data. -/
def reserveNat (j h t : ℕ) : ℕ :=
  if j ≤ 9 ∧ 280 ≤ t ∧ t ≤ 395 then curveReserve (j+h) t else 0

def extraCNumerator (w : ℕ → ℕ → ℕ) (j h t : ℕ) : ℕ :=
  extraNumerator t fun f v => w f v * reserveNat j (h+f) (t+v)

def extraBNumerator (w : ℕ → ℕ → ℕ) (j h t b : ℕ) : ℕ :=
  extraNumerator t fun f v =>
    w f v * reserveNat j (h+f) (t+v) * zBinNat j (h+f) (t+v) b

def extraCLo (j h t : ℕ) : ℕ := extraCNumerator highWLo j h t / RedGrid.T

def extraCHi (j h t : ℕ) : ℕ := ceilDiv (extraCNumerator highWHi j h t) RedGrid.T

def extraBLo (j h t b : ℕ) : ℕ := extraBNumerator highWLo j h t b / (RedGrid.T * nodeDen)

def extraBHi (j h t b : ℕ) : ℕ :=
  ceilDiv (extraBNumerator highWHi j h t b) (RedGrid.T * nodeDen)

private theorem extraNumerator_zero {t : ℕ} (ht : 396 ≤ t) (F : ℕ → ℕ → ℕ) :
    extraNumerator t F = 0 := by
  have h : 396-t = 0 := Nat.sub_eq_zero_of_le ht
  simp [extraNumerator, extraUpperIndex, h, sumNatIco]

theorem extraCLo_eq_zero {j h t : ℕ} (ht : 396 ≤ t) : extraCLo j h t = 0 := by
  simp [extraCLo, extraCNumerator, extraNumerator_zero ht]

theorem extraCHi_eq_zero {j h t : ℕ} (ht : 396 ≤ t) : extraCHi j h t = 0 := by
  simp [extraCHi, extraCNumerator, extraNumerator_zero ht, ceilDiv]

theorem extraBLo_eq_zero {j h t b : ℕ} (ht : 396 ≤ t) : extraBLo j h t b = 0 := by
  simp [extraBLo, extraBNumerator, extraNumerator_zero ht]

theorem extraBHi_eq_zero {j h t b : ℕ} (ht : 396 ≤ t) : extraBHi j h t b = 0 := by
  simp [extraBHi, extraBNumerator, extraNumerator_zero ht, ceilDiv]

noncomputable section

def extraRange (f t : ℕ) : Finset ℕ := Ico (extraLowerIndex f t) (extraUpperIndex f t)

private theorem extraRange_subset (f t : ℕ) : extraRange f t ⊆ range 396 := by
  intro v hv
  have hu := (mem_Ico.mp hv).2.trans_le (min_le_right _ _)
  exact mem_range.mpr (by omega)

private theorem extraRange_zero {j h t f v : ℕ} (hv : v ∈ range 396)
    (hout : v ∉ extraRange f t) :
    highW f v * ((reserveNat j (h+f) (t+v) : ℝ)/RedGrid.T) = 0 := by
  by_cases hl : t+v < 280
  · simp [reserveNat, not_le_of_gt hl]
  by_cases hu : 395 < t+v
  · simp [reserveNat, not_le_of_gt hu]
  by_cases hfv : v < 126*f
  · simp [highW_small hfv]
  have hvt : v < 396-t := by omega
  have hvl : extraLowerIndex f t ≤ v := by
    unfold extraLowerIndex
    omega
  have hvu : ¬v < extraUpperIndex f t := by
    intro he
    exact hout (mem_Ico.mpr ⟨hvl,he⟩)
  have hv' := mem_range.mp hv
  unfold extraUpperIndex at hvu
  by_cases h0 : f = 0
  · rw [h0, highW_zero]
    have h : v ≠ 0 := by subst f; simp only [ite_true] at hvu; omega
    simp [h]
  by_cases h1 : f = 1
  · rw [h1, highW_one]
    have hv' : 280 ≤ v := by simp [h1] at hvu; omega
    have he : v ∉ Ico 126 280 := by simp [mem_Ico, not_lt_of_ge hv']
    simp [gradeLimit, he]
  · simp only [h0,h1,ite_false] at hvu
    omega

private theorem cast_extraNumerator (t : ℕ) (F : ℕ → ℕ → ℕ) :
    (extraNumerator t F : ℝ) = ∑ f ∈ range 4, ∑ v ∈ extraRange f t, (F f v : ℝ) := by
  rw [extraNumerator, sumNatIco_eq, Nat.cast_sum]
  simp only [extraRange, sumNatIco_eq, Nat.cast_sum, Nat.Ico_zero_eq_range]

structure ExtraModel (p : ProjectionData) : Prop where
  degree : p.N = 9
  threshold : p.K = 280
  maximum : p.T = 395
  splitPoint : p.A = 126
  reserve_eq : ∀ j t, p.L j t = (curveReserve j t : ℝ) / (RedGrid.T : ℝ)
  weights : p.W = highW

theorem ExtraModel.reserveAt_eq {p : ProjectionData} (hp : ExtraModel p) (j h t : ℕ) :
    reserveAt p j h t = (reserveNat j h t : ℝ) / (RedGrid.T : ℝ) := by
  simp only [reserveAt, reserveNat, hp.degree, hp.threshold, hp.maximum]
  split <;> simp [hp.reserve_eq]

theorem ExtraModel.extraC_eq {p : ProjectionData} (hp : ExtraModel p) (j h t : ℕ) :
    extraC p j h t = ∑ f ∈ range 4, ∑ v ∈ extraRange f t,
      highW f v * ((reserveNat j (h+f) (t+v) : ℝ) / (RedGrid.T : ℝ)) := by
  unfold extraC
  simp only [hp.weights, hp.reserveAt_eq, hp.maximum, hp.splitPoint]
  change (∑ f ∈ range 4, ∑ v ∈ range 396,
    highW f v * ((reserveNat j (h+f) (t+v) : ℝ) / (RedGrid.T : ℝ))) = _
  apply sum_congr rfl
  intro f _
  symm
  exact sum_subset (extraRange_subset _ _) fun v hv hn => extraRange_zero hv hn

theorem ExtraModel.extraB_eq {p : ProjectionData} (hp : ExtraModel p) (j h t b : ℕ) :
    extraB p j h t b = ∑ f ∈ range 4, ∑ v ∈ extraRange f t,
      highW f v * ((reserveNat j (h+f) (t+v) : ℝ) / (RedGrid.T : ℝ)) *
        ((zBinNat j (h+f) (t+v) b : ℝ)/(nodeDen : ℝ)) := by
  unfold extraB
  simp only [hp.weights, hp.reserveAt_eq, hp.maximum, hp.splitPoint]
  change (∑ f ∈ range 4, ∑ v ∈ range 396,
    highW f v * ((reserveNat j (h+f) (t+v) : ℝ) / (RedGrid.T : ℝ)) *
      ((zBinNat j (h+f) (t+v) b : ℝ)/(nodeDen : ℝ))) = _
  apply sum_congr rfl
  intro f _
  symm
  exact sum_subset (extraRange_subset _ _) fun v hv hn => by rw [extraRange_zero hv hn, zero_mul]

private theorem curveScale_pos : (0 : ℝ) < RedGrid.T := by norm_num [RedGrid.T]

private theorem cast_extraCNumerator (w : ℕ → ℕ → ℕ) (j h t : ℕ) :
    (extraCNumerator w j h t : ℝ) / (RedGrid.T : ℝ) / (weightScale : ℝ) =
      ∑ f ∈ range 4, ∑ v ∈ extraRange f t,
          ((w f v : ℝ)/(weightScale : ℝ)) *
            ((reserveNat j (h+f) (t+v) : ℝ)/(RedGrid.T : ℝ)) := by
  rw [extraCNumerator, cast_extraNumerator]
  simp only [sum_div, Nat.cast_mul]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro v _
  ring

private theorem cast_extraBNumerator (w : ℕ → ℕ → ℕ) (j h t b : ℕ) :
    (extraBNumerator w j h t b : ℝ) / ((RedGrid.T * nodeDen : ℕ) : ℝ) / (weightScale : ℝ) =
      ∑ f ∈ range 4, ∑ v ∈ extraRange f t,
          ((w f v : ℝ)/(weightScale : ℝ)) *
            ((reserveNat j (h+f) (t+v) : ℝ)/(RedGrid.T : ℝ)) *
            ((zBinNat j (h+f) (t+v) b : ℝ)/(nodeDen : ℝ)) := by
  rw [extraBNumerator, cast_extraNumerator]
  simp only [sum_div, Nat.cast_mul]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro v _
  rw [div_mul_eq_div_div]
  ring

theorem ExtraModel.extraC_bounds {p : ProjectionData} (hp : ExtraModel p) (j h t : ℕ) :
    (extraCLo j h t : ℝ) / (weightScale : ℝ) ≤ extraC p j h t ∧
      extraC p j h t ≤ (extraCHi j h t : ℝ) / (weightScale : ℝ) := by
  rw [hp.extraC_eq]
  constructor
  · unfold extraCLo
    refine (div_le_div_of_nonneg_right Nat.cast_div_le weightScale_pos.le).trans ?_
    rw [cast_extraCNumerator]
    apply sum_le_sum
    intro f _
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right (highW_bounds f v).1
      (div_nonneg (Nat.cast_nonneg _) curveScale_pos.le)
  · unfold extraCHi
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (le_cast_ceilDiv (by norm_num [RedGrid.T] : 0 < RedGrid.T)) weightScale_pos.le)
    rw [cast_extraCNumerator]
    apply sum_le_sum
    intro f _
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right (highW_bounds f v).2
      (div_nonneg (Nat.cast_nonneg _) curveScale_pos.le)

theorem ExtraModel.extraB_bounds {p : ProjectionData} (hp : ExtraModel p) (j h t b : ℕ) :
    (extraBLo j h t b : ℝ) / (weightScale : ℝ) ≤ extraB p j h t b ∧
      extraB p j h t b ≤ (extraBHi j h t b : ℝ) / (weightScale : ℝ) := by
  rw [hp.extraB_eq]
  have hd : 0 < RedGrid.T * nodeDen := Nat.mul_pos (by norm_num [RedGrid.T]) (by norm_num [nodeDen,nodeScale])
  constructor
  · unfold extraBLo
    refine (div_le_div_of_nonneg_right Nat.cast_div_le weightScale_pos.le).trans ?_
    rw [cast_extraBNumerator]
    apply sum_le_sum
    intro f _
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (highW_bounds f v).1 (div_nonneg (Nat.cast_nonneg _) curveScale_pos.le))
      (div_nonneg (Nat.cast_nonneg _) nodeDen_pos.le)
  · unfold extraBHi
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (le_cast_ceilDiv hd) weightScale_pos.le)
    rw [cast_extraBNumerator]
    apply sum_le_sum
    intro f _
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (highW_bounds f v).2 (div_nonneg (Nat.cast_nonneg _) curveScale_pos.le))
      (div_nonneg (Nat.cast_nonneg _) nodeDen_pos.le)

end

end LegendreFloor.RedA.Cert

end PartCertExtraBounds

section PartCertExtraPack

open Finset

namespace LegendreFloor.RedA.Cert

open Pack

def extraBits : ℕ := 192

def extraPackSeq (f : ℕ → ℕ) : ℕ :=
  sumNatIco 0 396 fun i => f i <<< (extraBits*i)

def packedCorrelation (w x : ℕ → ℕ → ℕ) : ℕ :=
  sumNatIco 0 4 fun f => extraPackSeq (w f) * extraPackSeq (fun i => x f (395-i))

def correlationDigit (word t : ℕ) : ℕ :=
  digit extraBits word (395-t)

noncomputable section

open Polynomial

private noncomputable def seqPolynomial (f : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range 396, Polynomial.monomial i (f i)

private theorem seqPolynomial_coeff (f : ℕ → ℕ) (i : ℕ) :
    (seqPolynomial f).coeff i = if i < 396 then f i else 0 := by
  simp only [seqPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', mem_range]

private theorem seqPolynomial_degree (f : ℕ → ℕ) :
    (seqPolynomial f).natDegree ≤ 395 := by
  unfold seqPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact Polynomial.natDegree_monomial_le _ |>.trans (by have := mem_range.mp hi; omega)

private theorem seqPolynomial_eval (f : ℕ → ℕ) :
    (seqPolynomial f).eval (2^extraBits) = extraPackSeq f := by
  rw [extraPackSeq, sumNatIco_eq, Nat.Ico_zero_eq_range]
  simp only [seqPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Nat.shiftLeft_eq, pow_mul]

private noncomputable def corrPoly (w x : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ f ∈ range 4, seqPolynomial (w f) * seqPolynomial (fun i => x f (395-i))

private theorem corrPoly_degree (w x : ℕ → ℕ → ℕ) :
    (corrPoly w x).natDegree ≤ 790 := by
  unfold corrPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro f _
  exact Polynomial.natDegree_mul_le_of_le (seqPolynomial_degree _) (seqPolynomial_degree _)

private theorem corrPoly_eval (w x : ℕ → ℕ → ℕ) :
    (corrPoly w x).eval (2^extraBits) = packedCorrelation w x := by
  simp only [corrPoly, packedCorrelation, sumNatIco_eq, Nat.Ico_zero_eq_range,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, seqPolynomial_eval]

private theorem corrPoly_coeff (w x : ℕ → ℕ → ℕ) (k : ℕ) :
    (corrPoly w x).coeff k = ∑ f ∈ range 4, ∑ v ∈ range (k+1),
      (if v < 396 then w f v else 0) *
        (if k-v < 396 then x f (395-(k-v)) else 0) := by
  simp only [corrPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, seqPolynomial_coeff]

private theorem corrPoly_coeff_le {w x : ℕ → ℕ → ℕ}
    (hw : ∀ f < 4, ∀ v < 396, w f v ≤ 2^60)
    (hx : ∀ f < 4, ∀ t < 396, x f t ≤ 2^90)
    {k : ℕ} (hk : k < 792) : (corrPoly w x).coeff k < 2^extraBits := by
  rw [corrPoly_coeff]
  have hterm (f : ℕ) (hf : f ∈ range 4) (v : ℕ) :
      (if v < 396 then w f v else 0) *
        (if k-v < 396 then x f (395-(k-v)) else 0) ≤ (2^60)*(2^90) := by
    apply Nat.mul_le_mul
    · split
      · exact hw f (mem_range.mp hf) v ‹_›
      · exact Nat.zero_le _
    · split
      · exact hx f (mem_range.mp hf) _ (by omega)
      · exact Nat.zero_le _
  have hsum (f : ℕ) (hf : f ∈ range 4) :
      (∑ v ∈ range (k+1), (if v < 396 then w f v else 0) *
        (if k-v < 396 then x f (395-(k-v)) else 0)) ≤ 792 * ((2^60)*(2^90)) := by
    calc
      _ ≤ ∑ v ∈ range (k+1), (2^60)*(2^90) := sum_le_sum fun _ _ => hterm f hf _
      _ = (k+1) * ((2^60)*(2^90)) := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ ∑ f ∈ range 4, 792 * ((2^60)*(2^90)) := sum_le_sum hsum
    _ < _ := by norm_num [extraBits, sum_const, card_range, nsmul_eq_mul]

theorem correlationDigit_eq {w x : ℕ → ℕ → ℕ}
    (hw : ∀ f < 4, ∀ v < 396, w f v ≤ 2^60)
    (hx : ∀ f < 4, ∀ t < 396, x f t ≤ 2^90)
    {t : ℕ} (ht : t < 396) :
    correlationDigit (packedCorrelation w x) t =
      ∑ f ∈ range 4, ∑ v ∈ range (396-t), w f v * x f (t+v) := by
  have he : Holds extraBits 792 (packedCorrelation w x) (corrPoly w x).coeff := by
    refine ⟨fun k hk => corrPoly_coeff_le hw hx hk, ?_⟩
    rw [← corrPoly_eval, Polynomial.eval_eq_sum_range' (n := 792) (lt_of_le_of_lt (corrPoly_degree _ _) (by decide))]
    simp only [pow_mul]
  rw [correlationDigit, he.digit_eq (by omega), corrPoly_coeff]
  have hk : 395-t+1 = 396-t := by omega
  rw [hk]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro v hv
  have hv' := mem_range.mp hv
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 395-(395-t-v) = t+v by omega]

end

def highChoice (upper : Bool) : ℕ → ℕ → ℕ := if upper then highWHi else highWLo

def packedExtraC (upper : Bool) (j h : ℕ) : ℕ :=
  packedCorrelation (highChoice upper) fun f t => reserveNat j (h+f) t

def packedExtraB (upper : Bool) (j h b : ℕ) : ℕ :=
  packedCorrelation (highChoice upper) fun f t =>
    reserveNat j (h+f) t * zBinNat j (h+f) t b

def readExtraC (upper : Bool) (word t : ℕ) : ℕ :=
  if upper then ceilDiv (correlationDigit word t) RedGrid.T else correlationDigit word t / RedGrid.T

def readExtraB (upper : Bool) (word t : ℕ) : ℕ :=
  let d := RedGrid.T * nodeDen
  if upper then ceilDiv (correlationDigit word t) d else correlationDigit word t / d

private theorem highWLo_le_hi (f v : ℕ) : highWLo f v ≤ highWHi f v := by
  have h := (highW_bounds f v).1.trans (highW_bounds f v).2
  have hS : (0 : ℝ) < weightScale := by norm_num [weightScale]
  rw [div_le_div_iff_of_pos_right hS] at h
  exact_mod_cast h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000000 in
private theorem highWLimb : ∀ (f : Fin 4) (v : Fin 396), highWHi f v ≤ 2^60 := by decide

private theorem highChoice_le (upper : Bool) {f v : ℕ} (hf : f < 4) (hv : v < 396) :
    highChoice upper f v ≤ 2^60 := by
  have h := highWLimb ⟨f,hf⟩ ⟨v,hv⟩
  cases upper
  · exact (highWLo_le_hi f v).trans h
  · exact h

private theorem highChoice_small (upper : Bool) {f v : ℕ} (hv : v < 126*f) :
    highChoice upper f v = 0 := by
  have hh := highWHi_small hv
  cases upper
  · exact Nat.eq_zero_of_le_zero (hh ▸ highWLo_le_hi f v)
  · exact hh

private theorem highChoice_zeroOutside (upper : Bool) {f v : ℕ}
    (hv : (f = 0 ∧ 0 < v) ∨ (f = 1 ∧ 280 ≤ v)) : highChoice upper f v = 0 := by
  have h : highWHi f v = 0 := by
    rcases hv with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
    · simp [highWHi, Nat.ne_of_gt hv]
    · simp [highWHi, wiHi, not_lt_of_ge hv]
  cases upper
  · exact Nat.eq_zero_of_le_zero (h ▸ highWLo_le_hi f v)
  · exact h

private theorem reserveNat_le (j h t : ℕ) : reserveNat j h t ≤ 2^38 := by
  unfold reserveNat
  split
  · exact curveReserve_le_constant _ _
  · exact Nat.zero_le _

private theorem extraRange_subset_short {f t : ℕ} :
    extraRange f t ⊆ range (396-t) := by
  intro v hv
  exact mem_range.mpr ((mem_Ico.mp hv).2.trans_le (min_le_right _ _))

private theorem extraChoice_zero {j h t f v : ℕ} (upper : Bool) (hv : v ∈ range (396-t))
    (hout : v ∉ extraRange f t) :
    highChoice upper f v * reserveNat j (h+f) (t+v) = 0 := by
  by_cases hl : t+v < 280
  · simp [reserveNat, not_le_of_gt hl]
  by_cases hfv : v < 126*f
  · simp [highChoice_small upper hfv]
  have hvt := mem_range.mp hv
  have hvl : extraLowerIndex f t ≤ v := by
    unfold extraLowerIndex
    omega
  have hvu : ¬v < extraUpperIndex f t := by
    intro he
    exact hout (mem_Ico.mpr ⟨hvl,he⟩)
  unfold extraUpperIndex at hvu
  by_cases h0 : f = 0
  · have h : 0 < v := by subst f; simp only [ite_true] at hvu; omega
    rw [highChoice_zeroOutside upper (Or.inl ⟨h0,h⟩), zero_mul]
  by_cases h1 : f = 1
  · have h : 280 ≤ v := by simp [h1] at hvu; omega
    rw [highChoice_zeroOutside upper (Or.inr ⟨h1,h⟩), zero_mul]
  · simp only [h0,h1,ite_false] at hvu
    omega

private theorem extraNumerator_eq_full {j h : ℕ} (upper : Bool) (t : ℕ)
    (g : ℕ → ℕ → ℕ) :
    extraNumerator t (fun f v => highChoice upper f v * reserveNat j (h+f) (t+v) * g f (t+v)) =
    ∑ f ∈ range 4, ∑ v ∈ range (396-t), highChoice upper f v * reserveNat j (h+f) (t+v) * g f (t+v) := by
  rw [extraNumerator, sumNatIco_eq, Nat.Ico_zero_eq_range]
  apply sum_congr rfl
  intro f _
  rw [sumNatIco_eq]
  exact sum_subset extraRange_subset_short fun v hv hout => by
    rw [extraChoice_zero upper hv hout, zero_mul]

theorem packedExtraC_eq (upper : Bool) {j h t : ℕ} (ht : t < 396) :
    correlationDigit (packedExtraC upper j h) t = extraCNumerator (highChoice upper) j h t := by
  rw [packedExtraC, correlationDigit_eq (fun _ hf _ hv => highChoice_le upper hf hv)
    (fun f _ v _ => (reserveNat_le j (h+f) v).trans (by decide)) ht]
  simpa only [extraCNumerator, mul_one] using (extraNumerator_eq_full (j := j) (h := h) upper t (fun _ _ => 1)).symm

theorem packedExtraB_eq (upper : Bool) {j h t b : ℕ} (ht : t < 396) :
    correlationDigit (packedExtraB upper j h b) t = extraBNumerator (highChoice upper) j h t b := by
  rw [packedExtraB, correlationDigit_eq (fun _ hf _ hv => highChoice_le upper hf hv) ?_ ht]
  · simpa only [extraBNumerator, Nat.mul_assoc] using
      (extraNumerator_eq_full (j := j) (h := h) upper t (fun f v => zBinNat j (h+f) v b)).symm
  · intro f _ v _
    exact (Nat.mul_le_mul (reserveNat_le j (h+f) v) (zBinNat_le j (h+f) v b)).trans
      (by decide : 2^38 * (2 * nodeDen) ≤ 2^90)

theorem readExtraCLo_eq {j h t : ℕ} (ht : t < 396) :
    readExtraC false (packedExtraC false j h) t = extraCLo j h t := by
  simp only [readExtraC, Bool.false_eq_true, ite_false, packedExtraC_eq _ ht, extraCLo, highChoice]

theorem readExtraCHi_eq {j h t : ℕ} (ht : t < 396) :
    readExtraC true (packedExtraC true j h) t = extraCHi j h t := by
  simp only [readExtraC, ite_true, packedExtraC_eq _ ht, extraCHi, highChoice]

theorem readExtraBLo_eq {j h t b : ℕ} (ht : t < 396) :
    readExtraB false (packedExtraB false j h b) t = extraBLo j h t b := by
  simp only [readExtraB, Bool.false_eq_true, ite_false, packedExtraB_eq _ ht, extraBLo, highChoice]

theorem readExtraBHi_eq {j h t b : ℕ} (ht : t < 396) :
    readExtraB true (packedExtraB true j h b) t = extraBHi j h t b := by
  simp only [readExtraB, ite_true, packedExtraB_eq _ ht, extraBHi, highChoice]

end LegendreFloor.RedA.Cert

end PartCertExtraPack

section PartCertExtraCache

open Finset

namespace LegendreFloor.RedA.Cert

def packedHighWeight (upper : Bool) (f : ℕ) : ℕ :=
  extraPackSeq (highChoice upper f)

def highWeightCache (upper : Bool) : Array ℕ :=
  (Array.range 4).map (packedHighWeight upper)

def readHighWeight (word : Array ℕ) (f : ℕ) : ℕ :=
  word[f]?.getD 0

theorem readHighWeight_eq (upper : Bool) {f : ℕ} (hf : f < 4) :
    readHighWeight (highWeightCache upper) f = packedHighWeight upper f := by
  have hindex : (Array.range 4)[f]? = some f := by
    exact (Array.getElem?_range (n := 4) (i := f)).trans (ite_eq_left hf)
  unfold readHighWeight highWeightCache
  rw [Array.getElem?_map, hindex, Option.map_some, Option.getD_some]

def fastReserveNat (j h t : ℕ) : ℕ :=
  if j ≤ 9 ∧ 280 ≤ t ∧ t ≤ 395 then fastReserve (j+h) t else 0

theorem fastReserveNat_eq (j h t : ℕ) : fastReserveNat j h t = reserveNat j h t := by
  simp only [fastReserveNat, reserveNat, fastReserve_eq]

def extraWith (high : Array ℕ) (x : ℕ → ℕ → ℕ) : ℕ :=
  sumNatIco 0 4 fun f => readHighWeight high f * extraPackSeq (fun i => x f (395-i))

def packedExtraCWith (high : Array ℕ) (j h : ℕ) : ℕ :=
  extraWith high fun f t => fastReserveNat j (h+f) t

def packedExtraBWith (high : Array ℕ) (j h b : ℕ) : ℕ :=
  extraWith high fun f t => fastReserveNat j (h+f) t * zBinNat j (h+f) t b

theorem extraWith_eq (upper : Bool) (x : ℕ → ℕ → ℕ) :
    extraWith (highWeightCache upper) x = packedCorrelation (highChoice upper) x := by
  simp only [extraWith, packedCorrelation, sumNatIco_eq, Nat.Ico_zero_eq_range]
  exact sum_congr rfl fun f hf => by rw [readHighWeight_eq upper (mem_range.mp hf), packedHighWeight]

theorem packedExtraCWith_eq (upper : Bool) (j h : ℕ) :
    packedExtraCWith (highWeightCache upper) j h = packedExtraC upper j h := by
  rw [packedExtraCWith, extraWith_eq]
  simp only [fastReserveNat_eq, packedExtraC]

theorem packedExtraBWith_eq (upper : Bool) (j h b : ℕ) :
    packedExtraBWith (highWeightCache upper) j h b = packedExtraB upper j h b := by
  rw [packedExtraBWith, extraWith_eq]
  simp only [fastReserveNat_eq, packedExtraB]

end LegendreFloor.RedA.Cert

end PartCertExtraCache

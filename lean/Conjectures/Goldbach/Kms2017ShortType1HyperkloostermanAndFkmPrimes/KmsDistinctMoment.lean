import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsShiftBound

/- Discard all repeated indices at a total cost bounded by a multiple of
q B⁴. On the distinct part, subtract the constant Fourier mode before
completing the interval. Its coefficient is then exactly S / q. -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace KmsFkm.Shift

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def pairs (B : ℕ) := range B ×ˢ range B

def boxes (B : ℕ) := pairs B ×ˢ pairs B

lemma pairs_card (B : ℕ) : (pairs B).card = B ^ 2 := by
  rw [pairs, card_product, card_range, sq]

lemma boxes_card (B : ℕ) : (boxes B).card = B ^ 4 := by
  rw [boxes, card_product, pairs_card]; ring

def quad (f : ℕ → ℂ) (b : Quad) : ℂ :=
  (f b.1.1 * f b.1.2) * conj (f b.2.1 * f b.2.2)

lemma quad_product (f g : ℕ → ℂ) (b : Quad) :
    quad (fun i => f i * g i) b = quad f b * quad g b := by
  simp only [quad, map_mul]
  ring

lemma norm_quad (f : ℕ → ℂ) (b : Quad) :
    ‖quad f b‖ = (‖f b.1.1‖ * ‖f b.1.2‖) * (‖f b.2.1‖ * ‖f b.2.2‖) := by
  simp only [quad, norm_mul, RCLike.norm_conj]

end KmsFkm.Shift

end

open Finset Fkm2014Kl KcSqrtLogInterval KcSqrtLogCutoff
open scoped ComplexConjugate
noncomputable section
namespace KmsFkm.Shift

variable {q B : ℕ} [Fact q.Prime] [NeZero B]

def corr (k q : ℕ) [Fact q.Prime] (c : ZMod q) (b : Quad) (s : ZMod q) :=
  ∑ x : ZMod q, quad (fun u => traceKl k q (x + c * s * u)) b

def incomplete (k q : ℕ) [Fact q.Prime] (c : ZMod q) (S : ℕ) (b : Quad) :=
  ∑ s ∈ Icc 1 S, corr k q c b (s : ZMod q)

def full (k q : ℕ) [Fact q.Prime] (c : ZMod q) (b : Quad) (u₀ : ZMod q) :=
  additiveSum (fun s => if s = 0 then 0 else corr k q c b s) u₀

def phase (h : ZMod B) (u : ℕ) := ZMod.stdAddChar (h * (u : ZMod B))

lemma quad_phase_norm (h : ZMod B) (b : Quad) : ‖quad (phase h) b‖ = 1 := by
  simp only [norm_quad, phase, stdAddChar_norm, mul_one]

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift

variable {k q S : ℕ} [Fact q.Prime] {c : ZMod q} {b : Quad}

lemma incomplete_full (hS : S < q) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ u : ZMod q, ‖full k q c b u‖ ≤ D) :
    ‖incomplete k q c S b‖ ≤ D * (3 + 2 * Real.log (q : ℝ)) := by
  let f : ZMod q → ℂ := fun s => if s = 0 then 0 else corr k q c b s
  have hv := completed_interval 1 (S + 1) hS f hD h
  have he : incomplete k q c S b = ∑ s ∈ Ico 1 (S + 1), f (s : ZMod q) := by
    rw [incomplete, show Icc 1 S = Ico 1 (S + 1) by ext i; simp only [mem_Icc, mem_Ico]; omega]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hs
    have hn : (s : ZMod q) ≠ 0 := by
      intro hz
      have ht := ZMod.val_natCast_of_lt (show s < q by omega)
      rw [hz, ZMod.val_zero] at ht
      omega
    exact (ite_eq_right hn).symm
  rwa [he]

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift

lemma two_costs {B S q C L : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hs : S ≤ B ^ 2) (hb : B ^ 2 ≤ 4 * q) :
    C * B ^ 3 * (S * (C * Real.sqrt q)) +
      B ^ 4 * (C * q * L) ≤
      (2 * C ^ 2 + C * L) * q * B ^ 4 := by
  have hb' : B ≤ 2 * Real.sqrt q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hq]
    norm_num
    exact hb
  have h2 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C ^ 2 * B ^ 3 * Real.sqrt q)
  have h3 := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ C ^ 2 * B ^ 4 * Real.sqrt q)
  have h4 : 2 * Real.sqrt q * (C ^ 2 * B ^ 4 * Real.sqrt q) = 2 * C ^ 2 * B ^ 4 * q := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hq]
    ring
  rw [h4] at h3
  linarith

end KmsFkm.Shift

end

open Finset
open scoped ComplexConjugate
noncomputable section
namespace KmsFkm.Shift

/-- No two of the four indices agree. -/
def separate (b : Quad) : Prop :=
  b.1.1 ≠ b.1.2 ∧ b.2.1 ≠ b.2.2 ∧ b.1.1 ≠ b.2.1 ∧ b.1.1 ≠ b.2.2 ∧
    b.1.2 ≠ b.2.1 ∧ b.1.2 ≠ b.2.2

instance (b : Quad) : Decidable (separate b) := by unfold separate; infer_instance

def distinctBoxes (B : ℕ) := (boxes B).filter separate

namespace Separation

def edge (f : ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then 0 else f p.1 * f p.2

def hit (f : ℕ → ℂ) (p : ℕ × ℕ) (i : ℕ) : ℂ :=
  (if i = p.1 then edge f p else 0) + (if i = p.2 then edge f p else 0)

def dot (z w : ℂ) : ℝ := (z * conj w).re

lemma dot_self (z : ℂ) : dot z z = ‖z‖ ^ 2 := by
  rw [dot, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma dot_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ x ∈ s, ∑ y ∈ s, dot (f x) (f y)) = ‖∑ x ∈ s, f x‖ ^ 2 := by
  simp only [← dot_self, dot, map_sum, sum_mul_sum, Complex.re_sum]

lemma incidence {B : ℕ} (f : ℕ → ℂ) (p t : ℕ × ℕ) (hp : p ∈ pairs B) :
    (∑ i ∈ range B, dot (hit f p i) (hit f t i)) =
    dot (edge f p) (hit f t p.1) + dot (edge f p) (hit f t p.2) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  simp only [dot, hit, add_mul, ite_mul, zero_mul, Complex.add_re, apply_ite Complex.re,
    Complex.zero_re, sum_add_distrib, sum_ite_eq', h₁, h₂, ite_true]

lemma edge_le {B : ℕ} (f : ℕ → ℂ) (p t : ℕ × ℕ) (hp : p ∈ pairs B) :
    dot (edge f p) (edge f t) ≤
      (if separate (p,t) then (quad f (p,t)).re else 0) +
      ∑ i ∈ range B, dot (hit f p i) (hit f t i) := by
  rw [incidence f p t hp]
  obtain ⟨i,j⟩ := p
  obtain ⟨r,s⟩ := t
  by_cases h : i = j
  · simp [h, separate, edge, dot]
  by_cases g : r = s
  · simp [g, separate, hit, edge, dot]
  by_cases hir : i = r
  · subst r
    by_cases hjs : j = s
    · subst s
      simp [separate, hit, h, Ne.symm h, dot_self]
    · simp [separate, hit, h, Ne.symm h, g, hjs, dot]
  by_cases his : i = s
  · subst s
    by_cases hjr : j = r
    · subst r
      have he : edge f (i,j) = edge f (j,i) := by simp [edge, h, Ne.symm h, mul_comm]
      simp [separate, hit, h, Ne.symm h, he, dot_self]
    · simp [separate, hit, h, Ne.symm h, hir, hjr, dot]
  by_cases hjr : j = r
  · subst r
    simp [separate, hit, hir, his, g, dot]
  by_cases hjs : j = s
  · subst s
    simp [separate, hit, h, hir, hjr, dot]
  simp [separate, hit, edge, h, g, hir, his, hjr, hjs, dot, quad]

lemma edge_sum (f : ℕ → ℂ) (B : ℕ) :
    (∑ p ∈ pairs B, edge f p) =
      (∑ i ∈ range B, f i) ^ 2 - ∑ i ∈ range B, f i ^ 2 := by
  have e (i j : ℕ) : edge f (i,j) = f i * f j - if j = i then f i ^ 2 else 0 := by
    by_cases h : i = j
    · simp [edge, h, sq]
    simp [edge, h, Ne.symm h]
  rw [pairs, sum_product, sq, sum_mul_sum]
  simp only [e, sum_sub_distrib, sum_ite_eq']
  exact congrArg (_ - ·) (sum_congr rfl fun _ hi => ite_eq_left hi)

lemma hit_sum (f : ℕ → ℂ) {B i : ℕ} (hi : i ∈ range B) :
    (∑ p ∈ pairs B, hit f p i) = 2 * (f i * ((∑ j ∈ range B, f j) - f i)) := by
  have he : (∑ j ∈ range B, edge f (i,j)) = f i * ((∑ j ∈ range B, f j) - f i) := by
    have hd : (∑ j ∈ range B, if i = j then f i * f j else 0) = f i * f i := by
      rw [sum_ite_eq, ite_eq_left hi]
    rw [mul_sub, mul_sum, ← hd, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [edge, h]
  rw [pairs, sum_product]
  simp only [hit, sum_add_distrib]
  conv_lhs => lhs; rw [sum_comm]
  simp only [sum_ite_eq, hi, ite_true]
  rw [two_mul, ← he]
  congr 1
  exact sum_congr rfl fun j _ => by
    by_cases h : i = j
    · simp [h]
    simp [edge, h, Ne.symm h, mul_comm]

lemma edge_square_le (f : ℕ → ℂ) (B : ℕ) :
    ‖∑ p ∈ pairs B, edge f p‖ ^ 2 ≤
      (∑ b ∈ distinctBoxes B, (quad f b).re) +
      ∑ i ∈ range B, ‖∑ p ∈ pairs B, hit f p i‖ ^ 2 := by
  rw [← dot_sum]
  refine (sum_le_sum fun p hp => sum_le_sum fun t _ => edge_le f p t hp).trans_eq ?_
  simp only [sum_add_distrib, distinctBoxes, sum_filter, boxes, sum_product]
  congr 1
  simp only [← dot_sum]
  rw [sum_comm (s := range B)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma scalar_bound {L K X T W D : ℝ} (hL : 0 ≤ L) (hl : K ^ 2 ≤ L)
    (hX : X ^ 2 ≤ T + L) (hT : T ^ 2 ≤ D + W)
    (hW : W ≤ 4 * L * (X + K) ^ 2) :
    X ^ 4 ≤ 4 * D + 292 * L ^ 2 := by
  have ht : X ^ 4 ≤ (T + L) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hX 2
  have hw : W ≤ 8 * L * X ^ 2 + 8 * L ^ 2 := by
    linarith [mul_nonneg hL (sq_nonneg (X - K)), mul_le_mul_of_nonneg_left hl hL]
  linarith [sq_nonneg (T - L), sq_nonneg (X ^ 2 - 16 * L)]

/-- The repeated-index terms of the fourth power cost at most a constant times
    the square of the diagonal mass, after absorbing part of the fourth power. -/
lemma separate_fourth {B : ℕ} (hB : 1 ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (f : ℕ → ℂ) (hf : ∀ i ∈ range B, ‖f i‖ ≤ K) :
    ‖∑ i ∈ range B, f i‖ ^ 4 ≤
      4 * (∑ b ∈ distinctBoxes B, (quad f b).re) + 292 * ((B : ℝ) * K ^ 2) ^ 2 := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine scalar_bound (by positivity) (le_mul_of_one_le_left (sq_nonneg _) hb)
    ?_ (edge_square_le f B) ?_
  · rw [edge_sum, ← norm_pow]
    have hg : ‖∑ i ∈ range B, f i ^ 2‖ ≤ (B : ℝ) * K ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => K ^ 2) fun i hi => ?_).trans_eq ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2
      rw [sum_const, card_range, nsmul_eq_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl hg)
  · refine (sum_le_sum (g := fun _ => (2 * (K * (‖∑ j ∈ range B, f j‖ + K))) ^ 2)
      fun i hi => ?_).trans_eq ?_
    · rw [hit_sum _ hi, norm_mul, norm_mul, Complex.norm_ofNat]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul (hf i hi)
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hf i hi))) (norm_nonneg _) hK)
            (by norm_num)) 2
    rw [sum_const, card_range, nsmul_eq_mul]
    ring

end Separation

end KmsFkm.Shift

end

open Finset Fkm2014Kl KcSqrtLogInterval KcSqrtLogCutoff
open scoped ComplexConjugate
noncomputable section
namespace KmsFkm.Shift

open Separation
variable {k q B : ℕ} [Fact q.Prime] [NeZero B]

lemma local_separate (hk : 1 ≤ k) (c : ZMod q) (s : ℕ) (h : ZMod B) :
    localFourth k q c s h ≤
      4 * ∑ b ∈ distinctBoxes B, (corr k q c b (s : ZMod q) * quad (phase h) b).re
      + (q : ℝ) * (292 * ((B : ℝ) * (k : ℝ) ^ 2) ^ 2) := by
  let f := fun (x : ZMod q) (i : ℕ) => line k q c s x i * phase h i
  have hf (x : ZMod q) (i : ℕ) (_ : i ∈ range B) : ‖f x i‖ ≤ (k : ℝ) := by
    rw [show f x i = _ from rfl, norm_mul, phase, stdAddChar_norm, mul_one]
    exact traceKl_bound hk _
  refine (sum_le_sum (s := (univ : Finset (ZMod q)))
    fun x _ => separate_fourth (NeZero.pos B) (Nat.cast_nonneg k) (f x) (hf x)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [sum_comm]
  simp only [corr, sum_mul, Complex.re_sum]
  refine congrArg (· + _) (congrArg (4 * ·) ?_)
  exact sum_congr rfl fun b _ => sum_congr rfl fun x _ =>
    congrArg Complex.re (quad_product (line k q c s x) (phase h) b)

def separatedSum (k q : ℕ) [Fact q.Prime] (c : ZMod q) (S : ℕ) (h : ZMod B) : ℝ :=
  ∑ b ∈ distinctBoxes B, (incomplete k q c S b * quad (phase h) b).re

lemma moment_separate (hk : 1 ≤ k) (c : ZMod q) {S : ℕ} (hS : S ≤ B ^ 2) (h : ZMod B) :
    moment k q c S h ≤ 4 * separatedSum k q c S h +
      292 * (k : ℝ) ^ 4 * q * (B : ℝ) ^ 4 := by
  refine (sum_le_sum (s := Icc 1 S) fun s _ => local_separate hk c s h).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    simp only [separatedSum, incomplete, sum_mul, Complex.re_sum, le_refl]
  · have hs : (S : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hS
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

/-- Signed form. Cancellation across distinct tuples is permitted. -/
def SeparatedInput (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P : ℝ, 0 < P ∧
    ∀ (q : ℕ) [Fact q.Prime] (c : ZMod q), c ≠ 0 →
    ∀ (B : ℕ) [NeZero B] (S : ℕ), B ≤ q → B ^ 2 ≤ 4 * q → S < q → S ≤ B ^ 2 →
    ∀ h : ZMod B, separatedSum k q c S h ≤ P * (q : ℝ) ^ δ * q * (B : ℝ) ^ 4

lemma moment_of_separated (hk : 1 ≤ k) (H : SeparatedInput k) : ShortFourth k := by
  intro δ hδ
  obtain ⟨P,hp,h⟩ := H δ hδ
  refine ⟨4 * P + 292 * (k : ℝ) ^ 4, by positivity, ?_⟩
  intro q _ c hc B _ S hB hsq hS hs u
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  refine (moment_separate hk c hs u).trans ?_
  have h1 := h q c hc B S hB hsq hS hs u
  have h2 := le_mul_of_one_le_right
    (by positivity : 0 ≤ 292 * (k : ℝ) ^ 4 * q * (B : ℝ) ^ 4)
    (Real.one_le_rpow hq hδ.le)
  linarith

theorem typeOne_of_separated (hk : 1 ≤ k) (H : SeparatedInput k)
    {ε : ℝ} (he : 0 < ε) : TypeOne k ε :=
  typeOne_of_moment (moment_of_separated hk H) he

lemma separated_abs (k : ℕ) (c : ZMod q) (S : ℕ) (h : ZMod B) :
    separatedSum k q c S h ≤ ∑ b ∈ distinctBoxes B, ‖incomplete k q c S b‖ := by
  refine sum_le_sum fun b _ => (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, quad_phase_norm, mul_one]

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift
variable {k q S : ℕ} [Fact q.Prime] {c : ZMod q} {b : Quad}

lemma subtract_mean (f : ZMod q → ℂ) (u : ZMod q) :
    additiveSum (fun x => f x - additiveSum f 0 / q) u =
      if u = 0 then 0 else additiveSum f u := by
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp only [additiveSum,sub_mul,sum_sub_distrib,← mul_sum, Fkm2014Kl.orth_zmod]
  by_cases hu : u = 0
  · rw [hu,ite_eq_left rfl,div_mul_cancel₀ _ hp,sub_self,ite_eq_left rfl]
  rw [ite_eq_right hu,ite_eq_right hu,mul_zero,sub_zero]

lemma incomplete_frequency (hS : S < q) {D E : ℝ} (hD : 0 ≤ D)
    (hz : ‖full k q c b 0‖ ≤ E * q)
    (hu : ∀ u : ZMod q, u ≠ 0 → ‖full k q c b u‖ ≤ D) :
    ‖incomplete k q c S b‖ ≤ (S:ℝ) * E + D * (3 + 2 * Real.log (q:ℝ)) := by
  let f : ZMod q → ℂ := fun s => if s = 0 then 0 else corr k q c b s
  let μ := additiveSum f 0 / q
  have hμ : ‖μ‖ ≤ E := by
    have hp : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    rw [show μ = _ from rfl,norm_div,Complex.norm_natCast,div_le_iff₀ hp]
    exact hz
  have h (u : ZMod q) : ‖additiveSum (fun x => f x - μ) u‖ ≤ D := by
    rw [show μ = _ from rfl,subtract_mean]
    split
    · rwa [norm_zero]
    exact hu u (by assumption)
  have he : incomplete k q c S b = (S:ℂ) * μ +
      ∑ s ∈ Ico 1 (S+1), (f (s : ZMod q) - μ) := by
    rw [sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,add_sub_cancel,
      incomplete,show Icc 1 S = Ico 1 (S+1) by
        ext i; simp only [mem_Icc,mem_Ico]; omega]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hs
    have hn : (s : ZMod q) ≠ 0 := by
      intro hz'
      have ht := ZMod.val_natCast_of_lt (show s < q by omega)
      rw [hz', ZMod.val_zero] at ht
      omega
    exact (ite_eq_right hn).symm
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (completed_interval 1 (S+1) hS (fun x => f x - μ) hD h))
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hμ (by positivity)
end KmsFkm.Shift

end

import Conjectures.Goldbach.Hx1454MeanSquare.Part001
import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GraphBounds -/
section
namespace HXMS19.GraphBounds

open scoped Classical

variable {V A : Type*}

structure Path (V A : Type*) where
  x : V
  z : V
  y : V
  s : A
  t : A
  l : A
  f : A

abbrev Row (V A : Type*) := V → Finset (V × A × A)

def InRow (out : Row V A) (p : Path V A) : Prop :=
  (p.z, p.s, p.t) ∈ out p.x ∧ (p.x, p.t, p.s) ∈ out p.z ∧
  (p.y, p.l, p.f) ∈ out p.z ∧ (p.z, p.f, p.l) ∈ out p.y

def Separated (p : Path V A) : Prop :=
  p.s ≠ p.t ∧ p.l ≠ p.f ∧ p.s ≠ p.f ∧ p.l ≠ p.t

def Compatible (p q : Path V A) : Prop :=
  p.s ≠ q.s ∧ p.t ≠ q.t ∧ p.l ≠ q.l ∧ p.f ≠ q.f

noncomputable def between (out : Row V A) (x y : V) : Finset (Path V A) :=
  let pairs := ((out x) ×ˢ (out y)).filter fun e => e.1.1 = e.2.1
  let paths := pairs.image fun e =>
    (⟨x, e.1.1, y, e.1.2.1, e.1.2.2, e.2.2.2, e.2.2.1⟩ : Path V A)
  paths.filter fun p => InRow out p ∧ Separated p

lemma mem_between {out : Row V A} {p : Path V A} (h : InRow out p) (k : Separated p) :
    p ∈ between out p.x p.y := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, h, k⟩
  apply Finset.mem_image.mpr
  refine ⟨((p.z, p.s, p.t), (p.z, p.f, p.l)), ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2.2⟩, rfl⟩

noncomputable def sameEnds (P : Finset (Path V A)) (p : Path V A) : Finset (Path V A) :=
  P.filter fun q => p.x = q.x ∧ p.y = q.y

noncomputable def through (P : Finset (Path V A)) (z : V) : Finset (Path V A) :=
  P.filter fun p => p.z = z

def viaX (p q : Path V A) : Path V A :=
  ⟨p.z, p.x, q.z, p.t, p.s, q.s, q.t⟩

def viaY (p q : Path V A) : Path V A :=
  ⟨p.z, p.y, q.z, p.l, p.f, q.f, q.l⟩

lemma rotate_mem {out : Row V A} {p q : Path V A}
    (hp : InRow out p) (hq : InRow out q)
    (sp : Separated p) (sq : Separated q)
    (hx : p.x = q.x) (hy : p.y = q.y) (k : Compatible p q) :
    viaX p q ∈ between out p.z q.z ∧ viaY p q ∈ between out p.z q.z := by
  rcases hp with ⟨a, b, c, d⟩
  rcases hq with ⟨a', b', c', d'⟩
  rw [← hx] at a' b'
  rw [← hy] at c' d'
  constructor
  · exact mem_between (p := viaX p q) ⟨b, a, a', b'⟩
      ⟨sp.1.symm, sq.1, k.2.1, k.1.symm⟩
  · exact mem_between (p := viaY p q) ⟨c, d, d', c'⟩
      ⟨sp.2.1, sq.2.1.symm, k.2.2.1, k.2.2.2.symm⟩

lemma through_le_degree_sq {P : Finset (Path V A)} {out : Row V A}
    (hrow : ∀ p ∈ P, InRow out p) (z : V) :
    (through P z).card ≤ (out z).card ^ 2 := by
  let edges := fun p : Path V A => ((p.x, p.t, p.s), (p.y, p.l, p.f))
  let read := fun e : (V × A × A) × (V × A × A) =>
    (⟨e.1.1, z, e.2.1, e.1.2.2, e.1.2.1, e.2.2.1, e.2.2.2⟩ : Path V A)
  have back : ∀ p ∈ through P z, read (edges p) = p := by
    intro p hp
    have hz : p.z = z := (Finset.mem_filter.mp hp).2
    change (⟨p.x, z, p.y, p.s, p.t, p.l, p.f⟩ : Path V A) = p
    rw [← hz]
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn edges
  · intro p hp
    obtain ⟨hp', hz⟩ := Finset.mem_filter.mp hp
    rw [← hz]
    exact Finset.mem_product.mpr ⟨(hrow p hp').2.1, (hrow p hp').2.2.1⟩
  · intro p hp q hq he
    exact (back p hp).symm.trans ((congrArg read he).trans (back q hq))

private abbrev Original (V A : Type*) := Σ _ : Path V A, Path V A
private abbrev Rotated (V A : Type*) := Σ _ : V, Path V A × Path V A

private def encode (i : Original V A) : Rotated V A :=
  ⟨i.2.z, viaX i.1 i.2, viaY i.1 i.2⟩

private def decode (j : Rotated V A) : Original V A :=
  let r := j.2.1
  let u := j.2.2
  ⟨⟨r.z, r.x, u.z, r.t, r.s, u.s, u.t⟩, ⟨r.z, r.y, u.z, r.l, r.f, u.f, u.l⟩⟩

private lemma decode_encode (i : Original V A) (hx : i.1.x = i.2.x) (hy : i.1.y = i.2.y) :
    decode (encode i) = i := by
  rcases i with ⟨⟨x, z, y, s, t, l, f⟩, ⟨x', z', y', s', t', l', f'⟩⟩
  change x = x' at hx
  change y = y' at hy
  subst x'
  subst y'
  rfl

lemma through_rotation {P : Finset (Path V A)} {S : Finset V} {out : Row V A}
    {D L : ℕ} (hm : ∀ p ∈ P, p.z ∈ S)
    (hrow : ∀ p ∈ P, InRow out p) (hsep : ∀ p ∈ P, Separated p)
    (hpartner : ∀ p ∈ P, D ≤ ((sameEnds P p).filter (Compatible p)).card)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, (between out x y).card ≤ L)
    (z : V) (hz : z ∈ S) :
    D * (through P z).card ≤ S.card * L ^ 2 := by
  let I : Finset (Original V A) :=
    (through P z).sigma fun p => (sameEnds P p).filter (Compatible p)
  let J : Finset (Rotated V A) :=
    S.sigma fun u => (between out z u) ×ˢ (between out z u)
  have info : ∀ i ∈ I, i.1 ∈ P ∧ i.1.z = z ∧ i.2 ∈ P ∧
      i.1.x = i.2.x ∧ i.1.y = i.2.y ∧ Compatible i.1 i.2 := by
    intro i hi
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hp', hmid⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq', hk⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq'', hx, hy⟩ := Finset.mem_filter.mp hq'
    exact ⟨hp', hmid, hq'', hx, hy, hk⟩
  have back : ∀ i ∈ I, decode (encode i) = i := by
    intro i hi
    obtain ⟨_, _, _, hx, hy, _⟩ := info i hi
    exact decode_encode i hx hy
  calc
    D * (through P z).card = ∑ _p ∈ through P z, D := by simp [mul_comm]
    _ ≤ I.card := by
      unfold I
      rw [Finset.card_sigma]
      exact Finset.sum_le_sum fun p hp => hpartner p (Finset.mem_filter.mp hp).1
    _ ≤ J.card := by
      apply Finset.card_le_card_of_injOn encode
      · intro i hi
        obtain ⟨hp, hmid, hq, hx, hy, hk⟩ := info i hi
        have hrot := rotate_mem (hrow _ hp) (hrow _ hq) (hsep _ hp) (hsep _ hq) hx hy hk
        rw [hmid] at hrot
        exact Finset.mem_sigma.mpr ⟨hm _ hq, Finset.mem_product.mpr hrot⟩
      · intro i hi j hj he
        exact (back i hi).symm.trans ((congrArg decode he).trans (back j hj))
    _ ≤ ∑ _u ∈ S, L ^ 2 := by
      unfold J
      rw [Finset.card_sigma]
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul (hcap z hz u hu) (hcap z hz u hu)
    _ = S.card * L ^ 2 := by simp

lemma sum_irregular (S : Finset V) (a d : V → ℕ) (D K : ℕ)
    (hdeg : ∀ z ∈ S, a z ≤ d z ^ 2) (hrot : ∀ z ∈ S, D * a z ≤ K) :
    D * (∑ z ∈ S, a z) ^ 2 ≤ K * (∑ z ∈ S, d z) ^ 2 := by
  by_cases hD : D = 0
  · simp [hD]
  have local_sq : ∀ z ∈ S, (D * a z) ^ 2 ≤ D * d z * (K * d z) := by
    intro z hz
    calc
      (D * a z) ^ 2 ≤ (D * d z ^ 2) * K := by
        rw [pow_two (D * a z)]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left D (hdeg z hz)) (hrot z hz)
      _ = D * d z * (K * d z) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hD)
  calc
    D * (D * (∑ z ∈ S, a z) ^ 2) = (∑ z ∈ S, D * a z) ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (∑ z ∈ S, D * d z) * ∑ z ∈ S, K * d z :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) local_sq
    _ = D * (K * (∑ z ∈ S, d z) ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

theorem row_bound (S : Finset V) (out : Row V A) (P : Finset (Path V A)) (D B L : ℕ)
    (hm : ∀ p ∈ P, p.z ∈ S) (hrow : ∀ p ∈ P, InRow out p)
    (hsep : ∀ p ∈ P, Separated p)
    (hrich : ∀ p ∈ P, D + B ≤ (sameEnds P p).card)
    (hbad : ∀ p ∈ P, ((sameEnds P p).filter fun q => ¬ Compatible p q).card ≤ B)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, (between out x y).card ≤ L) :
    D * P.card ^ 2 ≤ S.card * L ^ 2 * (∑ z ∈ S, (out z).card) ^ 2 := by
  have hpartner : ∀ p ∈ P, D ≤ ((sameEnds P p).filter (Compatible p)).card := by
    intro p hp
    have hsum := Finset.card_filter_add_card_filter_not (s := sameEnds P p) (Compatible p)
    have hb := hbad p hp
    have hr := hrich p hp
    omega
  have hcount : P.card = ∑ z ∈ S, (through P z).card :=
    Finset.card_eq_sum_card_fiberwise (s := P) (t := S) (f := Path.z) (fun p hp => hm p hp)
  rw [hcount]
  exact sum_irregular S (fun z => (through P z).card) (fun z => (out z).card) D
    (S.card * L ^ 2) (fun z _ => through_le_degree_sq hrow z)
    (through_rotation hm hrow hsep hpartner hcap)

end HXMS19.GraphBounds
end

/- Goldbach19.HeathBrown -/
section
namespace HXMS19.HeathBrown

open ArithmeticFunction Finset

noncomputable def truncatedMoebius (T : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ T then (moebius d : ℝ) else 0, by simp⟩

theorem truncatedMoebius_apply (T d : ℕ) :
    truncatedMoebius T d = if d ≤ T then (moebius d : ℝ) else 0 := rfl

theorem defect_eq_zero {T n : ℕ} (hn : n ≤ T) :
    (1 - truncatedMoebius T * zeta) n = 0 := by
  have h : (truncatedMoebius T * zeta) n =
      ((moebius : ArithmeticFunction ℝ) * zeta) n := by
    rw [coe_mul_zeta_apply, coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    rw [truncatedMoebius_apply, ite_eq_left ((Nat.divisor_le hd).trans hn), intCoe_apply]
  rw [sub_apply, h, coe_moebius_mul_coe_zeta, sub_self]

private theorem mul_eq_zero_below {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ i < a, f i = 0) (hg : ∀ j < b, g j = 0)
    {n : ℕ} (hn : n < a * b) : (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  by_cases hi : p.1 < a
  · rw [hf _ hi, zero_mul]
  have hj : p.2 < b := by
    by_contra! hj
    exact hn.not_ge ((Nat.mul_le_mul (le_of_not_gt hi) hj).trans_eq
      (Nat.mem_divisorsAntidiagonal.mp hp).1)
  rw [hg _ hj, mul_zero]

theorem defect_pow_eq_zero (T k : ℕ) {n : ℕ} (hn : n < (T + 1) ^ k) :
    ((1 - truncatedMoebius T * zeta) ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [Nat.lt_one_iff.mp hn, ArithmeticFunction.map_zero]
  | succ k ih =>
    rw [pow_succ] at hn ⊢
    exact mul_eq_zero_below (fun _ hi => ih hi)
      (fun _ hj => defect_eq_zero (Nat.le_of_lt_succ hj)) hn

private theorem binomial {R : Type*} [CommRing R] (f : R) (k : ℕ) :
    1 - (1 - f) ^ k =
      ∑ j ∈ Icc 1 k, (-1 : R) ^ (j - 1) * (k.choose j : R) * f ^ j := by
  have hr : range (k + 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [sub_eq_add_neg 1 f, add_comm 1, add_pow, hr, sum_insert (by simp),
    pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
    sub_add_eq_sub_sub, sub_self, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain _ | i := j
  · simp at hj
  rw [neg_pow, one_pow, Nat.succ_sub_one, pow_succ (-1 : R) i]
  ring

theorem expansion (f : ArithmeticFunction ℝ) (k : ℕ) :
    (1 - (1 - f * zeta) ^ k) * vonMangoldt =
      ∑ j ∈ Icc 1 k, ((-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ)) •
        (f ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) := by
  rw [binomial, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain _ | i := j
  · simp at hj
  have hsmul (c : ℝ) (g : ArithmeticFunction ℝ) :
      c • g = algebraMap ℝ (ArithmeticFunction ℝ) c * g := Algebra.smul_def c g
  rw [Nat.succ_sub_one, hsmul, map_mul, map_pow, map_neg, map_one, map_natCast,
    mul_pow, pow_succ (zeta : ArithmeticFunction ℝ) i, ← zeta_mul_vonMangoldt]
  ac_rfl

theorem identity (T k : ℕ) {n : ℕ} (hn : n < (T + 1) ^ k) :
    vonMangoldt n = ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ) *
      (truncatedMoebius T ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) n := by
  have hz : ((1 - truncatedMoebius T * zeta) ^ k * vonMangoldt) n = 0 :=
    mul_eq_zero_below (fun _ hi => defect_pow_eq_zero T k hi)
      (b := 1) (fun j hj => by rw [Nat.lt_one_iff.mp hj, ArithmeticFunction.map_zero])
      (by rwa [mul_one])
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (expansion (truncatedMoebius T) k)
  simpa only [sub_mul, one_mul, sub_apply, hz, sub_zero, sum_apply, smul_apply, smul_eq_mul]
    using h

noncomputable def paperMoebius (Q : ℝ) : ArithmeticFunction ℝ :=
  truncatedMoebius ⌊Q ^ (1 / 16 : ℝ)⌋₊

theorem paperMoebius_apply {Q : ℝ} (hQ : 0 ≤ Q) (d : ℕ) :
    paperMoebius Q d =
      if (d : ℝ) ≤ Q ^ (1 / 16 : ℝ) then (moebius d : ℝ) else 0 := by
  simp only [paperMoebius, truncatedMoebius_apply, Nat.le_floor_iff (Real.rpow_nonneg hQ _)]

private theorem cutoff_bound {Q : ℝ} (hQ : 0 ≤ Q) {n : ℕ}
    (hn : (n : ℝ) ≤ Q ^ (5 / 2 : ℝ)) :
    n < (⌊Q ^ (1 / 16 : ℝ)⌋₊ + 1) ^ 40 := by
  have h : (n : ℝ) < ((⌊Q ^ (1 / 16 : ℝ)⌋₊ : ℝ) + 1) ^ 40 := by
    calc
      (n : ℝ) ≤ Q ^ (5 / 2 : ℝ) := hn
      _ = (Q ^ (1 / 16 : ℝ)) ^ 40 := by
        rw [← Real.rpow_mul_natCast hQ]
        norm_num
      _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by norm_num)
  exact_mod_cast h

theorem defect_pow_forty {Q : ℝ} (hQ : 0 ≤ Q) {n : ℕ}
    (hn : (n : ℝ) ≤ Q ^ (5 / 2 : ℝ)) :
    ((1 - paperMoebius Q * zeta) ^ (40 : ℕ)) n = 0 :=
  defect_pow_eq_zero _ 40 (cutoff_bound hQ hn)

theorem scale_lt {Y : ℝ} (hY : 16 ≤ Y) :
    Y < (⌊√Y⌋₊ : ℝ) ^ (5 / 2 : ℝ) := by
  let Q := (⌊√Y⌋₊ : ℝ)
  have hs : ((4 : ℕ) : ℝ) ≤ √Y := Real.le_sqrt_of_sq_le (by norm_num; exact hY)
  have hQ : 4 ≤ Q := by
    unfold Q
    exact_mod_cast Nat.le_floor hs
  have hQ' : 0 < Q := by linarith
  have hsQ : 2 ≤ √Q := Real.le_sqrt_of_sq_le (by norm_num; exact hQ)
  calc
    Y = (√Y) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ < (Q + 1) ^ 2 :=
      pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.sqrt_nonneg Y) (by norm_num)
    _ ≤ Q ^ 2 * 2 := by nlinarith
    _ ≤ Q ^ 2 * √Q := mul_le_mul_of_nonneg_left hsQ (sq_nonneg _)
    _ = Q ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hQ']
      norm_num

theorem identity_forty {Y : ℝ} (hY : 16 ≤ Y) {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    vonMangoldt n = ∑ j ∈ Icc 1 40, (-1 : ℝ) ^ (j - 1) * (Nat.choose 40 j : ℝ) *
      (paperMoebius ⌊√Y⌋₊ ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) n :=
  identity _ 40 (cutoff_bound (Nat.cast_nonneg _) (hn.trans (scale_lt hY).le))

end HXMS19.HeathBrown
end

/- Goldbach19.RowFamily -/
section
namespace HXMS19

open GraphBounds
open scoped Classical

structure RowFamily (ι V A : Type*) where
  denoms : Finset ι
  verts : ι → Finset V
  out : ι → Row V A
  selected : ι → Finset (GraphBounds.Path V A)
  bad : ι → ℕ
  N : ℕ
  L : ℕ
  D : ℕ
  hsize : ∀ q ∈ denoms, (verts q).card ≤ N
  hm : ∀ q ∈ denoms, ∀ p ∈ selected q, p.z ∈ verts q
  hrow : ∀ q ∈ denoms, ∀ p ∈ selected q, InRow (out q) p
  hsep : ∀ q ∈ denoms, ∀ p ∈ selected q, Separated p
  hrich : ∀ q ∈ denoms, ∀ p ∈ selected q, D + bad q ≤ (sameEnds (selected q) p).card
  hbad : ∀ q ∈ denoms, ∀ p ∈ selected q,
    ((sameEnds (selected q) p).filter fun r => ¬ Compatible p r).card ≤ bad q
  hcap : ∀ q ∈ denoms, ∀ x ∈ verts q, ∀ y ∈ verts q, (between (out q) x y).card ≤ L

namespace RowFamily

variable {ι V A : Type*} (F : RowFamily ι V A)

def edgeCount (q : ι) : ℕ := ∑ z ∈ F.verts q, (F.out q z).card

def totalEdges : ℕ := ∑ q ∈ F.denoms, F.edgeCount q

def totalPaths : ℕ := ∑ q ∈ F.denoms, (F.selected q).card

theorem sum_bound :
    F.D * F.totalPaths ^ 2 ≤ F.N * F.L ^ 2 * F.totalEdges ^ 2 := by
  by_cases hD : F.D = 0
  · simp [hD]
  let K := F.N * F.L ^ 2
  have local_sq : ∀ q ∈ F.denoms, (F.D * (F.selected q).card) ^ 2 ≤
      F.D * F.edgeCount q * (K * F.edgeCount q) := by
    intro q hq
    have h := GraphBounds.row_bound (F.verts q) (F.out q) (F.selected q) F.D (F.bad q)
      F.L (F.hm q hq) (F.hrow q hq) (F.hsep q hq) (F.hrich q hq) (F.hbad q hq) (F.hcap q hq)
    calc
      (F.D * (F.selected q).card) ^ 2 = F.D * (F.D * (F.selected q).card ^ 2) := by ring
      _ ≤ F.D * (K * F.edgeCount q ^ 2) := Nat.mul_le_mul_left F.D
        (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (F.hsize q hq))))
      _ = F.D * F.edgeCount q * (K * F.edgeCount q) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hD)
  calc
    F.D * (F.D * F.totalPaths ^ 2) = (∑ q ∈ F.denoms, F.D * (F.selected q).card) ^ 2 := by
      rw [← Finset.mul_sum, totalPaths]
      ring
    _ ≤ (∑ q ∈ F.denoms, F.D * F.edgeCount q) * ∑ q ∈ F.denoms, K * F.edgeCount q :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F.denoms
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) local_sq
    _ = F.D * (F.N * F.L ^ 2 * F.totalEdges ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, totalEdges]
      unfold K
      ring

open EndpointPowers Filter

structure Estimates (p : Params) (z t edges paths Q δ : ℝ) : Prop where
  hP : Q ^ (paths - δ) ≤ (F.totalPaths : ℝ)
  hD : Q ^ (4 * p.a - z - δ) ≤ (F.D : ℝ)
  hN : (F.N : ℝ) ≤ Q ^ (t - p.g + δ)
  hL : (F.L : ℝ) ≤ Q ^ (4 * p.a - t + δ)
  hE : (F.totalEdges : ℝ) ≤ Q ^ (edges + δ) * (1 + Q ^ (2 * t - p.a - p.A))

variable {p : Params} {z t edges paths : ℝ}

theorem exponent_bound {Q δ : ℝ} (hQ : 1 < Q) (hδ : 2 ≤ Q ^ δ)
    (h : F.Estimates p z t edges paths Q δ) :
    paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A) + 5 * δ := by
  have hpos : 0 < Q := lt_trans zero_lt_one hQ
  let r := 2 * t - p.a - p.A
  have hE : (F.totalEdges : ℝ) ≤ Q ^ (edges + δ + (δ + max 0 r)) := by
    refine h.hE.trans ?_
    rw [Real.rpow_add hpos (edges + δ), Real.rpow_add hpos δ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      1 + Q ^ r ≤ Q ^ max 0 r + Q ^ max 0 r := add_le_add
        (Real.one_le_rpow hQ.le (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hQ.le (le_max_right _ _))
      _ = 2 * Q ^ max 0 r := (two_mul _).symm
      _ ≤ Q ^ δ * Q ^ max 0 r := mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : (F.D : ℝ) * (F.totalPaths : ℝ) ^ 2 ≤
      (F.N : ℝ) * (F.L : ℝ) ^ 2 * (F.totalEdges : ℝ) ^ 2 := by
    exact_mod_cast F.sum_bound
  have hc : Q ^ (4 * p.a - z - δ) * (Q ^ (paths - δ)) ^ 2 ≤
      Q ^ (t - p.g + δ) * (Q ^ (4 * p.a - t + δ)) ^ 2 *
        (Q ^ (edges + δ + (δ + max 0 r))) ^ 2 := by
    refine le_trans ?_ (hs.trans ?_)
    · gcongr
      · exact h.hD
      · exact h.hP
    · gcongr
      · exact h.hN
      · exact h.hL
  have hl := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow, Real.log_rpow hpos, Nat.cast_ofNat] at hl
  apply le_of_mul_le_mul_right _ (Real.log_pos hQ)
  unfold r at hl
  linarith only [hl]

variable {α : Type*} {l : Filter α} [l.NeBot] {Q : α → ℝ} (rows : α → RowFamily ι V A)

theorem limiting_bound (hQ : Tendsto Q l atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (rows i).Estimates p z t edges paths (Q i) δ) :
    paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A) := by
  by_contra! hgt
  let δ := (paths - (edges + (t - p.g) / 2 + (4 * p.a - t) -
    (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A))) / 6
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by norm_num)
  have hlarge : ∀ᶠ i in l, 2 ≤ Q i ^ δ :=
    ((tendsto_rpow_atTop hδ).comp hQ).eventually (eventually_ge_atTop 2)
  obtain ⟨i, hi, hiQ, hiδ⟩ :=
    ((h δ hδ).and ((hQ.eventually (eventually_gt_atTop 1)).and hlarge)).exists
  have hu := (rows i).exponent_bound hiQ hiδ hi
  unfold δ at hu
  linarith only [hu, hgt]

theorem no_excess {vertices : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z))
    (ht : 6 / 5 ≤ t) (htz : t ≤ z)
    (hQ : Tendsto Q l atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (rows i).Estimates p z t edges paths (Q i) δ)
    (hs : p.u + p.w < 1 / 20) : False :=
  p.no_excess hV hE hP hD ht htz (limiting_bound rows hQ h) hs

end RowFamily
end HXMS19
end

/- Goldbach19.RealScales -/
section
namespace HXMS19.RealScales

open Finset

theorem mem_real_interval {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ↔ x < n ∧ (n : ℝ) ≤ 2 * x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]

theorem cover (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, f n ≤
      (∑ n ∈ Ioc ⌊x⌋₊ (2 * ⌊x⌋₊), f n) +
       ∑ n ∈ Ioc (⌊x⌋₊ + 1) (2 * (⌊x⌋₊ + 1)), f n := by
  let I := Ioc ⌊x⌋₊ (2 * ⌊x⌋₊)
  let J := Ioc (⌊x⌋₊ + 1) (2 * (⌊x⌋₊ + 1))
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have h2 : ⌊2 * x⌋₊ < 2 * (⌊x⌋₊ + 1) := by
    apply (Nat.floor_lt (by linarith)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one x]
  have sub : Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ I ∪ J := by
    intro n hn
    simp only [I, J, mem_union, mem_Ioc] at hn ⊢
    omega
  calc
    _ ≤ ∑ n ∈ I ∪ J, f n :=
      sum_le_sum_of_subset_of_nonneg sub fun n _ _ => hf n
    _ ≤ (∑ n ∈ I ∪ J, f n) + ∑ n ∈ I ∩ J, f n :=
      le_add_of_nonneg_right (sum_nonneg fun n _ => hf n)
    _ = _ := sum_union_inter

theorem all_integers (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ A * (X : ℝ) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ C * (X : ℝ) ^ p := by
  obtain ⟨A, N, hN⟩ := h
  let S := ∑ n ∈ range (2 * N + 1), f n
  let C := max 1 (max A S)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro X hX
  by_cases hNX : N ≤ X
  · apply (hN X hNX).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hsub : Ioc X (2 * X) ⊆ range (2 * N + 1) := by
    intro n hn
    rw [mem_range]
    rw [mem_Ioc] at hn
    omega
  have hS : S ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ S := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf n
    _ ≤ C := hS
    _ ≤ _ := le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by exact_mod_cast hX) hp)

theorem all_real (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ A * (X : ℝ) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, f n ≤ C * x ^ p := by
  obtain ⟨K, hK, hb⟩ := all_integers f hf hp h
  refine ⟨K * (1 + (2 : ℝ)^p), by positivity, ?_⟩
  intro x hx
  have h1 : 1 ≤ x := by linarith
  have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have hle := Nat.floor_le (by linarith : 0 ≤ x)
  have hle' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
  apply (cover f hf h1).trans
  have hL := (hb _ hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle hp) hK.le)
  have hR := (hb (⌊x⌋₊ + 1) (by omega)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle' hp) hK.le)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hR
  exact (add_le_add hL hR).trans_eq (by ring)

end HXMS19.RealScales
end

/- Goldbach19.FiniteCells -/
section
namespace HXMS19.ExtendedModel

open AddCircle ArithmeticFunction MeasureTheory GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem memLp_select {ι : Type*} (labels : Finset ι) (pick : AddCircle (1 : ℝ) → ι)
    (hm : ∀ t, pick t ∈ labels)
    (hs : ∀ i ∈ labels, MeasurableSet {t | pick t = i})
    (f : ι → AddCircle (1 : ℝ) → ℂ) (hc : ∀ i, Continuous (f i)) :
    MemLp (fun t => f (pick t) t) 2 haarAddCircle := by
  classical
  let g := fun i => Set.indicator {t | pick t = i} (f i)
  have he : (fun t => f (pick t) t) = fun t => ∑ i ∈ labels, g i t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (pick t) (hm t)]
    · simp [g]
    · intro i _ h
      exact Set.indicator_of_notMem (show t ∉ {x | pick x = i} from Ne.symm h) _
  rw [he]
  apply memLp_finsetSum labels (f := g)
  intro i hi
  exact ((hc i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (hs i hi).nullMeasurableSet

theorem model_continuous {X : ℕ} {w : ℕ → ℂ} (hw : Flat X w) (P : ℕ) :
    Continuous (model w P) := by
  have hc (q a : ℕ) : Continuous (translate w q a) :=
    continuous_const.mul (((series_continuous hw.summable).pow 2).comp
      (continuous_id.sub continuous_const))
  have he : model w P = fun t => ∑ q ∈ Finset.range (P + 1),
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), translate w q a t := by
    funext t
    simp only [model, block, Finset.sum_apply]
  rw [he]
  exact continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ => hc q a))

theorem cell_integrability {X : ℕ} {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hX : 0 < X)
    (labels : Finset (ℕ × ℕ)) (pick : AddCircle (1 : ℝ) → ℕ × ℕ)
    (hm : ∀ t, pick t ∈ labels) (hs : ∀ i ∈ labels, MeasurableSet {t | pick t = i}) :
    let D := discrepancy ψ X pick
    let M := localModel ψ X pick
    let G := model (weights ψ X) (order X)
    MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
    MemLp (fun t => M t * D t) 2 haarAddCircle ∧
    MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle := by
  let S := positiveFrequencySeries (primeWeights ψ X)
  let L := fun (i : ℕ × ℕ) => localModel ψ X (fun _ => i)
  let G := model (weights ψ X) (order X)
  have hw := weights_flat hψ hX
  have hS : Continuous S := series_continuous (primeWeights_summable hψ hX)
  have hL (i) : Continuous (L i) :=
    continuous_const.mul ((series_continuous hw.summable).comp
      (continuous_id.sub continuous_const))
  have hG : Continuous G := model_continuous hw _
  refine ⟨?_, ?_, ?_⟩
  · exact memLp_select labels pick hm hs (fun i t => (S t - L i t) ^ 2)
      (fun i => (hS.sub (hL i)).pow 2)
  · exact memLp_select labels pick hm hs (fun i t => L i t * (S t - L i t))
      (fun i => (hL i).mul (hS.sub (hL i)))
  · exact memLp_select labels pick hm hs (fun i t => L i t ^ 2 - G t)
      (fun i => ((hL i).pow 2).sub hG)

end HXMS19.ExtendedModel
end

import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.TransformLip
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Fourier.AddCircle

/- WangDiscreteShell -/
section SourceWangDiscreteShell

/-!
## Rational additive energy for the Wang numerator boxes

Use of this estimate is motivated by the retained denominator shell in Wang,
preprint 2612.00686v1, section 4, and the additive rational large sieve of
M. P. Young, arXiv 2208.03358v2, Theorem 1.2. The present elementary proof
requires no analytic inputs.
-/

namespace WangRationalEnergy

open Finset

abbrev Four (α : Type) := (α × α) × (α × α)

def box {α : Type} (s : Finset α) : Finset (Four α) := (s ×ˢ s) ×ˢ (s ×ˢ s)

theorem card_box {α : Type} (s : Finset α) : (box s).card = s.card ^ 4 := by
  simp only [box, card_product]
  ring

theorem in_box {α : Type} (s : Finset α) (p : Four α) :
    p ∈ box s ↔ (p.1.1 ∈ s ∧ p.1.2 ∈ s) ∧ (p.2.1 ∈ s ∧ p.2.2 ∈ s) := by
  simp [box]

def common (v : Four ℕ) : ℕ :=
  Nat.lcm (Nat.lcm v.1.1 v.1.2) (Nat.lcm v.2.1 v.2.2)

theorem common_spec (v : Four ℕ) :
    (v.1.1 ∣ common v ∧ v.1.2 ∣ common v) ∧
    (v.2.1 ∣ common v ∧ v.2.2 ∣ common v) := by
  dsimp only [common]
  exact ⟨⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _),
            dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)⟩,
         ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
            dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)⟩⟩

theorem common_pos {v : Four ℕ} {P : ℕ} (hv : v ∈ box (Icc 1 P)) :
    0 < common v := by
  rw [in_box] at hv
  simp only [Finset.mem_Icc] at hv
  exact Nat.lcm_pos (Nat.lcm_pos hv.1.1.1 hv.1.2.1) (Nat.lcm_pos hv.2.1.1 hv.2.2.1)

theorem common_le {v : Four ℕ} {P : ℕ} (hv : v ∈ box (Icc 1 P)) :
    common v ≤ P ^ 4 := by
  rw [in_box] at hv
  simp only [Finset.mem_Icc] at hv
  apply (Nat.lcm_le_mul (Nat.lcm_pos hv.1.1.1 hv.1.2.1)
    (Nat.lcm_pos hv.2.1.1 hv.2.2.1)).trans
  calc
    _ ≤ (P*P)*(P*P) := Nat.mul_le_mul
      ((Nat.lcm_le_mul hv.1.1.1 hv.1.2.1).trans (Nat.mul_le_mul hv.1.1.2 hv.1.2.2))
      ((Nat.lcm_le_mul hv.2.1.1 hv.2.2.1).trans (Nat.mul_le_mul hv.2.1.2 hv.2.2.2))
    _ = P ^ 4 := by ring

theorem gcd_coeff (v : Four ℕ) (hp : 0 < common v) :
    Nat.gcd (Nat.gcd (common v / v.1.1) (common v / v.1.2))
      (Nat.gcd (common v / v.2.1) (common v / v.2.2)) = 1 := by
  let g := Nat.gcd (Nat.gcd (common v / v.1.1) (common v / v.1.2))
    (Nat.gcd (common v / v.2.1) (common v / v.2.2))
  have h := common_spec v
  have ha : g ∣ common v / v.1.1 :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ common v / v.1.2 :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ common v / v.2.1 :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hd : g ∣ common v / v.2.2 :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hg := dvd_trans ha (Nat.div_dvd_of_dvd h.1.1)
  have rev {n : ℕ} (hn : n ∣ common v) (hn' : g ∣ common v / n) :
      n ∣ common v / g := by
    rw [Nat.dvd_div_iff_mul_dvd hg, mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hn).mp hn'
  have hl : common v ∣ common v / g := Nat.lcm_dvd
    (Nat.lcm_dvd (rev h.1.1 ha) (rev h.1.2 hb))
    (Nat.lcm_dvd (rev h.2.1 hc) (rev h.2.2 hd))
  have hgp := Nat.pos_of_dvd_of_pos hg hp
  change g = 1
  by_contra hne
  have hlt := Nat.div_lt_self hp (show 1 < g by omega)
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hp hg) hgp) hl
  exact (not_le_of_gt hlt) hle

def form (v : Four ℕ) (x : Four ℤ) : ℤ :=
  ↑(common v / v.1.1)*x.1.1 - ↑(common v / v.1.2)*x.1.2 -
    (↑(common v / v.2.1)*x.2.1 - ↑(common v / v.2.2)*x.2.2)

theorem form_add (v : Four ℕ) (x y : Four ℤ) :
    form v (x+y) = form v x + form v y := by
  simp only [form, Prod.fst_add, Prod.snd_add]
  ring

theorem solve_form (v : Four ℕ) (hp : 0 < common v) (r : ℤ) :
    ∃ x : Four ℤ, form v x = r := by
  let a := common v / v.1.1
  let b := common v / v.1.2
  let c := common v / v.2.1
  let d := common v / v.2.2
  let u := Nat.gcd a b
  let w := Nat.gcd c d
  let A := Nat.gcdA u w * r
  let B := Nat.gcdB u w * r
  refine ⟨((Nat.gcdA a b*A, -(Nat.gcdB a b*A)),
           (-(Nat.gcdA c d*B), Nat.gcdB c d*B)), ?_⟩
  change (a:ℤ)*(Nat.gcdA a b*A) - (b:ℤ)*(-(Nat.gcdB a b*A)) -
    ((c:ℤ)*(-(Nat.gcdA c d*B)) - (d:ℤ)*(Nat.gcdB c d*B)) = r
  calc
    _ = ((a:ℤ)*Nat.gcdA a b + (b:ℤ)*Nat.gcdB a b)*A +
      ((c:ℤ)*Nat.gcdA c d + (d:ℤ)*Nat.gcdB c d)*B := by ring
    _ = ((u:ℤ)*Nat.gcdA u w + (w:ℤ)*Nat.gcdB u w)*r := by
      rw [← Nat.gcd_eq_gcd_ab, ← Nat.gcd_eq_gcd_ab]
      dsimp only [A, B, u, w]
      ring
    _ = r := by rw [← Nat.gcd_eq_gcd_ab, show Nat.gcd u w = 1 from gcd_coeff v hp]; simp


theorem reduce_term {L n : ℕ} (hn : n ∣ L) (z : ℤ) :
    (↑(L/n) : ℤ) * (z % (n:ℤ)) ≡ ↑(L/n) * z [ZMOD (L:ℤ)] := by
  have h := (Int.mod_modEq z (n:ℤ)).mul_left' (c := (↑(L/n) : ℤ))
  rwa [← Nat.cast_mul, Nat.div_mul_cancel hn] at h

theorem translate_form {v : Four ℕ} {P : ℕ} (hv : v ∈ box (Icc 1 P)) (r : ℤ) :
    ∃ y ∈ box (Icc (0:ℤ) ((P:ℤ)-1)), form v y ≡ r [ZMOD (common v:ℤ)] := by
  obtain ⟨x,hx⟩ := solve_form v (common_pos hv) r
  refine ⟨((x.1.1 % (v.1.1:ℤ), x.1.2 % (v.1.2:ℤ)),
           (x.2.1 % (v.2.1:ℤ), x.2.2 % (v.2.2:ℤ))), ?_, ?_⟩
  · have h {n : ℕ} (hn : n ∈ Icc 1 P) (z : ℤ) :
        z % (n:ℤ) ∈ Icc (0:ℤ) ((P:ℤ)-1) := by
      rw [mem_Icc] at hn ⊢
      have hn' : (0:ℤ) < n := by omega
      exact ⟨Int.emod_nonneg _ hn'.ne', by have := Int.emod_lt_of_pos z hn'; omega⟩
    rw [in_box] at hv ⊢
    exact ⟨⟨h hv.1.1 _, h hv.1.2 _⟩, ⟨h hv.2.1 _, h hv.2.2 _⟩⟩
  · rw [← hx]
    have h := common_spec v
    exact ((reduce_term h.1.1 _).sub (reduce_term h.1.2 _)).sub
      ((reduce_term h.2.1 _).sub (reduce_term h.2.2 _))

def balance (v : Four ℕ) (x : Four ℤ) : ℚ :=
  (x.1.1:ℚ)/v.1.1 - (x.1.2:ℚ)/v.1.2 - ((x.2.1:ℚ)/v.2.1 - (x.2.2:ℚ)/v.2.2)

theorem form_eq {v : Four ℕ} {P : ℕ} (hv : v ∈ box (Icc 1 P)) (x : Four ℤ) :
    (form v x:ℚ) = common v * balance v x := by
  have cast {n : ℕ} (hn : n ∣ common v) (hn0 : n ∈ Icc 1 P) (z : ℤ) :
      (↑(common v / n) : ℚ) * (z:ℚ) = (common v:ℚ) * ((z:ℚ)/n) := by
    have hn' : (n:ℚ) ≠ 0 := by
      have hn'' : 0 < n := (mem_Icc.mp hn0).1
      positivity
    rw [← mul_div_assoc, eq_div_iff hn', mul_right_comm]
    rw [← Nat.cast_mul, Nat.div_mul_cancel hn]
  have h := common_spec v
  rw [in_box] at hv
  simp only [form, balance, Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub]
  rw [cast h.1.1 hv.1.1, cast h.1.2 hv.1.2, cast h.2.1 hv.2.1, cast h.2.2 hv.2.2]

def solutions (P : ℕ) (v : Four ℕ) : Finset (Four ℤ) :=
  (box (Icc (-(P:ℤ)) (P:ℤ))).filter (fun x => balance v x = 0)

theorem fixed_bound {v : Four ℕ} {P : ℕ} (hv : v ∈ box (Icc 1 P)) :
    (solutions P v).card * common v ≤ (3*P)^4 := by
  let s := solutions P v ×ˢ range (common v)
  let t := box (Icc (-(P:ℤ)) (2*(P:ℤ)-1))
  have hh (r : ℕ) := translate_form hv (r:ℤ)
  choose y hym hye using hh
  let f : Four ℤ × ℕ → Four ℤ := fun z => z.1 + y z.2
  have hm : Set.MapsTo f ↑s ↑t := by
    intro z hz
    have hx := (mem_filter.mp (mem_product.mp hz).1).1
    have hy := hym z.2
    change z.1 + y z.2 ∈ box (Icc (-(P:ℤ)) (2*(P:ℤ)-1))
    rw [in_box] at hx hy ⊢
    simp only [mem_Icc, Prod.fst_add, Prod.snd_add] at hx hy ⊢
    omega
  have hres (z : Four ℤ × ℕ) (hz : z ∈ s) :
      form v (f z) % (common v:ℤ) = z.2 := by
    have hx := (mem_filter.mp (mem_product.mp hz).1).2
    have hf := form_eq hv z.1
    rw [hx, mul_zero] at hf
    have hf' : form v z.1 = 0 := by exact_mod_cast hf
    have hlt : z.2 < common v := mem_range.mp (mem_product.mp hz).2
    change form v (z.1 + y z.2) % (common v:ℤ) = z.2
    rw [form_add, hf', zero_add]
    exact (show form v (y z.2) % (common v:ℤ) = (z.2:ℤ) % (common v:ℤ) from hye z.2).trans
      (Int.emod_eq_of_lt (by omega) (by omega))
  have hi : Set.InjOn f ↑s := by
    intro z hz w hw he
    have hz' := hres z hz
    have hw' := hres w hw
    rw [he, hw'] at hz'
    have hes : z.2 = w.2 := by omega
    refine Prod.ext ?_ hes
    change z.1 + y z.2 = w.1 + y w.2 at he
    rw [hes] at he
    exact add_right_cancel he
  have hle := card_le_card_of_injOn f hm hi
  change (solutions P v ×ˢ range (common v)).card ≤
    (box (Icc (-(P:ℤ)) (2*(P:ℤ)-1))).card at hle
  rw [card_product, card_range, card_box, Int.card_Icc,
    show (2*(P:ℤ)-1+1- -(P:ℤ)).toNat = 3*P by omega] at hle
  exact hle

noncomputable def energy (P : ℕ) : ℝ :=
  ∑ v ∈ box (Icc 1 P), ((solutions P v).card : ℝ)

theorem divisor_bound (P : ℕ) :
    energy P ≤ (3*(P:ℝ))^4 *
      ∑ L ∈ Icc 1 (P^4), ((L.divisors.card:ℝ)^4 / (L:ℝ)) := by
  have hm (v : Four ℕ) (hv : v ∈ box (Icc 1 P)) : common v ∈ Icc 1 (P^4) :=
    mem_Icc.mpr ⟨common_pos hv, common_le hv⟩
  unfold energy
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum ?_
  intro L hL
  have hpos : 0 < L := (mem_Icc.mp hL).1
  have hpos' : 0 < (L:ℝ) := by exact_mod_cast hpos
  let s := (box (Icc 1 P)).filter (fun v => common v = L)
  have hs : s ⊆ box L.divisors := by
    intro v hv
    obtain ⟨_, h⟩ := mem_filter.mp hv
    have hd := common_spec v
    rw [h] at hd
    rw [in_box]
    simp only [Nat.mem_divisors]
    exact ⟨⟨⟨hd.1.1,hpos.ne'⟩,⟨hd.1.2,hpos.ne'⟩⟩,⟨⟨hd.2.1,hpos.ne'⟩,⟨hd.2.2,hpos.ne'⟩⟩⟩
  have hcard : (s.card:ℝ) ≤ (L.divisors.card:ℝ)^4 := by
    have := card_le_card hs
    rw [card_box] at this
    exact_mod_cast this
  have hbound (v : Four ℕ) (hv : v ∈ s) :
      ((solutions P v).card:ℝ) ≤ (3*(P:ℝ))^4 / (L:ℝ) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    rw [le_div_iff₀ hpos']
    have := fixed_bound h1
    rw [h2] at this
    exact_mod_cast this
  calc
    _ ≤ s.card • ((3*(P:ℝ))^4 / (L:ℝ)) :=
      sum_le_card_nsmul s (fun v => ((solutions P v).card:ℝ)) _ hbound
    _ = (s.card:ℝ) * ((3*(P:ℝ))^4 / (L:ℝ)) := nsmul_eq_mul _ _
    _ ≤ (L.divisors.card:ℝ)^4 * ((3*(P:ℝ))^4 / (L:ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring


abbrev Label := ℕ × ℤ

def tags (P : ℕ) : Finset Label := (Icc 1 P) ×ˢ (Icc (-(P:ℤ)) (P:ℤ))

def delta (z : Label × Label) : ℚ :=
  (z.1.2:ℚ) / z.1.1 - (z.2.2:ℚ) / z.2.1

def bases (z : Four Label) : Four ℕ :=
  ((z.1.1.1, z.1.2.1), (z.2.1.1, z.2.2.1))

def nums (z : Four Label) : Four ℤ :=
  ((z.1.1.2, z.1.2.2), (z.2.1.2, z.2.2.2))

def pack (v : Four ℕ) (x : Four ℤ) : Four Label :=
  (((v.1.1,x.1.1), (v.1.2,x.1.2)), ((v.2.1,x.2.1), (v.2.2,x.2.2)))

def hits (P : ℕ) : Finset (Four Label) :=
  (box (tags P)).filter (fun z => delta z.1 = delta z.2)

theorem hits_spec (P : ℕ) (z : Four Label) :
    z ∈ hits P ↔ bases z ∈ box (Icc 1 P) ∧ nums z ∈ solutions P (bases z) := by
  rw [hits, mem_filter, in_box]
  simp only [mem_filter, in_box, tags, mem_product, solutions, balance, delta, bases,
    nums, sub_eq_zero]
  tauto

theorem hits_energy (P : ℕ) : ((hits P).card:ℝ) = energy P := by
  have hm (z : Four Label) (hz : z ∈ hits P) : bases z ∈ box (Icc 1 P) :=
    ((hits_spec P z).mp hz).1
  have hs := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  rw [← hs]
  unfold energy
  refine sum_congr rfl ?_
  intro v hv
  suffices ct : ((hits P).filter (fun z => bases z = v)).card = (solutions P v).card by
    exact_mod_cast ct
  refine card_bij' (fun z _ => nums z) (fun x _ => pack v x) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz0, rfl⟩ := mem_filter.mp hz
    exact ((hits_spec P z).mp hz0).2
  · intro x hx
    exact mem_filter.mpr ⟨(hits_spec P (pack v x)).mpr ⟨hv,hx⟩, rfl⟩
  · intro z hz
    obtain ⟨_, rfl⟩ := mem_filter.mp hz
    rfl
  · intro x _
    rfl

def fiber (P : ℕ) (x : ℚ) : Finset (Label × Label) :=
  (tags P ×ˢ tags P).filter (fun w => delta w = x)

theorem fiber_energy (P : ℕ) :
    ∑ x ∈ (tags P ×ˢ tags P).image delta, ((fiber P x).card:ℝ)^2 = energy P := by
  have hm (z : Four Label) (hz : z ∈ hits P) :
      delta z.1 ∈ (tags P ×ˢ tags P).image delta :=
    mem_image_of_mem delta (mem_product.mp (mem_filter.mp hz).1).1
  have hs := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  rw [← hits_energy, ← hs]
  refine sum_congr rfl ?_
  intro x _
  have eq : ((hits P).filter (fun z => delta z.1 = x)) = fiber P x ×ˢ fiber P x := by
    ext z
    simp only [hits, fiber, box, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨a,b⟩, c⟩,d⟩
      exact ⟨⟨a,d⟩,⟨b,c.symm.trans d⟩⟩
    · rintro ⟨⟨a,c⟩,⟨b,d⟩⟩
      exact ⟨⟨⟨a,b⟩, c.trans d.symm⟩,c⟩
  rw [eq, card_product, Nat.cast_mul, sq]

end WangRationalEnergy
namespace WangRationalEnergy

open Finset

/-- Uniform bound for the contribution of an exponent in a small prime power. -/
theorem exponent_bound {u : ℝ} (hu : 0 < u) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, (k:ℝ) + 1 ≤ M * ((2:ℝ)^u)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_rpow (x := 2) (by norm_num) hu)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 0 C + 1, by linarith [le_max_left (0:ℝ) C], ?_⟩
  intro k
  have kh : (k:ℝ)^1 / ((2:ℝ)^u)^k ≤ C := hC (Set.mem_range_self k)
  rw [pow_one, div_le_iff₀ (by positivity)] at kh
  have hl := one_le_pow₀ (Real.one_lt_rpow (x:=2) (by norm_num) hu).le (n:=k)
  rw [add_mul, one_mul]
  exact add_le_add (kh.trans (mul_le_mul_of_nonneg_right
    (le_max_right (0:ℝ) C) (by positivity))) hl

/-- The elementary divisor estimate, with a uniform constant even for small inputs. -/
theorem tau_bound {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → (L.divisors.card:ℝ) ≤ C * (L:ℝ)^u := by
  obtain ⟨M,hM,hk⟩ := exponent_bound hu
  let K := ⌈(2:ℝ)^(1/u)⌉₊
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let cost := fun p : ℕ => if p < K then M else 1
  have hl (p : ℕ) (hp : p.Prime) (k : ℕ) :
      (k:ℝ)+1 ≤ cost p * ((p:ℝ)^k)^u := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [← Real.rpow_pow_comm (by positivity)]
    dsimp only [cost]
    split_ifs with h
    · exact (hk k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hp2 hu.le) k) hMp.le)
    · have hp' : (2:ℝ)^(1/u) ≤ (p:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_of_not_gt h))
      have ht := Real.rpow_le_rpow (by positivity) hp' hu.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hu.ne', Real.rpow_one] at ht
      rw [one_mul]
      have hs : k+1 ≤ 2^k := Nat.lt_two_pow_self
      exact (show (k:ℝ)+1 ≤ (2:ℝ)^k by exact_mod_cast hs).trans
        (pow_le_pow_left₀ (by norm_num) ht k)
  refine ⟨M^K, by positivity, ?_⟩
  intro L hL
  have hc : ∏ p ∈ L.primeFactors, cost p ≤ M ^ K := by
    simp only [cost, prod_ite, prod_const_one, mul_one, prod_const]
    refine pow_le_pow_right₀ hM ?_
    rw [← card_range K]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (by simpa only [card_range] using (mem_filter.mp hp).2)
  calc
    (L.divisors.card:ℝ) = ∏ p ∈ L.primeFactors, ((L.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hL.ne']
      simp
    _ ≤ ∏ p ∈ L.primeFactors, cost p * ((p:ℝ)^(L.factorization p))^u := by
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      exact fun p hp => hl p (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ L.primeFactors, cost p) * (L:ℝ)^u := by
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      have hf := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hL.ne')
      simp only [Nat.cast_prod, Nat.cast_pow] at hf
      rw [← hf]
    _ ≤ M^K * (L:ℝ)^u := mul_le_mul_of_nonneg_right hc (by positivity)


theorem divisor_sum_bound {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 0 < N →
      ∑ L ∈ Icc 1 N, ((L.divisors.card:ℝ)^4 / (L:ℝ)) ≤ B * ((N:ℝ)^u)^5 := by
  obtain ⟨C,hC,ht⟩ := tau_bound hu
  refine ⟨C^4 * (1 + 1/u), by positivity, ?_⟩
  intro N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by positivity
  have hn : 1 ≤ (N:ℝ)^u := Real.one_le_rpow hN' hu.le
  have hlo : Real.log N ≤ 1/u * (N:ℝ)^u := by
    have hm := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)^u by positivity)
    rw [Real.log_rpow hp] at hm
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hu]
    linarith
  have hsum : (∑ L ∈ Icc 1 N, (L:ℝ)⁻¹) ≤ (1+1/u) * (N:ℝ)^u := by
    have ht' := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at ht'
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at ht'
    rw [add_mul, one_mul]
    exact ht'.trans (add_le_add hn hlo)
  calc
    _ ≤ ∑ L ∈ Icc 1 N, (C * (N:ℝ)^u)^4 * (L:ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro L hL
      obtain ⟨h1,h2⟩ := mem_Icc.mp hL
      have hl := (ht L h1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg L) (Nat.cast_le.mpr h2) hu.le) hC.le)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 4) (by positivity)
    _ = (C * (N:ℝ)^u)^4 * (∑ L ∈ Icc 1 N, (L:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ (C * (N:ℝ)^u)^4 * ((1+1/u) * (N:ℝ)^u) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Rational differences with multiplicities have essentially minimal additive energy. -/
theorem rational_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
      ∑ x ∈ (tags P ×ˢ tags P).image delta, ((fiber P x).card:ℝ)^2 ≤ C * (P:ℝ)^(4+ε) := by
  obtain ⟨B,hB,h⟩ := divisor_sum_bound (show 0 < ε / 20 by positivity)
  refine ⟨3^4 * B, by positivity, ?_⟩
  intro P hP
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hexp : (((P^4:ℕ):ℝ)^(ε/20))^5 = (P:ℝ)^ε := by
    rw [Nat.cast_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
    congr 1
    ring
  have h₄ : (P:ℝ)^(4+ε) = (P:ℝ)^4 * (P:ℝ)^ε := by
    rw [Real.rpow_add hP']
    norm_num
  rw [fiber_energy]
  apply (divisor_bound P).trans
  calc
    _ ≤ (3*(P:ℝ))^4 * (B * (((P^4:ℕ):ℝ)^(ε/20))^5) :=
      mul_le_mul_of_nonneg_left (h _ (by positivity)) (by positivity)
    _ = _ := by rw [hexp, h₄]; ring

end WangRationalEnergy


namespace WangSieve

open WangRationalEnergy Finset
open scoped ComplexConjugate

noncomputable section

abbrev TagPair := Label × Label

def pairs (P : ℕ) := tags P ×ˢ tags P

def support (P : ℕ) := (pairs P).image delta

def R (p : TagPair) := p.1.1 * p.2.1

def detNum (p : TagPair) : ℤ := p.1.2 * (p.2.1:ℤ) - p.2.2 * (p.1.1:ℤ)

lemma pair_spec {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    (((1 ≤ p.1.1 ∧ p.1.1 ≤ P) ∧ (-(P:ℤ) ≤ p.1.2 ∧ p.1.2 ≤ P)) ∧
      ((1 ≤ p.2.1 ∧ p.2.1 ≤ P) ∧ (-(P:ℤ) ≤ p.2.2 ∧ p.2.2 ≤ P))) := by
  simpa only [pairs, tags, mem_product, mem_Icc] using hp

lemma denom_spec {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    1 ≤ R p ∧ R p ≤ P^2 := by
  have h := pair_spec hp
  exact ⟨Nat.mul_pos h.1.1.1 h.2.1.1, by rw [sq]; exact Nat.mul_le_mul h.1.1.2 h.2.1.2⟩

lemma detNum_le {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    (detNum p).natAbs ≤ 2*P^2 := by
  have h := pair_spec hp
  unfold detNum
  apply (Int.natAbs_sub_le _ _).trans
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  rw [two_mul, sq]
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) h.2.1.2) (Nat.mul_le_mul (by omega) h.1.1.2)

lemma delta_repr {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    delta p = Rat.divInt (detNum p) (R p) := by
  have h := pair_spec hp
  have h1 : (p.1.1:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1.1.1)
  have h2 : (p.2.1:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.2.1.1)
  rw [Rat.divInt_eq_div]
  simp only [delta, detNum, R, Int.cast_natCast, Int.cast_mul, Int.cast_sub, Nat.cast_mul]
  field_simp

lemma delta_den_dvd {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    (delta p).den ∣ R p := by
  rw [delta_repr hp]
  exact Int.ofNat_dvd.mp (Rat.den_dvd _ _)

lemma rectangle {P : ℕ} {x : ℚ} (hx : x ∈ support P) :
    x.num.natAbs ≤ 2*P^2 ∧ x.den ≤ P^2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have h := denom_spec hp
  refine ⟨?_, (Nat.le_of_dvd h.1 (delta_den_dvd hp)).trans h.2⟩
  rw [delta_repr hp]
  by_cases hd : detNum p = 0
  · simp [hd]
  · have hd' := Rat.num_dvd (detNum p) (b := (R p:ℤ))
      (by exact_mod_cast (Nat.ne_of_gt h.1))
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr hd')).trans
      (detNum_le hp)

lemma delta_cross {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) :
    (delta p).num * (R p:ℤ) = detNum p * ((delta p).den:ℤ) := by
  have h := (denom_spec hp).1
  refine (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr (delta p).den_nz)
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt h))).mp ?_
  rw [Rat.num_divInt_den]
  exact delta_repr hp

def arg (q : ℕ) (t : (ZMod q)ˣ) (l : Label) : ZMod q :=
  (t:ZMod q)*(l.2:ZMod q)*(l.1:ZMod q)⁻¹

lemma arg_sub {P : ℕ} {p : TagPair} (hp : p ∈ pairs P) (q : ℕ) (t : (ZMod q)ˣ)
    (h : (R p).Coprime q) :
    arg q t p.1 - arg q t p.2 =
      (t:ZMod q) * ((delta p).num:ZMod q) * ((delta p).den:ZMod q)⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one p.1.1 (Nat.coprime_mul_iff_left.mp h).1
  have h2 := ZMod.coe_mul_inv_eq_one p.2.1 (Nat.coprime_mul_iff_left.mp h).2
  have hd := ZMod.coe_mul_inv_eq_one (delta p).den (Nat.Coprime.of_dvd_left (delta_den_dvd hp) h)
  have he := congrArg (Int.cast : ℤ → ZMod q) (delta_cross hp)
  simp only [detNum, R, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] at he
  let n₁ : ZMod q := ↑p.1.1
  let n₂ : ZMod q := ↑p.2.1
  let d : ZMod q := ↑(delta p).den
  let u : ZMod q := ↑(delta p).num
  let a : ZMod q := ↑p.1.2
  let b : ZMod q := ↑p.2.2
  change (t:ZMod q)*a*n₁⁻¹ - (t:ZMod q)*b*n₂⁻¹ = (t:ZMod q)*u*d⁻¹
  change u * (n₁*n₂) = (a*n₂-b*n₁)*d at he
  change n₁*n₁⁻¹ = 1 at h1
  change n₂*n₂⁻¹ = 1 at h2
  change d*d⁻¹ = 1 at hd
  calc
    _ = (t:ZMod q)*(a*n₁⁻¹*(n₂*n₂⁻¹) - b*n₂⁻¹*(n₁*n₁⁻¹))*(d*d⁻¹) := by
      rw [h1,h2,hd]; ring
    _ = (t:ZMod q)*((a*n₂-b*n₁)*d)*n₁⁻¹*n₂⁻¹*d⁻¹ := by ring
    _ = (t:ZMod q)*u*(n₁*n₁⁻¹)*(n₂*n₂⁻¹)*d⁻¹ := by rw [← he]; ring
    _ = _ := by rw [h1,h2]; ring

lemma phase_sub {P : ℕ} {p : TagPair} (hp : p ∈ pairs P)
    (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) (h : (R p).Coprime q) :
    ZMod.stdAddChar (arg q t p.1) * conj (ZMod.stdAddChar (arg q t p.2)) =
      phase q t (delta p) := by
  unfold phase
  rw [← arg_sub hp q t h, sub_eq_add_neg, AddChar.map_add_eq_mul]
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv]

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset
open scoped ComplexConjugate

noncomputable section

def Z (P : ℕ) (b : Label → ℂ) (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) : ℂ :=
  ∑ l ∈ (tags P).filter (fun l => l.1.Coprime q), b l * ZMod.stdAddChar (arg q t l)

def wedge (b : Label → ℂ) (p : TagPair) : ℂ := b p.1 * conj (b p.2)

def mu (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)

def layer (P d : ℕ) (x : ℚ) : Finset TagPair :=
  (fiber P x).filter (fun p => d ∣ R p)

def coeff (P : ℕ) (b : Label → ℂ) (d : ℕ) (x : ℚ) : ℂ :=
  ∑ p ∈ layer P d x, mu d * wedge b p

lemma mu_norm (d : ℕ) : ‖mu d‖ ≤ 1 := by
  unfold mu
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

lemma mu_mask (q u : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, if d ∣ u then mu d else 0) =
      if u.Coprime q then 1 else 0 := by
  have h : q.divisors.filter (fun d => d ∣ u) = (u.gcd q).divisors := by
    have hg := (Nat.gcd_pos_of_pos_right u (Nat.pos_of_ne_zero hq)).ne'
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [← sum_filter, h]
  unfold mu
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp [Nat.coprime_iff_gcd_eq_one]

lemma expand_square (P : ℕ) (b : Label → ℂ) (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) :
    Z P b q t * conj (Z P b q t) =
      ∑ p ∈ pairs P, if (R p).Coprime q then wedge b p * phase q t (delta p) else 0 := by
  let s := (tags P).filter (fun l => l.1.Coprime q)
  have hs : (pairs P).filter (fun p => (R p).Coprime q) = s ×ˢ s := by
    ext p
    simp only [pairs, s, mem_product, mem_filter, R, Nat.coprime_mul_iff_left]
    tauto
  rw [← sum_filter, hs, sum_product]
  unfold Z
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  refine sum_congr rfl ?_
  intro c hc
  obtain ⟨ha,hqa⟩ := mem_filter.mp ha
  obtain ⟨hc,hqc⟩ := mem_filter.mp hc
  have hp : (a,c) ∈ pairs P := mem_product.mpr ⟨ha,hc⟩
  have h : (R (a,c)).Coprime q := Nat.coprime_mul_iff_left.mpr ⟨hqa,hqc⟩
  rw [map_mul, ← phase_sub hp q t h]
  dsimp only [wedge]
  ring

lemma collect (P : ℕ) (b : Label → ℂ) (q : ℕ) [NeZero q] (t : (ZMod q)ˣ)
    (d : ℕ) :
    transform (support P) (coeff P b d) q t =
      ∑ p ∈ pairs P,
       if (delta p).den.Coprime q then
         (if d ∣ R p then mu d else 0) * (wedge b p * phase q t (delta p))
       else 0 := by
  have hm (p : TagPair) (hp : p ∈ pairs P) : delta p ∈ support P :=
    mem_image_of_mem delta hp
  unfold transform
  rw [sum_filter, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl ?_
  intro x _
  change (if x.den.Coprime q then coeff P b d x * phase q t x else 0) =
    ∑ p ∈ fiber P x,
      if (delta p).den.Coprime q then
        (if d ∣ R p then mu d else 0) * (wedge b p * phase q t (delta p))
      else 0
  by_cases h : x.den.Coprime q
  · rw [ite_eq_left h, coeff, layer, sum_filter, sum_mul]
    refine sum_congr rfl ?_
    intro p hp
    have he : delta p = x := (mem_filter.mp hp).2
    rw [he, ite_eq_left h]
    by_cases hd : d ∣ R p
    · rw [ite_eq_left hd, ite_eq_left hd, mul_assoc]
    · rw [ite_eq_right hd, ite_eq_right hd, zero_mul, zero_mul]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro p hp
    rw [show delta p = x from (mem_filter.mp hp).2, ite_eq_right h]

lemma decompose_square (P : ℕ) (b : Label → ℂ) (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) :
    Z P b q t * conj (Z P b q t) =
      ∑ d ∈ q.divisors, transform (support P) (coeff P b d) q t := by
  rw [expand_square]
  simp_rw [collect]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p hp
  by_cases h : (delta p).den.Coprime q
  · simp only [ite_eq_left h]
    rw [← sum_mul, mu_mask q _ (NeZero.ne q)]
    split_ifs <;> simp
  · have hn : ¬ (R p).Coprime q := fun hh =>
      h (Nat.Coprime.of_dvd_left (delta_den_dvd hp) hh)
    simp [hn, h]

lemma norm_sq_sum_le {α : Type} (s : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ s, f a‖^2 ≤ (s.card:ℝ) * ∑ a ∈ s, ‖f a‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun a => ‖f a‖)

lemma fourth_local (P : ℕ) (b : Label → ℂ) (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) :
    ‖Z P b q t‖^4 ≤ (q.divisors.card:ℝ) *
      ∑ d ∈ q.divisors, ‖transform (support P) (coeff P b d) q t‖^2 := by
  have h := norm_sq_sum_le q.divisors (fun d => transform (support P) (coeff P b d) q t)
  rw [← decompose_square, norm_mul, Complex.norm_conj, ← sq, ← pow_mul] at h
  exact h

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset
open scoped ComplexConjugate

noncomputable section

lemma layer_mem {P d : ℕ} {x : ℚ} {p : TagPair} (hp : p ∈ layer P d x) : p ∈ pairs P :=
  (mem_filter.mp (mem_filter.mp hp).1).1

lemma coeff_sq {P : ℕ} {b : Label → ℂ} {B : ℝ}
    (hb : ∀ l ∈ tags P, ‖b l‖ ≤ B) (d : ℕ) (x : ℚ) :
    ‖coeff P b d x‖^2 ≤ ((fiber P x).card:ℝ) * (((layer P d x).card:ℝ) * B^4) := by
  refine (norm_sq_sum_le (layer P d x) (fun p => mu d * wedge b p)).trans ?_
  have hc : ((layer P d x).card:ℝ) ≤ (fiber P x).card := by
    exact_mod_cast (card_filter_le (fiber P x) (fun p => d ∣ R p))
  refine mul_le_mul hc ?_ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have h0 (p : TagPair) (hp : p ∈ layer P d x) :
      ‖mu d * wedge b p‖^2 ≤ B^4 := by
    obtain ⟨h1,h2⟩ := mem_product.mp (layer_mem hp)
    have h1' := hb _ h1
    have h2' := hb _ h2
    have hB := (norm_nonneg _).trans h1'
    rw [norm_mul, wedge, norm_mul, Complex.norm_conj]
    calc
      _ ≤ (1*(B*B))^2 := by gcongr; exact mu_norm d
      _ = _ := by ring
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h0

lemma sum_layer_count {P : ℕ} {T : ℝ}
    (ht : ∀ N : ℕ, 1 ≤ N → N ≤ P^2 → (N.divisors.card:ℝ) ≤ T)
    (s : Finset ℕ) (x : ℚ) :
    (∑ d ∈ s, ((layer P d x).card:ℝ)) ≤ (fiber P x).card * T := by
  have h1 (d : ℕ) : ((layer P d x).card:ℝ) =
      ∑ p ∈ fiber P x, if d ∣ R p then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [h1]
  rw [sum_comm]
  have h2 (p : TagPair) (hp : p ∈ fiber P x) :
      (∑ d ∈ s, if d ∣ R p then (1:ℝ) else 0) ≤ T := by
    obtain ⟨hpos,hle⟩ := denom_spec (show p ∈ pairs P from (mem_filter.mp hp).1)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    apply le_trans _ (ht _ hpos hle)
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, Nat.ne_of_gt hpos⟩
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h2

lemma all_coeff_sq {P : ℕ} {b : Label → ℂ} {B T : ℝ}
    (hb : ∀ l ∈ tags P, ‖b l‖ ≤ B)
    (ht : ∀ N : ℕ, 1 ≤ N → N ≤ P^2 → (N.divisors.card:ℝ) ≤ T)
    (s : Finset ℕ) :
    ∑ d ∈ s, ∑ x ∈ support P, ‖coeff P b d x‖^2 ≤ T * B^4 * energy P := by
  rw [sum_comm, ← fiber_energy, mul_sum]
  refine sum_le_sum ?_
  intro x _
  calc
    _ ≤ ∑ d ∈ s, ((fiber P x).card:ℝ) * (((layer P d x).card:ℝ) * B^4) :=
      sum_le_sum (fun d _ => coeff_sq hb d x)
    _ = ((fiber P x).card:ℝ) * ((∑ d ∈ s, ((layer P d x).card:ℝ)) * B^4) := by
      rw [← mul_sum, ← sum_mul]
    _ ≤ ((fiber P x).card:ℝ) * (((fiber P x).card * T) * B^4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_layer_count ht s x) (by positivity)) (by positivity)
    _ = _ := by ring

def fourth (P : ℕ) (b : Label → ℂ) (H : ℕ) : ℝ :=
  ∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ, ‖Z P b (i+1) t‖^4

lemma global_fourth {H : ℕ} {T : ℝ}
    (ht : ∀ q : ℕ, 1 ≤ q → q ≤ H → (q.divisors.card:ℝ) ≤ T)
    (P : ℕ) (b : Label → ℂ) :
    fourth P b H ≤ T * ∑ d ∈ Icc 1 H,
      ∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ,
        ‖transform (support P) (coeff P b d) (i+1) t‖^2 := by
  unfold fourth
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hl : i+1 ≤ H := mem_range.mp hi
  have hsub : (i+1).divisors ⊆ Icc 1 H := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd' (by omega),
      (Nat.le_of_dvd (by omega) hd').trans hl⟩
  have hT := ht _ (Nat.succ_pos i) hl
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro t _
  exact (fourth_local P b (i+1) t).trans (mul_le_mul hT
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hT))

theorem fourth_from_rectangular {H P : ℕ} {b : Label → ℂ} {B T U V : ℝ}
    (hb : ∀ l ∈ tags P, ‖b l‖ ≤ B) (ht : 0 ≤ T) (hv : 0 ≤ V)
    (ht' : ∀ q : ℕ, 1 ≤ q → q ≤ H → (q.divisors.card:ℝ) ≤ T)
    (hu' : ∀ N : ℕ, 1 ≤ N → N ≤ P^2 → (N.divisors.card:ℝ) ≤ U)
    (hs : ∀ w : ℚ → ℂ,
      (∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ,
        ‖transform (support P) w (i+1) t‖^2) ≤ V * ∑ x ∈ support P, ‖w x‖^2) :
    fourth P b H ≤ T * (V * (U * B^4 * energy P)) := by
  apply (global_fourth ht' P b).trans
  refine mul_le_mul_of_nonneg_left ?_ ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (all_coeff_sq hb hu' (Icc 1 H)) hv)
  rw [mul_sum]
  exact sum_le_sum (fun d _ => hs (coeff P b d))

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

def FourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ H P : ℕ, 1 ≤ H → 1 ≤ P →
    ∀ (B : ℝ) (b : Label → ℂ), (∀ l ∈ tags P, ‖b l‖ ≤ B) →
    fourth P b H ≤ C * ((H:ℝ)*P)^ε * ((H:ℝ)^2 + (P:ℝ)^4) * B^4 * (P:ℝ)^4

lemma growth_compare {H P u : ℝ} (hH : 1 ≤ H) (hP : 1 ≤ P) (hu : 0 < u) :
    (H * (2 * P^2) * P^2)^u ≤ 2^u * ((H*P)^u)^4 := by
  have hhp : 0 < H * P := mul_pos (by linarith) (by linarith)
  rw [Real.rpow_pow_comm hhp.le, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hu.le
  rw [mul_pow]
  calc
    _ = 2 * (H * P^4) := by ring
    _ ≤ 2 * (H^4 * P^4) := by gcongr; exact le_self_pow₀ hH (by decide)

theorem fourth_of_rational_sieve (hs : RationalSieve) : FourthBound := by
  intro ε hε
  let u : ℝ := ε/8
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨C,hC,hτ⟩ := tau_bound hu
  obtain ⟨D,hD,hA⟩ := hs u hu
  obtain ⟨E,hE,hE'⟩ := rational_energy hu
  refine ⟨C^2 * D * E * 2^u * 2, by positivity, ?_⟩
  intro H P hH hP B b hb
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  let X := (H:ℝ)*P
  let Y := X^u
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hxp : (P:ℝ) ≤ X := by
    unfold X
    exact le_mul_of_one_le_left (by positivity) hH'
  have hxh : (H:ℝ) ≤ X := by
    unfold X
    exact le_mul_of_one_le_right (by positivity) hP'
  have ht (q : ℕ) (hq : 1 ≤ q) (h : q ≤ H) : (q.divisors.card:ℝ) ≤ C * Y :=
    (hτ q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      ((Nat.cast_le.mpr h).trans hxh) hu.le) hC.le)
  have hv (q : ℕ) (hq : 1 ≤ q) (h : q ≤ P^2) : (q.divisors.card:ℝ) ≤ C * Y^2 := by
    apply (hτ q hq).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold Y
    rw [Real.rpow_pow_comm hx.le]
    refine Real.rpow_le_rpow (Nat.cast_nonneg q) ?_ hu.le
    have hq' : (q:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast h
    exact hq'.trans (pow_le_pow_left₀ (by positivity) hxp _)
  have he : energy P ≤ E * ((P:ℝ)^4 * Y) := by
    rw [← fiber_energy]
    refine (hE' P hP).trans ?_
    rw [Real.rpow_add (show (0:ℝ) < P by positivity)]
    have hk : (P:ℝ)^(4:ℝ) = (P:ℝ)^4 := by norm_num
    rw [hk]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hxp hu.le) (by positivity)) hE.le
  let V := D * ((H:ℝ)*(2*P^2:ℕ)*(P^2:ℕ))^u * ((H:ℝ)^2 + ((2*P^2:ℕ):ℝ)*(P^2:ℕ))
  have ha (w : ℚ → ℂ) :
      (∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ, ‖transform (support P) w (i+1) t‖^2) ≤
        V * ∑ x ∈ support P, ‖w x‖^2 :=
    hA H (2*P^2) (P^2) hH (by change 0 < 2 * P^2; positivity) (by change 0 < P^2; positivity) (support P) w
      (fun _ hx' => rectangle hx')
  have hV : 0 ≤ V := by unfold V; positivity
  have hV' : V ≤ D * (2^u * Y^4) * (2 * ((H:ℝ)^2 + (P:ℝ)^4)) := by
    unfold V
    push_cast
    refine mul_le_mul (mul_le_mul_of_nonneg_left (growth_compare hH' hP' hu) hD.le)
      ?_ (by positivity) (by positivity)
    nlinarith [sq_nonneg (H:ℝ)]
  have hy8 : Y^8 = ((H:ℝ)*P)^ε := by
    unfold Y
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    unfold u
    norm_num
  refine (fourth_from_rectangular hb (by positivity : 0 ≤ C * Y) hV ht hv ha).trans ?_
  calc
    _ ≤ C * Y * (V * (C * Y^2 * B^4 * (E * ((P:ℝ)^4 * Y)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (by positivity)) hV) (by positivity)
    _ ≤ C * Y * (D * (2^u * Y^4) * (2 * ((H:ℝ)^2 + (P:ℝ)^4)) *
         (C * Y^2 * B^4 * (E * ((P:ℝ)^4 * Y)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV' (by positivity)) (by positivity)
    _ = _ := by rw [← hy8]; ring

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

lemma weighted_square {ι : Type} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (a : ι → ℝ) :
    (∑ i ∈ s, w i * a i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (a i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i)) =
      ∑ i ∈ s, w i * a i := sum_congr rfl (fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)])
  have h2 : (∑ i ∈ s, Real.sqrt (w i)^2) = ∑ i ∈ s, w i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have h3 : (∑ i ∈ s, (Real.sqrt (w i) * a i)^2) =
      ∑ i ∈ s, w i * (a i)^2 := sum_congr rfl (fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)])
  rwa [h1,h2,h3] at h

lemma weighted_fourth {ι : Type} {s : Finset ι} {w : ι → ℝ} {v : ι → ℂ}
    (hv : ∀ i ∈ s, ‖v i‖ ≤ w i) (a : ι → ℂ) :
    ‖∑ i ∈ s, v i * a i‖^4 ≤ (∑ i ∈ s, w i)^3 * ∑ i ∈ s, w i * ‖a i‖^4 := by
  have hw (i : ι) (hi : i ∈ s) : 0 ≤ w i := (norm_nonneg _).trans (hv i hi)
  have hh : ‖∑ i ∈ s, v i * a i‖ ≤ ∑ i ∈ s, w i * ‖a i‖ := by
    apply (norm_sum_le s _).trans
    exact sum_le_sum (fun i hi => by rw [norm_mul]
                                     exact mul_le_mul_of_nonneg_right (hv i hi) (norm_nonneg _))
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    (weighted_square hw (fun i => ‖a i‖))
  have h2 := weighted_square hw (fun i => ‖a i‖^2)
  have h1' := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h1'
  have h := h1'.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  simp only [← pow_mul, Nat.reduceMul] at h
  rw [← mul_assoc, ← pow_succ] at h
  exact h

def varyingFourth (P : ℕ) (b : ℕ → Label → ℂ) (H : ℕ) : ℝ :=
  ∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ, ‖Z P (b (i+1)) (i+1) t‖^4

lemma vary_by_modes {ι : Type} {s : Finset ι} {w : ι → ℝ} {u : ℕ → ι → ℂ}
    {a : ι → Label → ℂ} {P H : ℕ} {b : ℕ → Label → ℂ} {K : ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hu : ∀ i ∈ range H, ∀ j ∈ s, ‖u (i+1) j‖ ≤ w j)
    (hb : ∀ i ∈ range H, ∀ l ∈ tags P, b (i+1) l = ∑ j ∈ s, u (i+1) j * a j l)
    (hk : ∀ j ∈ s, fourth P (a j) H ≤ K) :
    varyingFourth P b H ≤ (∑ j ∈ s, w j)^4 * K := by
  have hz (i : ℕ) (hi : i ∈ range H) (t : (ZMod (i+1))ˣ) :
      Z P (b (i+1)) (i+1) t = ∑ j ∈ s, u (i+1) j * Z P (a j) (i+1) t := by
    unfold Z
    simp_rw [mul_sum]
    rw [sum_comm (s:=s)]
    refine sum_congr rfl ?_
    intro l hl
    rw [hb i hi l (mem_filter.mp hl).1, sum_mul]
    exact sum_congr rfl (fun j _ => mul_assoc _ _ _)
  have hw0 := sum_nonneg hw
  calc
    varyingFourth P b H ≤ ∑ i ∈ range H, ∑ t : (ZMod (i+1))ˣ,
        (∑ j ∈ s, w j)^3 * ∑ j ∈ s, w j * ‖Z P (a j) (i+1) t‖^4 := by
      refine sum_le_sum ?_
      intro i hi
      refine sum_le_sum ?_
      intro t _
      rw [hz i hi t]
      exact weighted_fourth (hu i hi) (fun j => Z P (a j) (i+1) t)
    _ = (∑ j ∈ s, w j)^3 * ∑ j ∈ s, w j * fourth P (a j) H := by
      simp_rw [← mul_sum]
      unfold fourth
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm (s:=s)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ (∑ j ∈ s, w j)^3 * ∑ j ∈ s, w j * K :=
      mul_le_mul_of_nonneg_left (sum_le_sum
        (fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (hw j hj))) (by positivity)
    _ = _ := by rw [← sum_mul, ← mul_assoc, ← pow_succ]

def Variation (P H : ℕ) (b : ℕ → Label → ℂ) (B : ℝ) : Prop :=
  (∀ l ∈ tags P, b 0 l = 0) ∧
  ∃ w : ℕ → ℝ, (∀ j ∈ range H, 0 ≤ w j) ∧ (∑ j ∈ range H, w j) ≤ B ∧
    ∀ j ∈ range H, ∀ l ∈ tags P, ‖b (j+1) l - b j l‖ ≤ w j

lemma variation_bound {P H : ℕ} {b : ℕ → Label → ℂ} {B K : ℝ}
    (hv : Variation P H b B) (hk : 0 ≤ K)
    (ht : ∀ b' : Label → ℂ, (∀ l ∈ tags P, ‖b' l‖ ≤ 1) → fourth P b' H ≤ K) :
    varyingFourth P b H ≤ B^4 * K := by
  obtain ⟨h0, w, hw, hB, hc⟩ := hv
  let a (j : ℕ) (l : Label) := (b (j+1) l - b j l) / (w j:ℂ)
  let u (q j : ℕ) := if j < q then (w j:ℂ) else 0
  have hu (i : ℕ) (_ : i ∈ range H) (j : ℕ) (hj : j ∈ range H) :
      ‖u (i+1) j‖ ≤ w j := by
    unfold u
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (hw j hj)]
    · rw [norm_zero]; exact hw j hj
  have ha (j : ℕ) (hj : j ∈ range H) : fourth P (a j) H ≤ K := by
    apply ht
    intro l hl
    unfold a
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw j hj)]
    rcases (hw j hj).eq_or_lt with he|hp
    · simp [← he]
    · exact (div_le_one hp).mpr (hc j hj l hl)
  have hb (i : ℕ) (hi : i ∈ range H) (l : Label) (hl : l ∈ tags P) :
      b (i+1) l = ∑ j ∈ range H, u (i+1) j * a j l := by
    have hs : range (i+1) ⊆ range H := range_mono (mem_range.mp hi)
    rw [← sum_subset hs (f:=fun j => u (i+1) j * a j l) (fun j _ h => by
      simp only [mem_range] at h
      rw [show u (i+1) j = 0 from ite_eq_right h, zero_mul])]
    have hf (j : ℕ) (hj : j ∈ range (i+1)) :
        u (i+1) j * a j l = b (j+1) l - b j l := by
      rw [show u (i+1) j = (w j:ℂ) from ite_eq_left (mem_range.mp hj)]
      by_cases he : w j = 0
      · have hz := norm_le_zero_iff.mp ((hc j (hs hj) l hl).trans_eq he)
        rw [he, Complex.ofReal_zero, zero_mul, hz]
      · unfold a
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)
    rw [sum_congr rfl hf, sum_range_sub (fun j => b j l), h0 l hl, sub_zero]
  exact (vary_by_modes hw hu hb ha).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hB 4) hk)

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

def average {ι : Type} (s : Finset ι) (f : ι → ℂ) : ℂ :=
  (∑ i ∈ s, f i) / (s.card:ℂ)

def centered {ι : Type} (s : Finset ι) (f : ι → ℂ) (i : ι) := f i - average s f

lemma fourth_sub (a b : ℂ) :
    ‖a-b‖^4 ≤ 8 * (‖a‖^4 + ‖b‖^4) := by
  have h : (‖a‖ + ‖b‖)^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 4).trans
  calc
    _ = ((‖a‖ + ‖b‖)^2)^2 := by ring
    _ ≤ (2*(‖a‖^2 + ‖b‖^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h _
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖^2 - ‖b‖^2)]

lemma fourth_mean {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (s.card:ℝ) * ‖average s f‖^4 ≤ ∑ i ∈ s, ‖f i‖^4 := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  have hpos : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h := weighted_fourth (s:=s) (v:=fun _ => (1:ℂ)) (w:=fun _ => 1)
    (fun _ _ => by simp) f
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [average, norm_div, Complex.norm_natCast, div_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ (s.card:ℝ) * ((s.card:ℝ)^3 * ∑ i ∈ s, ‖f i‖^4) :=
      mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by ring

lemma fourth_centered {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ∑ i ∈ s, ‖centered s f i‖^4 ≤ 16 * ∑ i ∈ s, ‖f i‖^4 := by
  calc
    _ ≤ ∑ i ∈ s, 8 * (‖f i‖^4 + ‖average s f‖^4) :=
      sum_le_sum fun i _ => fourth_sub (f i) (average s f)
    _ = 8 * ((∑ i ∈ s, ‖f i‖^4) + (s.card:ℝ) * ‖average s f‖^4) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith only [fourth_mean s f]

def unitsBelow (q : ℕ) := (range q).filter (fun a => a.Coprime q)

def toUnit (q a : ℕ) : (ZMod q)ˣ :=
  if ha : a.Coprime q then ZMod.unitOfCoprime a ha else 1

def inversePoint (q c a : ℕ) : (ZMod q)ˣ := (toUnit q c * toUnit q a)⁻¹

lemma lift_bound {q : ℕ} [NeZero q] (g c : ℕ) (f : (ZMod q)ˣ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ a ∈ unitsBelow (g*q), f (inversePoint q c a) ≤ (g:ℝ) * ∑ t, f t := by
  let i := fun a : ℕ => (a / q, inversePoint q c a)
  let s := unitsBelow (g*q)
  have hs : s.image i ⊆ range g ×ˢ (univ : Finset (ZMod q)ˣ) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have hlt := mem_range.mp (mem_filter.mp ha).1
    exact mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hlt), mem_univ _⟩
  have hinj : Set.InjOn i ↑s := by
    intro a ha b hb he
    have hqa := (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).2
    have hqb := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hb).2).2
    have hdiv : a / q = b / q := congrArg Prod.fst he
    have h2 : inversePoint q c a = inversePoint q c b := congrArg Prod.snd he
    have hu : toUnit q a = toUnit q b := mul_left_cancel (inv_injective h2)
    have heq := congrArg Units.val hu
    simp only [toUnit, dite_eq_left hqa, dite_eq_left hqb, ZMod.coe_unitOfCoprime] at heq
    have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff a b q).mp heq
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
      _ = b % q + q * (b / q) := by rw [hmod, hdiv]
      _ = b := Nat.mod_add_div b q
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun z => f z.2) hs
    (fun z _ _ => hf z.2)
  rw [sum_image hinj, sum_product] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  exact hsum

def sample (P : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ) (i a : ℕ) : ℂ :=
  Z P (b (i+1)) (i+1) (inversePoint (i+1) (c (i+1)) a)

def adjusted (P g : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ) (i : ℕ) : ℕ → ℂ :=
  centered (unitsBelow (g*(i+1))) (sample P b c i)

lemma lifted_fourth (P g H : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ) :
    (∑ i ∈ range H, ∑ a ∈ unitsBelow (g*(i+1)), ‖adjusted P g b c i a‖^4) ≤
      16 * (g:ℝ) * varyingFourth P b H := by
  unfold varyingFourth
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  apply (fourth_centered _ _).trans
  rw [mul_assoc (16:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (lift_bound (q:=i+1) g (c (i+1)) (fun t => ‖Z P (b (i+1)) (i+1) t‖^4)
      (fun _ => by positivity)) (by norm_num)

end
end WangSieve

namespace WangSieve

open Finset

noncomputable section

def location (q a : ℕ) (β : ℝ) : UnitAddCircle :=
  (((a:ℝ)/q + β : ℝ) : UnitAddCircle)

def spectral (A : Finset ℤ) (q a : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ A, fourier n (location q a β)

lemma spectral_sq (A : Finset ℤ) (q a : ℕ) (β : ℝ) :
    ((‖spectral A q a β‖^2 : ℝ) : ℂ) =
      ∑ n ∈ A, ∑ m ∈ A, fourier (n-m) (location q a β) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', spectral, map_sum, sum_mul_sum]
  simp_rw [sub_eq_add_neg, fourier_add, fourier_neg]

/-- Discrete orthogonality in an arbitrary translate of the entire grid of order q.
The change of variables by ZMod.val follows AlpogeWangPoissonUnitLift. -/
lemma grid_sum (q : ℕ) [NeZero q] (β : ℝ) (n : ℤ) :
    ‖∑ a ∈ range q, fourier n (location q a β)‖ =
      if q ∣ n.natAbs then (q:ℝ) else 0 := by
  have factor (a : ℕ) :
      fourier n (location q a β) =
        fourier n ((β:ℝ):UnitAddCircle) * ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) := by
    have hc := ZMod.stdAddChar_coe (N := q) ((a : ℤ)*n)
    push_cast at hc
    rw [hc, location, fourier_coe_apply, fourier_coe_apply]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hs : (∑ a ∈ range q, ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))) =
      ∑ x : ZMod q, ZMod.stdAddChar (x*(n:ZMod q)) := by
    apply sum_bij' (fun (a : ℕ) _ => (a : ZMod q)) (fun (x : ZMod q) _ => x.val)
    · simp
    · intro x _; exact mem_range.mpr x.val_lt
    · intro a ha; exact ZMod.val_natCast_of_lt (mem_range.mp ha)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intros; rfl
  simp_rw [factor]
  rw [← mul_sum, hs, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    norm_mul, Complex.norm_natCast, ZMod.card]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, Nat.cast_ite,
    Complex.norm_exp]

lemma spectral_grid (A : Finset ℤ) (q : ℕ) [NeZero q] (β : ℝ) :
    (∑ a ∈ range q, ‖spectral A q a β‖^2) ≤
      ∑ n ∈ A, ∑ m ∈ A, if q ∣ (n-m).natAbs then (q:ℝ) else 0 := by
  have hp : 0 ≤ ∑ a ∈ range q, ‖spectral A q a β‖^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  conv_lhs => rw [← Real.norm_of_nonneg hp, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [spectral_sq]
  rw [← sum_comm_cycle]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun n _ => (norm_sum_le _ _).trans
    (sum_le_sum (fun m _ => (grid_sum q β (n-m)).le)))

lemma grid_collisions {X : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ht : ∀ d : ℕ, 0 < d → d ≤ X → (d.divisors.card:ℝ) ≤ T)
    (g H : ℕ) (n m : ℤ) (hd : (n-m).natAbs ≤ X) :
    (∑ i ∈ range H, if g*(i+1) ∣ (n-m).natAbs then ((g*(i+1):ℕ):ℝ) else 0) ≤
      (if n=m then (g:ℝ)*H^2 else 0) + (g:ℝ)*H*T := by
  let s := (range H).filter (fun i => g*(i+1) ∣ (n-m).natAbs)
  rw [← sum_filter]
  have hb : (∑ i ∈ s, ((g*(i+1):ℕ):ℝ)) ≤ (s.card:ℝ)*((g:ℝ)*H) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro i hi
    have hil : i+1 ≤ H := mem_range.mp (mem_filter.mp hi).1
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hil) (Nat.cast_nonneg _)
  apply hb.trans
  by_cases he : n = m
  · rw [ite_eq_left he]
    have hs : s.card ≤ H := (card_le_card (filter_subset _ (range H))).trans (card_range _).le
    calc
      _ ≤ (H:ℝ)*((g:ℝ)*H) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
      _ = (g:ℝ)*H^2 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right he, zero_add, mul_comm ((g:ℝ)*H)]
    have hp := Int.natAbs_pos.mpr (sub_ne_zero.mpr he)
    have hs : s.card ≤ (n-m).natAbs.divisors.card := by
      refine card_le_card_of_injOn (fun i => i+1) ?_ ?_
      · intro i hi
        exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_mul_left _ g) (mem_filter.mp hi).2,
          hp.ne'⟩
      · intro i _ j _ heq
        exact Nat.succ.inj heq
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans (ht _ hp hd)) (by positivity)

/-- All-grid second moment. The shift may depend on the denominator. -/
theorem spectral_second {X : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ht : ∀ d : ℕ, 0 < d → d ≤ X → (d.divisors.card:ℝ) ≤ T)
    (A : Finset ℤ) (hA : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    (g H : ℕ) (hg : 0 < g) (β : ℕ → ℝ) :
    (∑ i ∈ range H, ∑ a ∈ range (g*(i+1)), ‖spectral A (g*(i+1)) a (β (i+1))‖^2) ≤
      (A.card:ℝ)*g*H^2 + (A.card:ℝ)^2*g*H*T := by
  calc
    _ ≤ ∑ i ∈ range H, ∑ n ∈ A, ∑ m ∈ A,
        if g*(i+1) ∣ (n-m).natAbs then ((g*(i+1):ℕ):ℝ) else 0 := by
      refine sum_le_sum ?_
      intro i _
      let : NeZero (g*(i+1)) := ⟨(by positivity : 0 < g*(i+1)).ne'⟩
      exact spectral_grid A _ _
    _ ≤ ∑ n ∈ A, ∑ m ∈ A,
        ((if n=m then (g:ℝ)*H^2 else 0) + (g:ℝ)*H*T) := by
      rw [← sum_comm_cycle]
      refine sum_le_sum (fun n hn => sum_le_sum (fun m hm => grid_collisions hT ht g H n m ?_))
      have h1 := hA n hn
      have h2 := hA m hm
      omega
    _ = _ := by
      simp_rw [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [sum_ite_of_true (fun n hn => hn), sum_const, nsmul_eq_mul]
      ring

end
end WangSieve

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

lemma restricted_cs {H : ℕ} {S : ℕ → Finset ℕ} {f k : ℕ → ℕ → ℂ}
    {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ i ∈ range H, ∀ a ∈ S i, d ≤ ‖f i a‖) :
    (d * ∑ i ∈ range H, ∑ a ∈ S i, ‖k i a‖^2)^2 ≤
      (∑ i ∈ range H, ∑ a ∈ S i, ‖f i a‖^2) *
      (∑ i ∈ range H, ∑ a ∈ S i, ‖k i a‖^4) := by
  have hl : d * (∑ i ∈ range H, ∑ a ∈ S i, ‖k i a‖^2) ≤
      ∑ i ∈ range H, ∑ a ∈ S i, ‖f i a‖ * ‖k i a‖^2 := by
    simp_rw [mul_sum]
    exact sum_le_sum (fun i hi => sum_le_sum (fun a ha =>
      mul_le_mul_of_nonneg_right (hf i hi a ha) (sq_nonneg _)))
  apply (pow_le_pow_left₀ (by positivity) hl 2).trans
  have hs := sum_mul_sq_le_sq_mul_sq ((range H).sigma (α:=fun _ => ℕ) S)
    (fun x => ‖f x.1 x.2‖) (fun x => ‖k x.1 x.2‖^2)
  simp only [sum_sigma, ← pow_mul, Nat.reduceMul] at hs
  exact hs

def Kept (A : Finset ℤ) (η : ℝ) (g H : ℕ) (β : ℕ → ℝ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ range H, S (i+1) ⊆ unitsBelow (g*(i+1)) ∧
    ∀ a ∈ S (i+1), η*(A.card:ℝ) ≤ ‖spectral A (g*(i+1)) a (β (i+1))‖

def retainedMass (P g H : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ) (S : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ range H, ∑ a ∈ S (i+1), ‖adjusted P g b c i a‖^2

lemma retained_cs {X : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ht : ∀ d : ℕ, 0 < d → d ≤ X → (d.divisors.card:ℝ) ≤ T)
    {A : Finset ℤ} (hA : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    {P g H : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 ≤ η)
    {β : ℕ → ℝ} {S : ℕ → Finset ℕ} (hs : Kept A η g H β S)
    (b : ℕ → Label → ℂ) (c : ℕ → ℕ) :
    (η*(A.card:ℝ)*retainedMass P g H b c S)^2 ≤
      ((A.card:ℝ)*g*H^2 + (A.card:ℝ)^2*g*H*T) *
      (16 * (g:ℝ) * varyingFourth P b H) := by
  let f (i a : ℕ) := spectral A (g*(i+1)) a (β (i+1))
  apply (restricted_cs (H:=H) (S:=fun i => S (i+1)) (f:=f)
    (k:=adjusted P g b c) (d:=η*(A.card:ℝ)) (by positivity) (fun i hi => (hs i hi).2)).trans
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine le_trans ?_ (spectral_second hT ht A hA g H hg β)
    refine sum_le_sum ?_
    intro i hi
    refine sum_le_sum_of_subset_of_nonneg ((hs i hi).1.trans (filter_subset _ _)) ?_
    exact fun _ _ _ => by positivity
  · refine le_trans ?_ (lifted_fourth P g H b c)
    exact sum_le_sum (fun i hi => sum_le_sum_of_subset_of_nonneg
      (hs i hi).1 (fun _ _ _ => by positivity))

/-- Retained denominators in Wang's double Poisson expansion: rational additive
large sieve ⇒ a centered, translated, high-spectrum estimate. One can choose
a new β, b, c and set of retained residues at every use of the estimate.
The only regularity assumption in the h direction is total variation of b. -/
theorem retained_of_rational_sieve (hsieve : RationalSieve) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {X : ℕ} {T : ℝ}, 0 ≤ T →
    (∀ d : ℕ, 0 < d → d ≤ X → (d.divisors.card:ℝ) ≤ T) →
    ∀ {A : Finset ℤ}, (∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) →
    ∀ {P g H : ℕ}, 0 < P → 0 < g → 0 < H →
    ∀ {η : ℝ}, 0 ≤ η → ∀ {β : ℕ → ℝ} {S : ℕ → Finset ℕ}, Kept A η g H β S →
    ∀ {b : ℕ → Label → ℂ} {B : ℝ}, Variation P H b B → ∀ c : ℕ → ℕ,
    (η*(A.card:ℝ)*retainedMass P g H b c S)^2 ≤
      ((A.card:ℝ)*g*H^2 + (A.card:ℝ)^2*g*H*T) *
      (16 * (g:ℝ) * (B^4 * (C * ((H:ℝ)*P)^ε * ((H:ℝ)^2 + (P:ℝ)^4) * (P:ℝ)^4))) := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := fourth_of_rational_sieve hsieve ε hε
  refine ⟨C,hC,?_⟩
  intro X T hT ht A hA P g H hP hg hH η hη β S hs b B hv c
  apply (retained_cs (P:=P) hT ht hA hg hη hs b c).trans
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (variation_bound hv (by positivity) ?_) (by positivity)) (by positivity)
  intro b' hb'
  simpa only [one_pow, mul_one] using hf H P hH hP 1 b' hb'

end
end WangSieve

end SourceWangDiscreteShell

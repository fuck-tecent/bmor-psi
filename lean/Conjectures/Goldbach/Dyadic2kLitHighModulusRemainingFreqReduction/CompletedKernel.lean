import Conjectures.Goldbach.GrhProgressionError
import Mathlib

namespace RemainingFreqReduction

section
namespace Task3.ModularFourier

open Finset
noncomputable section
variable {q : ℕ} [NeZero q]

def wave (h x : ZMod q) : ℂ := ZMod.stdAddChar (x*h)

def ramanujan (h : ZMod q) : ℂ := ∑ u : (ZMod q)ˣ, wave h u

def kloosterman (a : (ZMod q)ˣ) (h j : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, wave h u * wave j (↑(a*u⁻¹))

def coeff (a : (ZMod q)ˣ) (h j : ZMod q) : ℂ :=
  kloosterman a h j - ramanujan h * ramanujan j / (q.totient : ℂ)

def pairing (a : (ZMod q)ˣ) (f g : ZMod q → ℂ) : ℂ :=
  (∑ u : (ZMod q)ˣ, f u * g (↑(a*u⁻¹))) -
    (∑ u : (ZMod q)ˣ, f u) * (∑ u : (ZMod q)ˣ, g u) / (q.totient : ℂ)

theorem pairing_wave (a : (ZMod q)ˣ) (h j : ZMod q) :
    pairing a (wave h) (wave j) = coeff a h j := rfl

theorem wave_zero (x : ZMod q) : wave 0 x = 1 := by simp [wave]

theorem ramanujan_zero : ramanujan (0 : ZMod q) = q.totient := by
  simp [ramanujan,wave_zero,ZMod.card_units_eq_totient]

theorem permuted_unit_sum (a : (ZMod q)ˣ) (g : (ZMod q)ˣ → ℂ) :
    (∑ u : (ZMod q)ˣ, g (a*u⁻¹)) = ∑ u, g u := by
  let e := (Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft a)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem coeff_axes (a : (ZMod q)ˣ) (j : ZMod q) :
    coeff a 0 j = 0 ∧ coeff a j 0 = 0 := by
  have ht : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hl : kloosterman a 0 j = ramanujan j := by
    simpa only [kloosterman,wave_zero,one_mul,ramanujan] using
      permuted_unit_sum a (fun u => wave j u.val)
  have hr : kloosterman a j 0 = ramanujan j := by simp [kloosterman,ramanujan,wave_zero]
  simp [coeff,hl,hr,ramanujan_zero,ht]

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (a : (ZMod q)ˣ)
    (f : ι → ZMod q → ℂ) (g : ZMod q → ℂ) :
    pairing a (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, pairing a (f i) g := by
  simp only [pairing,sum_mul,sum_div,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := s),sum_comm (s := univ) (t := s)]

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (a : (ZMod q)ˣ)
    (f : ZMod q → ℂ) (g : ι → ZMod q → ℂ) :
    pairing a f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pairing a f (g i) := by
  simp only [pairing,mul_sum,sum_div,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := s),sum_comm (s := univ) (t := s)]

theorem pairing_scale (a : (ZMod q)ˣ) (c d : ℂ) (f g : ZMod q → ℂ) :
    pairing a (fun x => c*f x) (fun x => d*g x) = (c*d) * pairing a f g := by
  unfold pairing
  simp only [show ∀ x y : ℂ, c*x*(d*y) = (c*d)*(x*y) from fun _ _ => by ring,
    ← mul_sum]
  ring

def fourierWeight (f : ZMod q → ℂ) (h : ZMod q) : ℂ := (q:ℂ)⁻¹ * ZMod.dft f h

theorem expand (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ h, fourierWeight f h * wave h x := by
  have h := congrFun ((ZMod.dft (N := q)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul,mul_sum,fourierWeight,wave]
  exact sum_congr rfl (fun j _ => by rw [mul_comm j x]; ring)

theorem completed_pairing (a : (ZMod q)ˣ) (f g : ZMod q → ℂ) :
    pairing a f g = ∑ h ∈ univ.erase 0, ∑ j ∈ univ.erase 0,
      (fourierWeight f h * fourierWeight g j) * coeff a h j := by
  have hf : f = fun x => ∑ h, fourierWeight f h * wave h x := funext (expand f)
  have hg : g = fun x => ∑ j, fourierWeight g j * wave j x := funext (expand g)
  calc
    _ = pairing a (fun x => ∑ h, fourierWeight f h * wave h x)
          (fun x => ∑ j, fourierWeight g j * wave j x) := congrArg₂ (pairing a) hf hg
    _ = ∑ h, ∑ j, (fourierWeight f h * fourierWeight g j) * coeff a h j := by
      rw [pairing_sum_left]
      simp_rw [pairing_sum_right,pairing_scale,pairing_wave]
    _ = _ := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q))]
      simp only [(coeff_axes a _).1,mul_zero,sum_const_zero,add_zero]
      apply sum_congr rfl
      intro h _
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q))]
      simp only [(coeff_axes a _).2,mul_zero,add_zero]

end
end Task3.ModularFourier
end

section
namespace Task3HB

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

abbrev Arith := ArithmeticFunction ℝ

noncomputable def shortMobius (y : ℕ) : Arith :=
  ⟨fun n => if n ≤ y then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

theorem shortMobius_of_le {n y : ℕ} (h : n ≤ y) :
    shortMobius y n = (ArithmeticFunction.moebius n : ℝ) := by
  simp [shortMobius, h]

def VanishesBelow (f : Arith) (A : ℕ) : Prop := ∀ n < A, f n = 0

theorem vanishesBelow_one (f : Arith) : VanishesBelow f 1 := by
  intro n hn
  obtain rfl : n = 0 := by omega
  exact ArithmeticFunction.map_zero

theorem vanishesBelow_mul {f g : Arith} {A B : ℕ}
    (hf : VanishesBelow f A) (hg : VanishesBelow g B) :
    VanishesBelow (f * g) (A * B) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases ha : d.1 < A
  · rw [hf d.1 ha, zero_mul]
  · have hb : d.2 < B := by
      by_contra! h
      exact hn.not_ge (hprod ▸ Nat.mul_le_mul (Nat.le_of_not_gt ha) h)
    rw [hg d.2 hb, mul_zero]

theorem vanishesBelow_pow {f : Arith} {A : ℕ} (h : VanishesBelow f A) (j : ℕ) :
    VanishesBelow (f ^ j) (A ^ j) := by
  induction j with
  | zero => simpa using vanishesBelow_one (1 : Arith)
  | succ j ih => simpa [pow_succ] using vanishesBelow_mul ih h

noncomputable def residual (y : ℕ) : Arith := 1 - shortMobius y * (ζ : Arith)

theorem residual_vanishes (y : ℕ) : VanishesBelow (residual y) (y + 1) := by
  have hμ : VanishesBelow ((μ : Arith) - shortMobius y) (y + 1) := by
    intro n hn
    have hn' : n ≤ y := Nat.le_of_lt_succ hn
    change (ArithmeticFunction.moebius n : ℝ) - shortMobius y n = 0
    rw [shortMobius_of_le hn', sub_self]
  have h := vanishesBelow_mul hμ (vanishesBelow_one (ζ : Arith))
  simpa [residual, sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta] using h

theorem truncated_remainder_zero (j y n : ℕ) (hn : n < (y+1)^j) :
    (ArithmeticFunction.vonMangoldt * residual y ^ j) n = 0 := by
  have h := vanishesBelow_mul (vanishesBelow_one ArithmeticFunction.vonMangoldt)
    (vanishesBelow_pow (residual_vanishes y) j)
  exact h n (by simpa using hn)

noncomputable def block (y j : ℕ) : Arith :=
  ArithmeticFunction.log * shortMobius y ^ (j+1) * (ζ : Arith) ^ j

theorem block_eq (y j : ℕ) : block y j =
    ArithmeticFunction.vonMangoldt * (shortMobius y * (ζ : Arith)) ^ (j+1) := by
  unfold block
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta, mul_pow, pow_succ (ζ : Arith)]
  ring

theorem heathBrown_four (y n : ℕ) (hn : n < (y+1)^4) :
    ArithmeticFunction.vonMangoldt n =
      4 * block y 0 n - 6 * block y 1 n + 4 * block y 2 n - block y 3 n := by
  have e : ArithmeticFunction.vonMangoldt =
      4 • block y 0 - 6 • block y 1 + 4 • block y 2 - block y 3 +
      ArithmeticFunction.vonMangoldt * residual y ^ 4 := by
    simp only [block_eq, residual, nsmul_eq_mul]
    ring
  have p := congrArg (fun f : Arith => f n) e
  simp only [add_apply, sub_apply, smul_apply,
    truncated_remainder_zero 4 y n hn, add_zero] at p
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using p

noncomputable def cutoff (H m : ℕ) : ℕ := ⌊(H : ℝ) ^ ((m : ℝ)⁻¹)⌋₊

theorem cutoff_bounds (H m : ℕ) (hm : m ≠ 0) :
    (cutoff H m : ℝ) ≤ (H : ℝ) ^ ((m : ℝ)⁻¹) ∧ H < (cutoff H m + 1)^m := by
  have hpos := Real.rpow_nonneg (Nat.cast_nonneg H) ((m : ℝ)⁻¹)
  refine ⟨Nat.floor_le hpos, ?_⟩
  have hlt := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((H : ℝ) ^ ((m : ℝ)⁻¹))) hpos hm
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg H) hm] at hlt
  unfold cutoff
  exact_mod_cast hlt

end Task3HB
end

section
namespace Task3.Boxes

open Finset Task3HB
open scoped ArithmeticFunction.zeta
noncomputable section

def slice (f : Arith) (j : ℕ) : Arith :=
  ⟨fun n => if Nat.log 2 n = j then f n else 0, by simp⟩

def evalAt (n : ℕ) : Arith →+ ℝ where
  toFun := fun f => f n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Arith) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := map_sum (evalAt n) _ _

theorem sum_slice (k n : ℕ) (hn : n ≤ 2^k) (f : Arith) :
    (∑ j : Fin (k+1), slice f j.val) n = f n := by
  have hlog : Nat.log 2 n ≤ k := by
    simpa [Nat.log_pow (by decide : 1 < 2)] using Nat.log_monotone (b := 2) hn
  let j : Fin (k+1) := ⟨Nat.log 2 n,by omega⟩
  rw [eval_sum, sum_eq_single j]
  · simp [slice,j]
  · intro b _ hb
    have hne : Nat.log 2 n ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [slice,hne]
  · simp

def agrees (H : ℕ) (f g : Arith) := ∀ n ≤ H, f n = g n

theorem agrees_mul {H : ℕ} {f g f' g' : Arith} (ha : agrees H f f') (hb : agrees H g g') :
    agrees H (f*g) (f'*g') := by
  intro n hn
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  exact sum_congr rfl fun u hu => congrArg₂ (· * ·)
    (ha _ ((Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hu)).trans hn))
    (hb _ ((Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hu)).trans hn))

theorem agrees_prod {ι : Type*} (s : Finset ι) {H : ℕ} (f g : ι → Arith)
    (h : ∀ i, agrees H (f i) (g i)) : agrees H (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n _; rfl
  | insert a s ha ih => simpa [ha] using agrees_mul (h a) ih

abbrev slots (j : ℕ) := Unit ⊕ (Fin (j+1) ⊕ Fin j)

def word (y j : ℕ) : slots j → Arith :=
  Sum.elim (fun _ => ArithmeticFunction.log)
    (Sum.elim (fun _ => shortMobius y) (fun _ => (ArithmeticFunction.zeta : Arith)))

theorem word_prod (y j : ℕ) : ∏ i : slots j, word y j i = block y j := by
  simp [Fintype.prod_sum_type,word,block,mul_assoc]

def box (y j k : ℕ) (d : slots j → Fin (k+1)) : Arith :=
  ∏ i, slice (word y j i) (d i).val

theorem block_as_boxes (k y j n : ℕ) (hn : n ≤ 2^k) :
    block y j n = ∑ d : slots j → Fin (k+1), box y j k d n := by
  rw [← word_prod, ← eval_sum]
  have h := agrees_prod univ (word y j)
    (fun i => ∑ t : Fin (k+1), slice (word y j i) t.val)
    (fun i m hm => (sum_slice k m hm (word y j i)).symm) n hn
  rw [Fintype.prod_sum] at h
  exact h

theorem box_count (j k : ℕ) :
    Fintype.card (slots j → Fin (k+1)) = (k+1)^(2*j+2) := by
  simp [slots]
  congr 1
  omega

theorem box_split (y j k : ℕ) (d : slots j → Fin (k+1)) (s : Finset (slots j)) :
    box y j k d = (∏ i ∈ s, slice (word y j i) (d i).val) *
      (∏ i ∈ sᶜ, slice (word y j i) (d i).val) := by
  exact (Finset.prod_mul_prod_compl s _).symm

end
end Task3.Boxes
end

section
namespace Task3HB

open Finset

noncomputable def test (H : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ico 1 H, w n * f n

theorem test_four (H : ℕ) (w : ℕ → ℝ) :
    let y := cutoff H 4
    test H w ArithmeticFunction.vonMangoldt =
      4 * test H w (block y 0) - 6 * test H w (block y 1) +
      4 * test H w (block y 2) - test H w (block y 3) := by
  dsimp only
  unfold test
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have hh := (mem_Ico.mp hn).2.trans (cutoff_bounds H 4 (by decide)).2
  rw [heathBrown_four _ n hh]
  ring

def classSet (H r : ℕ) : Finset ℕ :=
  (Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)

def reducedSet (H r : ℕ) : Finset ℕ :=
  (Ico 1 H).filter (fun n => Odd n ∧ n.Coprime r)

noncomputable def reducedKernel (H r n : ℕ) : ℝ :=
  (if Odd n ∧ n % r = H % r then 1 else 0) -
  (if Odd n ∧ n.Coprime r then 1 / (r.totient : ℝ) else 0)

theorem test_reducedKernel (H r : ℕ) (f : ℕ → ℝ) :
    test H (reducedKernel H r) f =
      (classSet H r).sum f - (reducedSet H r).sum f / r.totient := by
  simp only [test, reducedKernel, sub_mul, sum_sub_distrib, classSet, reducedSet,
    sum_filter, div_eq_mul_inv, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro n _
    split <;> simp
  · apply sum_congr rfl
    intro n _
    split <;> simp [mul_comm]

noncomputable def combinedKernel (H : ℕ) (R : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ R, c r * reducedKernel H r n

theorem test_combinedKernel (H : ℕ) (R : Finset ℕ) (c f : ℕ → ℝ) :
    test H (combinedKernel H R c) f = ∑ r ∈ R, c r * test H (reducedKernel H r) f := by
  unfold test combinedKernel
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]

noncomputable def principalCorrection (H : ℕ) (R : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R, c r * (((reducedSet H r).sum ArithmeticFunction.vonMangoldt - H) /
    (r.totient : ℝ))

theorem high_sum_eq_centered_add_principal (H : ℕ) (R : Finset ℕ) (c : ℕ → ℝ) :
    (∑ r ∈ R, c r * (((Finset.Ico 1 H).filter
      (fun n => Odd n ∧ n % r = H % r)).sum ArithmeticFunction.vonMangoldt -
      (H : ℝ) / (r.totient : ℝ))) =
      test H (combinedKernel H R c) ArithmeticFunction.vonMangoldt + principalCorrection H R c := by
  rw [test_combinedKernel]
  unfold principalCorrection
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [test_reducedKernel]
  unfold classSet
  ring

end Task3HB
end

section
namespace Task3.Boxes

open Finset Task3HB
open scoped Classical
noncomputable section

def sift (P : ℕ) (f : Arith) : Arith := ⟨fun n => if n.Coprime P then f n else 0, by simp⟩

theorem sift_mul (P : ℕ) (f g : Arith) : sift P (f * g) = sift P f * sift P g := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  change (if n.Coprime P then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply]
  by_cases hc : n.Coprime P
  · rw [ite_eq_left hc]
    apply sum_congr rfl
    intro d hd
    rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1, Nat.coprime_mul_iff_left] at hc
    change f d.1 * g d.2 = (if d.1.Coprime P then f d.1 else 0) * (if d.2.Coprime P then g d.2 else 0)
    rw [ite_eq_left hc.1, ite_eq_left hc.2]
  · rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro d hd
    rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1, Nat.coprime_mul_iff_left] at hc
    by_cases h₁ : d.1.Coprime P
    · have h₂ : ¬ d.2.Coprime P := fun h => hc ⟨h₁,h⟩
      simp [sift,h₂]
    · simp [sift,h₁]

theorem sift_one (P : ℕ) : sift P 1 = 1 := by
  ext n
  by_cases h : n = 1
  · simp [sift,h]
  · simp [sift,ArithmeticFunction.one_apply,h]

theorem sift_prod {ι : Type*} (s : Finset ι) (P : ℕ) (f : ι → Arith) :
    sift P (∏ i ∈ s, f i) = ∏ i ∈ s, sift P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sift_one]
  | insert a s ha ih => rw [prod_insert ha,prod_insert ha,sift_mul,ih]

theorem sifted_box_factors (P y j k : ℕ) (d : slots j → Fin (k+1)) :
    sift P (box y j k d) = ∏ i, sift P (slice (word y j i) (d i).val) :=
  sift_prod _ _ _

def discarded (P : ℕ) (n : ℕ) : ℝ :=
  if n.Coprime P then 0 else ArithmeticFunction.vonMangoldt n

theorem prime_weight_four_boxes (P k n : ℕ) (hn : n < 2^k) :
    let y := cutoff (2^k) 4
    let F := fun j => ∑ d : slots j → Fin (k+1), sift P (box y j k d) n
    ArithmeticFunction.vonMangoldt n = discarded P n + (4*F 0 - 6*F 1 + 4*F 2 - F 3) := by
  dsimp only
  by_cases hc : n.Coprime P
  · have hf (f : Arith) : sift P f n = f n := ite_eq_left hc
    have hz : discarded P n = 0 := ite_eq_left hc
    simp only [hf, hz, zero_add]
    simp_rw [← block_as_boxes _ _ _ _ hn.le]
    exact heathBrown_four _ n (hn.trans (cutoff_bounds _ 4 (by decide)).2)
  · simp [discarded,hc,sift]

end
end Task3.Boxes
end

section
namespace Task3HB

open Finset ArithmeticFunction

theorem removed_mass (k r : ℕ) (hr : 0 < r) :
    let H : ℕ := 2 ^ k
    let loss := (Ico 1 H).sum vonMangoldt - (reducedSet H r).sum vonMangoldt
    0 ≤ loss ∧ loss ≤ (k : ℝ) * Real.log ((2*r : ℕ) : ℝ) := by
  classical
  dsimp only
  let U := Ico 1 (2^k)
  let B := U.filter (fun n => ¬ (Odd n ∧ n.Coprime r))
  let P := (2*r).divisors ×ˢ range k
  let v := fun pe : ℕ × ℕ => pe.1 ^ pe.2
  have partition := sum_filter_add_sum_filter_not U (fun n => Odd n ∧ n.Coprime r)
    (fun n => Λ n)
  change (reducedSet (2^k) r).sum vonMangoldt + B.sum vonMangoldt =
    U.sum vonMangoldt at partition
  change 0 ≤ U.sum vonMangoldt - _ ∧ U.sum vonMangoldt - _ ≤ _
  rw [← partition, add_sub_cancel_left]
  refine ⟨sum_nonneg (fun _ _ => vonMangoldt_nonneg), ?_⟩
  have cover : B.filter (fun n => Λ n ≠ 0) ⊆ P.image v := by
    intro n hn
    obtain ⟨hnB, hv⟩ := mem_filter.mp hn
    obtain ⟨hu, hbad⟩ := mem_filter.mp hnB
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hv)
    refine mem_image.mpr ⟨(p,e), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Nat.mem_divisors.mpr
      refine ⟨?_, by positivity⟩
      rcases hp.eq_two_or_odd' with rfl | ho
      · exact dvd_mul_right 2 r
      · by_cases hd : p ∣ r
        · exact hd.trans (dvd_mul_left r 2)
        · exact (hbad ⟨ho.pow, (hp.coprime_pow_of_not_dvd hd).symm⟩).elim
    · apply mem_range.mpr
      apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      exact (Nat.pow_le_pow_left hp.two_le e).trans_lt (mem_Ico.mp hu).2
  calc
    B.sum vonMangoldt = (B.filter (fun n => Λ n ≠ 0)).sum vonMangoldt :=
      (sum_filter_ne_zero B).symm
    _ ≤ (P.image v).sum vonMangoldt :=
      sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ pe ∈ P, Λ (v pe) := sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ pe ∈ P, Λ pe.1 := by
      apply sum_le_sum
      intro pe _
      rcases eq_or_ne pe.2 0 with he | he
      · simp [v, he, vonMangoldt_nonneg]
      · exact (vonMangoldt_apply_pow he).le
    _ = (k : ℝ) * Real.log ((2*r : ℕ) : ℝ) := by
      simp [P, sum_product, nsmul_eq_mul, ← mul_sum, vonMangoldt_sum]

theorem principalCorrection_bound (k : ℕ) (R : Finset ℕ) (c : ℕ → ℝ)
    (hr : ∀ r ∈ R, 0 < r) :
    let H : ℕ := 2^k
    |principalCorrection H R c| ≤
      ∑ r ∈ R, |c r| * (|(Ico 1 H).sum vonMangoldt - (H : ℝ)| +
        (k : ℝ) * Real.log ((2*r : ℕ) : ℝ)) / (r.totient : ℝ) := by
  dsimp only
  unfold principalCorrection
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hm
  obtain ⟨hlo, hhi⟩ := removed_mass k r (hr r hm)
  rw [abs_mul, abs_div, show |(r.totient : ℝ)| = (r.totient : ℝ) from abs_of_nonneg (Nat.cast_nonneg r.totient), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let A := (Ico 1 (2^k)).sum vonMangoldt
  let B := (reducedSet (2^k) r).sum vonMangoldt
  change |B - ((2^k : ℕ) : ℝ)| ≤ |A - _| + _
  rw [show B - ((2^k : ℕ) : ℝ) = (A - ((2^k : ℕ) : ℝ)) - (A-B) by ring]
  exact (abs_sub _ _).trans (add_le_add_right (by rwa [abs_of_nonneg hlo]) _)

end Task3HB
end

section
namespace Task3HB

private lemma succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)

private lemma succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

theorem divisor_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  intro ε hε
  classical
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε

end Task3HB
end

section
namespace Task3HB

open Finset

noncomputable def band (H : ℕ) : Finset ℕ :=
  (Ioc ⌊(H : ℝ) ^ (499/1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (14/25 : ℝ)⌋₊).filter Odd

theorem band_bounds {H r : ℕ} (hH : 1 ≤ H) (hr : r ∈ band H) :
    (H : ℝ) ^ (499/1000 : ℝ) < r ∧ (r : ℝ) ≤ (H : ℝ) ^ (14/25 : ℝ) ∧ r ≤ H := by
  have h := mem_Ioc.mp (mem_filter.mp hr).1
  have hu : (r : ℝ) ≤ (H : ℝ) ^ (14/25 : ℝ) :=
    (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by positivity))
  have hl := (Nat.floor_lt (by positivity : 0 ≤ (H : ℝ) ^ (499/1000 : ℝ))).mp h.1
  have hrH := hu.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
    (show (14/25 : ℝ) ≤ 1 by norm_num))
  exact ⟨hl, hu, by simpa using hrH⟩

theorem le_divisorCard_mul_totient (r : ℕ) : r ≤ r.divisors.card * r.totient := by
  calc
    r = ∑ d ∈ r.divisors, d.totient := (Nat.sum_totient r).symm
    _ ≤ ∑ _d ∈ r.divisors, r.totient := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdv, hr⟩ := Nat.mem_divisors.mp hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)) (Nat.totient_dvd_of_dvd hdv)
    _ = _ := by simp

theorem weighted_reciprocal_sum (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ), 1 ≤ H → ∀ c : ℕ → ℝ,
      (∀ r ∈ band H, |c r| ≤ ((J : ℝ)+1) * (r.divisors.card : ℝ)^J) →
      (∑ r ∈ band H, |c r| / (r.totient : ℝ)) ≤ C * (H : ℝ)^(1/4 : ℝ) := by
  let t : ℝ := (1/8) / ((J : ℝ)+1)
  obtain ⟨B, hB, hτ⟩ := divisor_bound t (by dsimp [t]; positivity)
  let C := ((J : ℝ)+1) * B^(J+1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro H hH c hc
  have hx : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hx0 : 0 < (H : ℝ) := zero_lt_one.trans_le hx
  let L := (H : ℝ) ^ (499/1000 : ℝ)
  let U := (H : ℝ) ^ (14/25 : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have term (r : ℕ) (hr : r ∈ band H) : |c r| / (r.totient : ℝ) ≤ C * (H : ℝ)^(1/8 : ℝ) / L := by
    obtain ⟨hlo, _, hrH⟩ := band_bounds hH hr
    have hr0 : (0 : ℝ) < r := hL.trans hlo
    have hrN : 0 < r := by exact_mod_cast hr0
    have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hrN
    let τ : ℝ := r.divisors.card
    have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
    have hrc : (r : ℝ) ≤ τ * r.totient := by
      dsimp [τ]
      exact_mod_cast le_divisorCard_mul_totient r
    have hnum : |c r| * τ ≤ ((J : ℝ)+1) * (B ^ (J+1) * (H : ℝ)^(1/8 : ℝ)) := calc
      |c r| * τ ≤ (((J : ℝ)+1) * τ ^ J) * τ := mul_le_mul_of_nonneg_right (hc r hr) hτ0
      _ = ((J : ℝ)+1) * τ^(J+1) := by ring
      _ ≤ ((J : ℝ)+1) * (B * (r : ℝ)^t)^(J+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 (hτ r) _) (by positivity)
      _ = ((J : ℝ)+1) * (B ^ (J+1) * (r : ℝ)^(1/8 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hr0.le]
        congr 3
        dsimp [t]
        push_cast
        field_simp
      _ ≤ _ := by gcongr
    calc
      |c r| / (r.totient : ℝ) ≤ |c r| * τ / r := by
        apply (div_le_div_iff₀ hφ hr0).mpr
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hrc (abs_nonneg (c r))
      _ ≤ (C * (H : ℝ)^(1/8 : ℝ)) / r := by
        apply div_le_div_of_nonneg_right _ hr0.le
        simpa [C, mul_assoc] using hnum
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL hlo.le
  have cardle : ((band H).card : ℝ) ≤ U := by
    have hh := (card_le_card (filter_subset Odd (Ioc ⌊L⌋₊ ⌊U⌋₊))).trans
      (show (Ioc ⌊L⌋₊ ⌊U⌋₊).card ≤ ⌊U⌋₊ by simp)
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by dsimp [U]; positivity))
  calc
    _ ≤ ∑ _r ∈ band H, C * (H : ℝ)^(1/8 : ℝ) / L := sum_le_sum term
    _ ≤ U * (C * (H : ℝ)^(1/8 : ℝ) / L) := by
      simpa only [sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right cardle (by positivity : 0 ≤ C * (H : ℝ)^(1/8 : ℝ) / L)
    _ = C * (H : ℝ)^(14/25+1/8-499/1000 : ℝ) := by
      rw [Real.rpow_sub hx0, Real.rpow_add hx0]
      dsimp [L, U]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hC

end Task3HB
end

section
namespace Task3HB

open Finset Filter
open scoped Topology

def ScalarPNT : Prop := ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
  let H : ℕ := 2 ^ k
  |(Ico 1 H).sum ArithmeticFunction.vonMangoldt - (H : ℝ)| ≤
    B * Real.sqrt (H : ℝ) * ((k : ℝ)+1)^2

theorem log_two_height_le (k : ℕ) : Real.log (2*((2^k : ℕ) : ℝ)) ≤ (k : ℝ)+1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Real.log_pow]
  push_cast
  apply mul_le_of_le_one_right (by positivity)
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)

theorem principal_power_bound (hp : ScalarPNT) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ c : ℕ → ℝ,
      let H : ℕ := 2 ^ k
      (∀ r ∈ band H, |c r| ≤ ((J : ℝ)+1) * (r.divisors.card : ℝ)^J) →
      |principalCorrection H (band H) c| ≤ C * (H : ℝ)^(3/4 : ℝ) * ((k : ℝ)+1)^2 := by
  obtain ⟨B, hB, hp⟩ := hp
  obtain ⟨A, hA, hw⟩ := weighted_reciprocal_sum J
  refine ⟨A*(B+1), by positivity, ?_⟩
  intro k hk c H hc
  let P : ℝ := ((k : ℝ)+1)^2
  have hH : 1 ≤ H := Nat.one_le_two_pow
  have hpos : 0 < (H : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hH)
  have hs : 1 ≤ Real.sqrt (H : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hH)
  have hb (r : ℕ) (hr : r ∈ band H) := band_bounds hH hr
  have hrpos (r : ℕ) (hr : r ∈ band H) : 0 < r := by
    have ht : (0 : ℝ) < r := (Real.rpow_pos_of_pos hpos _).trans (hb r hr).1
    exact_mod_cast ht
  have harr := principalCorrection_bound k (band H) c hrpos
  apply harr.trans
  let M := (B+1) * Real.sqrt (H : ℝ) * P
  have hM : 0 ≤ M := by dsimp [M,P]; positivity
  have herr (r : ℕ) (hr : r ∈ band H) :
      |(Ico 1 H).sum ArithmeticFunction.vonMangoldt - (H : ℝ)| +
        (k : ℝ) * Real.log ((2*r : ℕ) : ℝ) ≤ M := by
    have hlog : Real.log ((2*r : ℕ) : ℝ) ≤ (k : ℝ)+1 := by
      apply le_trans _ (log_two_height_le k)
      apply Real.log_le_log (by exact_mod_cast Nat.mul_pos (by decide) (hrpos r hr))
      push_cast
      gcongr
      exact_mod_cast (hb r hr).2.2
    have hrem : (k : ℝ) * Real.log ((2*r : ℕ) : ℝ) ≤ P := calc
      _ ≤ (k : ℝ)*((k : ℝ)+1) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
      _ ≤ P := by dsimp [P]; nlinarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hrem' := hrem.trans (le_mul_of_one_le_left (by dsimp [P]; positivity : 0 ≤ P) hs)
    calc
      _ ≤ B * Real.sqrt (H : ℝ) * P + Real.sqrt (H : ℝ) * P := add_le_add (hp k hk) hrem'
      _ = _ := by dsimp [M]; ring
  calc
    _ ≤ ∑ r ∈ band H, |c r| / (r.totient : ℝ) * M := by
      apply sum_le_sum
      intro r hr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (herr r hr) (abs_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ (A * (H : ℝ)^(1/4 : ℝ)) * M := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hw H hH c hc) hM
    _ = _ := by
      dsimp only [M, P]
      rw [Real.sqrt_eq_rpow, show (3/4 : ℝ) = 1/4 + 1/2 by norm_num, Real.rpow_add hpos]
      ring

theorem principal_small (hp : ScalarPNT) (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      let H : ℕ := 2 ^ k
      (∀ r ∈ band H, |c r| ≤ ((J : ℝ)+1) * (r.divisors.card : ℝ)^J) →
      |principalCorrection H (band H) c| ≤ ε * ((H : ℝ) / Real.log (H : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := principal_power_bound hp J
  let a := (2 : ℝ)^(1/4 : ℝ)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 3 ha).const_mul (4*C)
  have ev := lim.eventually_lt_const (show (4*C) * 0 < ε by simpa using hε)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ev
  refine ⟨max 64 K, le_max_left _ _, ?_⟩
  intro k hk c H hcoeff
  have hk1 : 1 ≤ k := by omega
  have hH : (1 : ℕ) < H := Nat.one_lt_pow (by omega) (by decide)
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 : 0 < (H : ℝ) := zero_lt_one.trans hH1
  have hlog : 0 < Real.log (H : ℝ) := Real.log_pos hH1
  have hlogk : Real.log (H : ℝ) ≤ k := by
    dsimp [H]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg k)
      (by simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
  have hsmall := (hK k (le_trans (le_max_right _ _) hk)).le
  change 4*C*((k : ℝ)^3 / a^k) ≤ ε at hsmall
  have hsmall' : 4*C*(k : ℝ)^3 ≤ ε * a^k := by
    rw [← mul_div_assoc] at hsmall
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans ha) _)).mp hsmall
  have haH : a^k = (H : ℝ)^(1/4 : ℝ) := by
    dsimp [a, H]
    push_cast
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num), mul_comm]
  apply (hc k hk1 c hcoeff).trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hpow : ((k : ℝ)+1)^2 * Real.log (H : ℝ) ≤ 4 * (k : ℝ)^3 := calc
    _ ≤ (2*(k : ℝ))^2 * k := by gcongr; linarith
    _ = _ := by ring
  calc
    _ = (C * (H : ℝ)^(3/4 : ℝ)) * (((k : ℝ)+1)^2 * Real.log (H : ℝ)) := by ring
    _ ≤ (C * (H : ℝ)^(3/4 : ℝ)) * (4 * (k : ℝ)^3) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (4*C*(k : ℝ)^3) * (H : ℝ)^(3/4 : ℝ) := by ring
    _ ≤ (ε * a^k) * (H : ℝ)^(3/4 : ℝ) := mul_le_mul_of_nonneg_right hsmall' (by positivity)
    _ = _ := by
      rw [haH, mul_assoc, ← Real.rpow_add hH0]
      norm_num

end Task3HB
end

section
namespace Task3HB

open Finset

theorem scalarPNT_of_grh (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ScalarPNT := by
  obtain ⟨C, hC, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C+1, by positivity, ?_⟩
  intro k hk H
  have hH : 2 ≤ H := Nat.one_lt_pow (by omega) (by decide)
  have hH0 : 0 < H := by omega
  have hx : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hs := Real.one_le_sqrt.mpr hx
  have row := hprog 1 1 H (by decide) (by decide) hH
  simp only [Nat.mod_one, filter_true, Nat.totient_one, Nat.cast_one,
    div_one, mul_one, sum_range_succ] at row
  rw [sum_range_eq_add_Ico ArithmeticFunction.vonMangoldt hH0, ArithmeticFunction.map_zero, zero_add] at row
  let M := (Ico 1 H).sum ArithmeticFunction.vonMangoldt
  change |M + ArithmeticFunction.vonMangoldt H - (H : ℝ)| ≤ _ at row
  have hlog : Real.log (2*(H : ℝ)) ≤ (k : ℝ)+1 := log_two_height_le k
  have hlog0 : 0 ≤ Real.log (2*(H : ℝ)) := Real.log_nonneg (by linarith)
  have hrow : |M + ArithmeticFunction.vonMangoldt H - (H : ℝ)| ≤
      C * Real.sqrt (H : ℝ) * ((k : ℝ)+1)^2 :=
    row.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog _) (by positivity))
  have hend : ArithmeticFunction.vonMangoldt H ≤ Real.sqrt (H : ℝ) * ((k : ℝ)+1)^2 := calc
    _ ≤ Real.log (H : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (2*(H : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ (k : ℝ)+1 := hlog
    _ ≤ ((k : ℝ)+1)^2 := by nlinarith only [sq_nonneg (k:ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hs
  change |M - (H : ℝ)| ≤ _
  rw [show M - (H : ℝ) = (M + ArithmeticFunction.vonMangoldt H - (H : ℝ)) -
    ArithmeticFunction.vonMangoldt H by ring]
  calc
    _ ≤ |M + ArithmeticFunction.vonMangoldt H - (H : ℝ)| + |ArithmeticFunction.vonMangoldt H| := abs_sub _ _
    _ ≤ C * Real.sqrt (H : ℝ) * ((k : ℝ)+1)^2 + Real.sqrt (H : ℝ) * ((k : ℝ)+1)^2 := add_le_add hrow (by rwa [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
    _ = _ := by ring

theorem principal_small_of_grh (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
    (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      let H : ℕ := 2 ^ k
      (∀ r ∈ band H, |c r| ≤ ((J : ℝ)+1) * (r.divisors.card : ℝ)^J) →
      |principalCorrection H (band H) c| ≤ ε * ((H : ℝ) / Real.log (H : ℝ)) :=
  principal_small (scalarPNT_of_grh hGRH) J ε hε

end Task3HB
end

section
namespace Dyadic2k

def height (k : ℕ) : ℕ := 2 ^ k

end Dyadic2k
end


section
namespace Dyadic2k

open scoped Classical

def DirichletGRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

noncomputable def scale (k : ℕ) : ℝ := height k / Real.log (height k)

noncomputable def level (k : ℕ) (x : ℝ) : ℕ := ⌊(height k : ℝ) ^ x⌋₊

noncomputable abbrev D (k : ℕ) := level k (14 / 25)
noncomputable abbrev T (k : ℕ) := level k (499 / 1000)

noncomputable def progressionError (k r : ℕ) : ℝ :=
  ((Finset.Ico 1 (height k)).filter (fun n => Odd n ∧ n % r = height k % r)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - height k / (Nat.totient r : ℝ)

noncomputable def highError (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((Finset.Ioc (T k) (D k)).filter (fun r => Odd r)).sum (fun r => c r * progressionError k r)

def HasSplits (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  (∀ r, T k < r → r ≤ D k → Odd r → |c r| ≤ (J+1 : ℝ) * (r.divisors.card : ℝ)^J) ∧
  ∀ x : ℝ, 332/1000 ≤ x → x ≤ 14/25 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      Finset.univ.sum (fun i => |b i|) ≤ (1 + k : ℝ)^J ∧
      (∀ i n, |α i n| ≤ (n.divisors.card : ℝ)^J ∧ |β i n| ≤ (n.divisors.card : ℝ)^J) ∧
      (∀ i n, (level k x < n → α i n = 0) ∧ (level k (14/25-x) < n → β i n = 0)) ∧
      ∀ r, T k < r → r ≤ D k → Odd r →
        c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r/d)))

end Dyadic2k
end



section
namespace Dyadic2k

def stmt_lit_3 : Prop :=
(∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ, let H : ℕ := 2 ^ k; let scale : ℝ := (H : ℝ) / Real.log (H : ℝ); let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊; let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊; let progErr := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ); let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r); ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧ (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 → ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ), Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧ (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧ (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧ ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) → |highErr| ≤ ε * scale

end Dyadic2k
end

section
namespace Task3HB

open Dyadic2k

noncomputable def signedFour (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  let H := height k
  let y := cutoff H 4
  let w := combinedKernel H (band H) c
  4 * test H w (block y 0) - 6 * test H w (block y 1) +
    4 * test H w (block y 2) - test H w (block y 3)

noncomputable def principal (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  principalCorrection (height k) (band (height k)) c

theorem highError_eq_signedFour_add_principal (k : ℕ) (c : ℕ → ℝ) :
    highError c k = signedFour k c + principal k c := by
  have h := high_sum_eq_centered_add_principal (height k) (band (height k)) c
  rw [test_four] at h
  exact h

def SmallTail (F : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  DirichletGRHProp → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧
    ∀ k ≥ K, ∀ c : ℕ → ℝ, HasSplits J k c → |F k c| ≤ ε * scale k

theorem principal_tail : SmallTail principal := by
  intro hGRH J ε hε
  obtain ⟨K, hK, h⟩ := principal_small_of_grh hGRH J ε hε
  refine ⟨K, hK, ?_⟩
  intro k hk c hs
  apply h k hk c
  intro r hr
  obtain ⟨hI, ho⟩ := Finset.mem_filter.mp hr
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hI
  exact hs.1 r hl hu ho

theorem smallTail_perturb {F G P : ℕ → (ℕ → ℝ) → ℝ} (h : SmallTail G) (hp : SmallTail P)
    (bound : ∀ k c, |F k c| ≤ |G k c| + |P k c|) : SmallTail F := by
  intro grh J ε hε
  obtain ⟨K, hK, hG⟩ := h grh J (ε/2) (half_pos hε)
  obtain ⟨M, _, hP⟩ := hp grh J (ε/2) (half_pos hε)
  refine ⟨max K M, hK.trans (le_max_left _ _), ?_⟩
  intro k hk c hs
  calc
    _ ≤ _ := bound k c
    _ ≤ ε/2 * scale k + ε/2 * scale k := add_le_add
      (hG k ((le_max_left _ _).trans hk) c hs) (hP k ((le_max_right _ _).trans hk) c hs)
    _ = _ := by ring

theorem stmt_lit_3_iff_centered_four : stmt_lit_3 ↔ SmallTail signedFour := by
  change SmallTail (fun k c => highError c k) ↔ SmallTail signedFour
  constructor
  · intro h
    apply smallTail_perturb h principal_tail
    intro k c
    have he := highError_eq_signedFour_add_principal k c
    rw [show signedFour k c = highError c k - principal k c by linarith only [he]]
    exact abs_sub _ _
  · intro h
    apply smallTail_perturb h principal_tail
    intro k c
    rw [highError_eq_signedFour_add_principal]
    exact abs_add_le _ _

end Task3HB
end

section
namespace Task3Disp

open Finset

noncomputable section

variable {ι κ : Type*}

def hit (q h n : ℕ) : ℝ := if n % q = h % q then 1 else 0

def countHits (S : Finset ℕ) (q h : ℕ) : ℝ :=
  ((S.filter (fun n => n % q = h % q)).card : ℝ)

theorem sum_hit (S : Finset ℕ) (q h : ℕ) :
    ∑ n ∈ S, hit q h n = countHits S q h := by
  simp [hit, countHits, sum_boole]

end

end Task3Disp
end

section
namespace Task3Disp

open Finset

noncomputable section

theorem product_hit_as_class (n q H : ℕ) (hn : n.Coprime q) (hq : q ≠ 0) :
    ∃ u < q, ∀ m, (n * m ≡ H [MOD q]) ↔ m ≡ u [MOD q] := by
  obtain ⟨u, hu, he⟩ := Nat.exists_mul_mod_eq_of_coprime H hn hq
  refine ⟨u, hu, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · exact Nat.ModEq.cancel_left_of_coprime hn.symm (hm.trans (Eq.symm he))
  · exact (hm.mul_left n).trans he

theorem interval_count_error (a b q u : ℕ) (hab : a ≤ b) (hq : 0 < q) :
    |countHits (Ico a b) q u - ((b : ℝ) - a) / q| ≤ 1 := by
  obtain h := Nat.Ico_filter_modEq_card a b hq u
  let f := fun t : ℕ => ((t : ℚ) - u) / q
  have hq' : (0 : ℚ) ≤ q := by positivity
  have hm : f a ≤ f b := by unfold f; gcongr
  change (({x ∈ Ico a b | x ≡ u [MOD q]}.card : ℤ)) = max (⌈f b⌉ - ⌈f a⌉) 0 at h
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hm))] at h
  have h' : (({x ∈ Ico a b | x ≡ u [MOD q]}.card : ℚ)) =
      (⌈f b⌉ : ℚ) - ⌈f a⌉ := by exact_mod_cast h
  have hv : f b - f a = ((b : ℚ) - a) / q := by unfold f; ring
  have hdiff : |(({x ∈ Ico a b | x ≡ u [MOD q]}.card : ℚ)) -
      ((b : ℚ) - a) / q| ≤ 1 := by
    rw [h', ← hv, abs_le]
    constructor <;> linarith only [Int.le_ceil (f a), Int.ceil_lt_add_one (f a),
      Int.le_ceil (f b), Int.ceil_lt_add_one (f b)]
  unfold countHits
  have hr := (Rat.cast_le (K := ℝ)).2 hdiff
  push_cast at hr
  convert! hr using 1

def oddProductCount (H n q a b : ℕ) : ℝ :=
  ((Ico a b).filter (fun m => Odd (n * m) ∧ n * m % q = H % q)).card

theorem odd_product_as_class (H n q : ℕ) (hn : Odd n) (hq : Odd q) (hc : n.Coprime q) :
    ∃ v, ∀ m, (Odd (n * m) ∧ n * m % q = H % q) ↔ m ≡ v [MOD 2 * q] := by
  obtain ⟨u, _, hu⟩ := product_hit_as_class n q H hc (by rintro rfl; simp at hq)
  let z := Nat.chineseRemainder hq.coprime_two_left 1 u
  refine ⟨z.val, fun m => ?_⟩
  have he : Odd (n * m) ↔ m ≡ 1 [MOD 2] := by
    simp [Nat.ModEq, Nat.odd_iff, Nat.mul_mod, Nat.odd_iff.mp hn]
  change (Odd (n * m) ∧ n * m ≡ H [MOD q]) ↔ _
  rw [he, hu, ← Nat.modEq_and_modEq_iff_modEq_mul hq.coprime_two_left]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.trans z.prop.1.symm, h₂.trans z.prop.2.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁.trans z.prop.1, h₂.trans z.prop.2⟩⟩

theorem odd_product_count_error (H n q a b : ℕ) (hab : a ≤ b)
    (hn : Odd n) (hq : Odd q) (hc : n.Coprime q) :
    |oddProductCount H n q a b - ((b : ℝ) - a) / (2 * q)| ≤ 1 := by
  obtain ⟨v, hv⟩ := odd_product_as_class H n q hn hq hc
  have he : oddProductCount H n q a b = countHits (Ico a b) (2 * q) v := by
    unfold oddProductCount countHits
    congr 2
    ext m
    simp only [mem_filter, hv]
    rfl
  rw [he]
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  exact_mod_cast interval_count_error a b (2 * q) v hab (by positivity)

end

end Task3Disp
end

section
namespace Task3Disp

open Finset

noncomputable section

def unitCount (S : Finset ℕ) (Q : ℕ) : ℝ := ((S.filter Q.Coprime).card : ℝ)

theorem unitCount_eq_sum_hits (S : Finset ℕ) (Q : ℕ) (hQ : 0 < Q) :
    unitCount S Q = ∑ u ∈ (range Q).filter Q.Coprime, countHits S Q u := by
  simp_rw [← sum_hit]
  rw [sum_comm]
  have hu (m : ℕ) :
      (∑ u ∈ (range Q).filter Q.Coprime, hit Q u m) = if Q.Coprime m then 1 else 0 := by
    have hmem : m % Q ∈ (range Q).filter Q.Coprime ↔ Q.Coprime m := by
      simp [Nat.mod_lt m hQ, (Nat.periodic_coprime Q).map_mod_nat]
    have hhit : (∑ u ∈ (range Q).filter Q.Coprime, hit Q u m) =
        ∑ u ∈ (range Q).filter Q.Coprime, if m % Q = u then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro u hu
      simp [hit, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
    rw [hhit]
    simp [hmem]
  simp_rw [hu]
  simp [unitCount, sum_boole]

theorem unit_mean_count_error (a b Q : ℕ) (hab : a ≤ b) (hQ : 0 < Q) :
    |unitCount (Ico a b) Q / Q.totient - ((b : ℝ) - a) / Q| ≤ 1 := by
  let S := (range Q).filter Q.Coprime
  let t : ℝ := ((b : ℝ) - a) / Q
  have hcard : S.card = Q.totient := rfl
  have hφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hsum : |∑ u ∈ S, (countHits (Ico a b) Q u - t)| ≤ (Q.totient : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum (fun u _ => interval_count_error a b Q u hab hQ)
      _ = _ := by simp [hcard]
  change |unitCount (Ico a b) Q / Q.totient - t| ≤ 1
  rw [div_sub' hφ.ne', abs_div, abs_of_pos hφ, div_le_one hφ]
  rw [sum_sub_distrib, ← unitCount_eq_sum_hits _ _ hQ, sum_const, nsmul_eq_mul, hcard] at hsum
  simpa [mul_comm] using hsum

def reducedProductCount (q n a b : ℕ) : ℝ :=
  ((Ico a b).filter (fun m => Odd (n * m) ∧ (n * m).Coprime q)).card

theorem odd_typeI_centered (H n q a b : ℕ) (hab : a ≤ b) (hq : Odd q)
    (hH : H.Coprime q) :
    |oddProductCount H n q a b - reducedProductCount q n a b / q.totient| ≤ 2 := by
  by_cases hn : Odd n
  · by_cases hc : n.Coprime q
    · have hr : reducedProductCount q n a b = unitCount (Ico a b) (2 * q) := by
        unfold reducedProductCount unitCount
        congr 2
        apply filter_congr
        intro m _
        simp only [Nat.odd_mul, hn, Nat.coprime_mul_iff_left, true_and, Nat.coprime_two_left]
        rw [@Nat.coprime_comm m q]
        exact and_congr_right (fun _ => and_iff_right hc)
      have hq' : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | h; simp at hq; exact h
      have h₁ := odd_product_count_error H n q a b hab hn hq hc
      have h₂ := unit_mean_count_error a b (2 * q) hab (by positivity)
      rw [Nat.totient_two_mul_of_odd hq, Nat.cast_mul, Nat.cast_ofNat] at h₂
      rw [hr]
      calc
        _ ≤ |oddProductCount H n q a b - ((b : ℝ) - a) / (2 * q)| +
            |((b : ℝ) - a) / (2 * q) - unitCount (Ico a b) (2 * q) / q.totient| :=
          abs_sub_le _ _ _
        _ ≤ 2 := by rw [abs_sub_comm _ (unitCount _ _ / _)]; linarith only [h₁, h₂]
    · have hem (m : ℕ) : ¬ n * m % q = H % q := by
        intro hm
        have hcop : (n * m).Coprime q := (show n * m ≡ H [MOD q] from hm).gcd_eq.trans hH
        exact hc (Nat.coprime_mul_iff_left.mp hcop).1
      simp [oddProductCount, reducedProductCount, hem, Nat.coprime_mul_iff_left, hc]
  · simp [oddProductCount, reducedProductCount, Nat.odd_mul, hn]

end

end Task3Disp
end

section
namespace Task3Disp

open Finset

noncomputable section

def productKernel (H n q m : ℕ) : ℝ :=
  (if Odd (n * m) ∧ n * m % q = H % q then 1 else 0) -
    (if Odd (n * m) ∧ (n * m).Coprime q then 1 else 0) / q.totient

theorem sum_productKernel (H n q a b : ℕ) :
    (∑ m ∈ Ico a b, productKernel H n q m) =
      oddProductCount H n q a b - reducedProductCount q n a b / q.totient := by
  simp [productKernel, sum_sub_distrib, ← sum_div, sum_boole, oddProductCount, reducedProductCount]

theorem typeI_abel (H n q a b : ℕ) (hq : Odd q) (hH : H.Coprime q)
    (f : ℕ → ℝ) (hm : Monotone f) (hpos : ∀ m, 0 ≤ f m) :
    |∑ m ∈ Ico a b, f m * productKernel H n q m| ≤ 4 * f b := by
  by_cases hab : a < b
  · let g := productKernel H n q
    let G := fun j => ∑ m ∈ range j, g m
    have hG (j : ℕ) : |G j| ≤ 2 := by
      simpa only [G, g, range_eq_Ico, sum_productKernel] using!
        (show |oddProductCount H n q 0 j - reducedProductCount q n 0 j / q.totient| ≤ 2 from
          odd_typeI_centered H n q 0 j (Nat.zero_le _) hq hH)
    have hbound (j k : ℕ) : |f j * G k| ≤ f j * 2 := by
      rw [abs_mul, abs_of_nonneg (hpos j)]
      exact mul_le_mul_of_nonneg_left (hG k) (hpos j)
    have hsum : |∑ i ∈ Ico a (b-1), (f (i+1) - f i) * G (i+1)| ≤
        (f (b-1) - f a) * 2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ i ∈ Ico a (b-1), (f (i+1) - f i) * 2 := by
          apply sum_le_sum
          intro i _
          have hi := sub_nonneg.mpr (hm (Nat.le_succ i))
          rw [abs_mul, abs_of_nonneg hi]
          exact mul_le_mul_of_nonneg_left (hG _) hi
        _ = _ := by
          rw [← sum_mul, sum_Ico_eq_sub _ (by omega : a ≤ b-1),
            sum_range_sub, sum_range_sub]; ring
    have he := sum_Ico_by_parts f g hab
    simp only [smul_eq_mul] at he
    change (∑ m ∈ Ico a b, f m * g m) = f (b-1) * G b - f a * G a -
      ∑ i ∈ Ico a (b-1), (f (i+1) - f i) * G (i+1) at he
    change |∑ m ∈ Ico a b, f m * g m| ≤ 4 * f b
    rw [he]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    linarith only [hbound (b-1) b, hbound a a, hsum, hm (Nat.sub_le b 1)]
  · simpa [Ico_eq_empty_of_le (not_lt.mp hab)] using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hpos b)

end

end Task3Disp
end

section
namespace Task3Disp

open Finset

noncomputable section

theorem tau_power_cap (J : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H n : ℕ, 0 < H → n ≤ H →
      (n.divisors.card : ℝ) ^ J ≤ C * (H : ℝ) ^ η := by
  let e := η / (J + 1 : ℝ)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A, hA, hτ⟩ := Task3HB.divisor_bound e he
  refine ⟨A ^ J, pow_pos hA _, fun H n hH hn => ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (n : ℝ) ≤ H := by exact_mod_cast hn
  have hτ' := (hτ n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' he.le) hA.le)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ' J).trans
  rw [mul_pow, ← Real.rpow_natCast ((H : ℝ)^e), ← Real.rpow_mul (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA.le _)
  apply Real.rpow_le_rpow_of_exponent_le hH'

  unfold e
  have hJ : (0 : ℝ) < J + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
  nlinarith only [hη]

end

end Task3Disp
end

section
namespace Task3.Boxes

open Finset Dyadic2k Task3HB
noncomputable section

def discardError (P k : ℕ) (c : ℕ → ℝ) :=
  test (height k) (combinedKernel (height k) (Task3HB.band (height k)) c) (discarded P)

theorem discarded_mass (P k : ℕ) (hP : 0 < P) :
    ∑ n ∈ Ico 1 (2^k), discarded P n ≤ (k : ℝ) * Real.log ((2*P : ℕ) : ℝ) := by
  have hh := (removed_mass k P hP).2
  apply le_trans _ hh
  rw [le_sub_iff_add_le, reducedSet, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  unfold discarded
  split_ifs <;> simp_all [ArithmeticFunction.vonMangoldt_nonneg]

theorem discard_row (P k r : ℕ) (hP : 0 < P) (hr : 0 < r) :
    |test (height k) (reducedKernel (height k) r) (discarded P)| ≤
      (k : ℝ) * Real.log ((2*P : ℕ) : ℝ) := by
  have hi : 1 / (r.totient : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hr)).mpr
      (by exact_mod_cast Nat.totient_pos.mpr hr)
  have hnn : 0 ≤ 1 / (r.totient : ℝ) := by positivity
  have hk (n : ℕ) : |reducedKernel (height k) r n| ≤ 1 := by
    unfold reducedKernel
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  unfold test
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (discarded_mass P k hP)
  apply sum_le_sum
  intro n _
  have hd : 0 ≤ discarded P n := by unfold discarded; split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  simpa only [abs_mul, abs_of_nonneg hd,one_mul] using mul_le_mul_of_nonneg_right (hk n) hd

theorem discard_power (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k P : ℕ, 0 < P →
    (k : ℝ)*Real.log ((2*P : ℕ) : ℝ) ≤ (height k : ℝ)^(1/8 : ℝ) →
    ∀ c : ℕ → ℝ, HasSplits J k c →
      |discardError P k c| ≤ C*(height k : ℝ)^(299/400 : ℝ) := by
  obtain ⟨A,hA,hτ⟩ := Task3Disp.tau_power_cap J (1/16) (by norm_num)
  refine ⟨((J:ℝ)+1)*A,by positivity,?_⟩
  intro k P hP hsize c hc
  let H := height k
  have hH : 0 < H := Nat.two_pow_pos k
  have hR : 0 < (H:ℝ) := by exact_mod_cast hH
  let R := Task3HB.band H
  have cardR : (R.card : ℝ) ≤ (H:ℝ)^(14/25:ℝ) := by
    have hle := (card_le_card (filter_subset Odd
      (Ioc ⌊(H:ℝ)^(499/1000:ℝ)⌋₊ ⌊(H:ℝ)^(14/25:ℝ)⌋₊))).trans
      (show (Ioc ⌊(H:ℝ)^(499/1000:ℝ)⌋₊ ⌊(H:ℝ)^(14/25:ℝ)⌋₊).card ≤ _ by
        exact Nat.card_Ioc _ _ ▸ Nat.sub_le _ _)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  let M := ((J:ℝ)+1)*(A*(H:ℝ)^(1/16:ℝ))*(H:ℝ)^(1/8:ℝ)
  rw [discardError,test_combinedKernel]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r ∈ R, M := by
      apply sum_le_sum
      intro r hr
      have h := Finset.mem_filter.mp hr
      have hi := Finset.mem_Ioc.mp h.1
      have hweight := hc.1 r hi.1 hi.2 h.2
      have hu := (band_bounds (show 1 ≤ H from hH) hr).2.2
      rw [abs_mul]
      exact mul_le_mul (hweight.trans (mul_le_mul_of_nonneg_left (hτ H r hH hu) (by positivity)))
        ((discard_row P k r hP (by omega)).trans hsize) (abs_nonneg _) (by positivity)
    _ ≤ (H:ℝ)^(14/25:ℝ) * M := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cardR (by dsimp [M]; positivity)
    _ = _ := by
      dsimp only [M,H]
      rw [show (299/400:ℝ) = 14/25 + 1/16 + 1/8 by norm_num,Real.rpow_add hR,Real.rpow_add hR]
      ring

theorem discard_small (P : ℕ → ℕ) (hP : ∀ k, 0 < P k)
    (hs : ∀ᶠ k : ℕ in Filter.atTop,
      (k:ℝ)*Real.log ((2*P k : ℕ):ℝ) ≤ (height k : ℝ)^(1/8 : ℝ)) :
    SmallTail (fun k => discardError (P k) k) := by
  intro _ J ε hε
  obtain ⟨C,hC,hpow⟩ := discard_power J
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 101/400)).bound (div_pos hε hC)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog)
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp hs
  refine ⟨max 64 (max B L),le_max_left _ _,?_⟩
  intro k hk c hc
  let H := height k
  have h1 : 1 < H := Nat.one_lt_pow (by omega) (by decide)
  have hR : 1 < (H:ℝ) := by exact_mod_cast h1
  have hpos : 0 < (H:ℝ) := zero_lt_one.trans hR
  have hl := Real.log_pos hR
  have hh := hB H (by have := k.lt_two_pow_self; dsimp [H,height]; omega)
  simp only [Real.norm_eq_abs,abs_of_pos hl,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) _)] at hh
  apply (hpow k (P k) (hP k) (hL k (by omega)) c hc).trans
  change C*(H:ℝ)^(299/400:ℝ) ≤ ε*((H:ℝ)/Real.log H)
  rw [← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ ≤ C*(H:ℝ)^(299/400:ℝ)*(ε/C*(H:ℝ)^(101/400:ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ε*((H:ℝ)^(299/400:ℝ)*(H:ℝ)^(101/400:ℝ)) := by field_simp
    _ = _ := by rw [← Real.rpow_add hpos,show (299/400+101/400:ℝ) = 1 by norm_num,Real.rpow_one]

end
end Task3.Boxes
end

section
namespace Task3.Split

open Dyadic2k Finset
open scoped Classical
noncomputable section

def band (k : ℕ) := (Ioc (T k) (D k)).filter (fun r => Odd r)

def pair (k : ℕ) (c E : ℕ → ℝ) : ℝ := ∑ r ∈ band k, c r * E r

def conv (α β : ℕ → ℝ) (r : ℕ) := ∑ d ∈ r.divisors, α d * β (r / d)

def factor (J k : ℕ) (x : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ n, |a n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ n, level k x < n → a n = 0)

theorem pair_congr {k : ℕ} {c d E : ℕ → ℝ}
    (h : ∀ r ∈ band k, c r = d r) : pair k c E = pair k d E := by
  exact sum_congr rfl fun r hr => congrArg (· * E r) (h r hr)

theorem pair_mix {k N : ℕ} (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ) (E : ℕ → ℝ) :
    pair k (fun r => ∑ i, b i * conv (α i) (β i) r) E =
      ∑ i, b i * pair k (conv (α i) (β i)) E := by
  simp only [pair, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem split_bound {J k : ℕ} {c E : ℕ → ℝ} {x B : ℝ}
    (hs : HasSplits J k c) (hx : 332/1000 ≤ x) (hx' : x ≤ 14/25) (hB : 0 ≤ B)
    (h : ∀ α β, factor J k x α → factor J k (14/25-x) β →
      |pair k (conv α β) E| ≤ B) : |pair k c E| ≤ (1+(k:ℝ))^J * B := by
  obtain ⟨N,b,α,β,hb,hw,hsupp,he⟩ := hs.2 x hx hx'
  have he' : ∀ r ∈ band k, c r = ∑ i, b i * conv (α i) (β i) r := by
    intro r hr
    obtain ⟨⟨ht,hd⟩,ho⟩ := (show (T k < r ∧ r ≤ D k) ∧ Odd r by
      simpa [band] using hr)
    exact he r ht hd ho
  rw [pair_congr he', pair_mix]
  calc
    _ ≤ ∑ i, |b i * pair k (conv (α i) (β i)) E| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |b i| * B := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h _ _
        ⟨fun n => (hw i n).1, fun n => (hsupp i n).1⟩
        ⟨fun n => (hw i n).2, fun n => (hsupp i n).2⟩) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb hB

end
end Task3.Split
end

section
namespace Task3.Split

open Finset Dyadic2k
open scoped Classical
noncomputable section

def rectangle (A B : ℕ) := Icc 1 A ×ˢ Icc 1 B

theorem conv_on_rectangle (A B r : ℕ) (α β : ℕ → ℝ)
    (ha : ∀ d, A < d → α d = 0) (hb : ∀ d, B < d → β d = 0) :
    conv α β r = ∑ z ∈ (rectangle A B).filter (fun z => z.1*z.2 = r), α z.1 * β z.2 := by
  let s := (rectangle A B).filter (fun z => z.1*z.2 = r)
  have hsub : s ⊆ r.divisorsAntidiagonal := by
    intro z hz
    obtain ⟨⟨⟨hz₁,_⟩,⟨hz₂,_⟩⟩, he⟩ :
        ((1 ≤ z.1 ∧ z.1 ≤ A) ∧ (1 ≤ z.2 ∧ z.2 ≤ B)) ∧ z.1*z.2=r := by
      simpa [s, rectangle] using hz
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨he, he ▸ Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [conv, ← Nat.sum_divisorsAntidiagonal (fun d e => α d * β e)]
  symm
  apply sum_subset hsub
  intro z hz hzs
  have hp := Nat.mem_divisorsAntidiagonal.mp hz
  have hp' := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
  by_cases hA : A < z.1
  · rw [ha _ hA, zero_mul]
  by_cases hB : B < z.2
  · rw [hb _ hB, mul_zero]
  exfalso
  apply hzs
  simp only [s, rectangle, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,hp.1⟩

theorem pair_as_rectangle (k A B : ℕ) (α β E : ℕ → ℝ)
    (ha : ∀ d, A < d → α d = 0) (hb : ∀ d, B < d → β d = 0) :
    pair k (conv α β) E =
      ∑ z ∈ (rectangle A B).filter (fun z => z.1*z.2 ∈ band k),
        (α z.1 * β z.2) * E (z.1*z.2) := by
  unfold pair
  simp_rw [conv_on_rectangle A B _ α β ha hb, sum_mul]
  calc
    _ = ∑ r ∈ band k, ∑ z ∈ (rectangle A B).filter (fun z => z.1*z.2 = r),
          (α z.1 * β z.2) * E (z.1*z.2) := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = _ := sum_fiberwise_eq_sum_filter _ _ _ _

end
end Task3.Split
end

section
namespace Task3.Boxes

open Finset Dyadic2k Task3HB
noncomputable section

def sifted (P k : ℕ) (c : ℕ → ℝ) := test (height k)
  (combinedKernel (height k) (Task3HB.band (height k)) c) (sift P ArithmeticFunction.vonMangoldt)

theorem signedFour_eq_add (k P : ℕ) (c : ℕ → ℝ) :
    signedFour k c = sifted P k c + discardError P k c := by
  let H := height k
  let w := combinedKernel H (Task3HB.band H) c
  change 4 * _ - 6 * _ + 4 * _ - _ = _
  rw [← test_four H w]
  change test H w _ = test H w _ + test H w _
  unfold test
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  change w n * _ = w n * (if n.Coprime P then _ else 0) + w n * (if n.Coprime P then 0 else _)
  split <;> simp

theorem stmt_iff_sifted (P : ℕ → ℕ) (hP : ∀ k, 0 < P k)
    (hs : ∀ᶠ k : ℕ in Filter.atTop,
      (k:ℝ)*Real.log ((2*P k : ℕ):ℝ) ≤ (height k : ℝ)^(1/8 : ℝ)) :
    stmt_lit_3 ↔ SmallTail (fun k => sifted (P k) k) := by
  rw [stmt_lit_3_iff_centered_four]
  have hd := discard_small P hP hs
  constructor
  · intro h
    apply smallTail_perturb h hd
    intro k c
    rw [show sifted (P k) k c = signedFour k c - discardError (P k) k c by
      rw [signedFour_eq_add k (P k) c,add_sub_cancel_right]]
    exact abs_sub _ _
  · intro h
    apply smallTail_perturb h hd
    intro k c
    rw [signedFour_eq_add k (P k) c]
    exact abs_add_le _ _

def boxError (P k j : ℕ) (d : slots j → Fin (k+1)) (r : ℕ) :=
  test (height k) (reducedKernel (height k) r)
    (sift P (box (cutoff (height k) 4) j k d))

def boxSum (P k j : ℕ) (c : ℕ → ℝ) :=
  ∑ d : slots j → Fin (k+1), Split.pair k c (boxError P k j d)

theorem sifted_eq_boxes (P k : ℕ) (c : ℕ → ℝ) :
    sifted P k c = 4*boxSum P k 0 c - 6*boxSum P k 1 c + 4*boxSum P k 2 c - boxSum P k 3 c := by
  let H := height k
  let y := cutoff H 4
  let w := combinedKernel H (Task3HB.band H) c
  have row (j : ℕ) : boxSum P k j c =
      ∑ n ∈ Ico 1 H, w n * ∑ d : slots j → Fin (k+1), sift P (box y j k d) n := by
    unfold boxSum
    have h (d : slots j → Fin (k+1)) : Split.pair k c (boxError P k j d) =
        test H w (sift P (box y j k d)) := (test_combinedKernel ..).symm
    simp_rw [h]
    unfold test
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [row,row,row,row]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  change (∑ n ∈ Ico 1 H, _) = _
  refine sum_congr rfl fun n hn => ?_
  have h := prime_weight_four_boxes P k n (mem_Ico.mp hn).2
  dsimp only at h
  by_cases hc : n.Coprime P
  · have hd : discarded P n = 0 := ite_eq_left hc
    rw [hd, zero_add] at h
    change w n * (if n.Coprime P then ArithmeticFunction.vonMangoldt n else 0) = _
    rw [ite_eq_left hc, h]
    dsimp only [y,H,height]
    simp only [← mul_sum]
    ring
  · have hz (f : Arith) : sift P f n = 0 := ite_eq_right hc
    simp [hz]

def boxEstimate (P J k j : ℕ) (d : slots j → Fin (k+1)) (B : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 14/25 ∧
    ∀ α β, Split.factor J k x α → Split.factor J k (14/25-x) β →
      |Split.pair k (Split.conv α β) (boxError P k j d)| ≤ B

theorem sifted_bound (P J k : ℕ) (c : ℕ → ℝ) (hc : HasSplits J k c) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j ≤ 3, ∀ d, boxEstimate P J k j d B) :
    |sifted P k c| ≤ 15*(1+(k:ℝ))^(J+8)*B := by
  let U := (1+(k:ℝ))^(J+8)*B
  have hb (j : ℕ) (hj : j ≤ 3) : |boxSum P k j c| ≤ U := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d : slots j → Fin (k+1), (1+(k:ℝ))^J*B := by
        apply sum_le_sum
        intro d _
        obtain ⟨x,hx,hx',ht⟩ := h j hj d
        exact Split.split_bound hc hx hx' hB ht
      _ ≤ U := by
        simp only [sum_const,card_univ,box_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
        unfold U
        rw [pow_add (1+(k:ℝ)) J 8, add_comm (k:ℝ) 1]
        have hp := pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ k from Nat.cast_nonneg k] : 1 ≤ 1+(k:ℝ)) (show 2*j+2 ≤ 8 by omega)
        calc
          _ ≤ (1+(k:ℝ))^8 * ((1+(k:ℝ))^J*B) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _ := by ring
  have h0 := abs_le.mp (hb 0 (by decide))
  have h1 := abs_le.mp (hb 1 (by decide))
  have h2 := abs_le.mp (hb 2 (by decide))
  have h3 := abs_le.mp (hb 3 (by decide))
  rw [sifted_eq_boxes,abs_le]
  dsimp [U] at *
  constructor <;> linarith

theorem stmt_of_box_estimates (P : ℕ → ℕ) (hP : ∀ k, 0 < P k)
    (hs : ∀ᶠ k : ℕ in Filter.atTop,
      (k:ℝ)*Real.log ((2*P k : ℕ):ℝ) ≤ (height k : ℝ)^(1/8 : ℝ))
    (h : DirichletGRHProp → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧
      ∀ k ≥ K, ∃ B : ℝ, 0 ≤ B ∧ 15*(1+(k:ℝ))^(J+8)*B ≤ ε*scale k ∧
        ∀ j ≤ 3, ∀ d, boxEstimate (P k) J k j d B) : stmt_lit_3 := by
  apply (stmt_iff_sifted P hP hs).mpr
  intro grh J ε hε
  obtain ⟨K,hK,ht⟩ := h grh J ε hε
  refine ⟨K,hK,?_⟩
  intro k hk c hc
  obtain ⟨B,hB,hs',hbox⟩ := ht k hk
  exact (sifted_bound _ _ _ c hc B hB hbox).trans hs'

end
end Task3.Boxes
end

section
namespace Task3.Boxes

open Task3HB Dyadic2k Filter
open scoped Topology
noncomputable section

def w (k : ℕ) : ℕ := 2 ^ (k / (16 + Nat.log 2 (k+1))^2)
def smallPrimeProduct (k : ℕ) := (w k).factorial

theorem factorial_log (v : ℕ) (hv : 1 ≤ v) :
    Real.log ((2*v.factorial : ℕ):ℝ) ≤ 2*(v:ℝ)^2 := by
  have hr : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v.factorial := by exact_mod_cast v.factorial_pos
  have h := Real.log_le_log hp (show (v.factorial:ℝ) ≤ (v:ℝ)^v by exact_mod_cast v.factorial_le_pow)
  rw [Real.log_pow] at h
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)
  push_cast
  rw [Real.log_mul (by norm_num) hp.ne']
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  nlinarith only [h, h2, mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr), sq_nonneg ((v:ℝ)-1), hr]

theorem cutoff_sq_bound (k : ℕ) : (w k : ℝ)^2 ≤ (height k : ℝ)^(1/16:ℝ) := by
  let M := (16 + Nat.log 2 (k+1))^2
  have hM : 32 ≤ M := (show 32 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left (Nat.le_add_right 16 _) 2)
  have ht : (k/M)*32 ≤ k := (Nat.mul_le_mul_left (k/M) hM).trans (Nat.div_mul_le_self k M)
  have ht' : (k/M:ℕ)*32 ≤ k := ht
  have hrr : ((k/M:ℕ):ℝ)*32 ≤ k := by exact_mod_cast ht'
  change (((2^(k/M):ℕ):ℝ))^2 ≤ (((2^k:ℕ):ℝ))^(1/16:ℝ)
  push_cast
  rw [← pow_mul,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

theorem cutoff_capacity : ∀ᶠ k : ℕ in atTop,
    (k:ℝ)*Real.log ((2*smallPrimeProduct k:ℕ):ℝ) ≤ (height k:ℝ)^(1/8:ℝ) := by
  let a := (2:ℝ)^(1/16:ℝ)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 ha
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with k hk
  have hH : (0:ℝ) < height k := by exact_mod_cast Nat.two_pow_pos k
  have he : a^k = (height k:ℝ)^(1/16:ℝ) := by
    dsimp only [a,height]
    push_cast
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast_mul (by norm_num),mul_comm]
  have hk' : (k:ℝ)/a^k < 1/2 := by simpa using hk
  have ht := (div_lt_iff₀ (pow_pos (zero_lt_one.trans ha) k)).mp hk'
  rw [he] at ht
  have hw := factorial_log (w k) (by unfold w; exact Nat.one_le_two_pow)
  calc
    _ ≤ (k:ℝ) * (2*(w k:ℝ)^2) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ = (2*(k:ℝ)) * (w k:ℝ)^2 := by ring
    _ ≤ (height k:ℝ)^(1/16:ℝ)*(height k:ℝ)^(1/16:ℝ) :=
      mul_le_mul (by linarith) (cutoff_sq_bound k) (sq_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hH]; norm_num

theorem stmt_lit_3_of_dyadic_boxes
    (h : DirichletGRHProp → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧
      ∀ k ≥ K, ∃ B : ℝ, 0 ≤ B ∧ 15*(1+(k:ℝ))^(J+8)*B ≤ ε*scale k ∧
        ∀ j ≤ 3, ∀ d, boxEstimate (smallPrimeProduct k) J k j d B) : stmt_lit_3 :=
  stmt_of_box_estimates _ (fun k => (w k).factorial_pos) cutoff_capacity h

end
end Task3.Boxes
end

section
namespace Task3.ModularFourier

open Finset Dyadic2k Task3HB
noncomputable section
variable {q : ℕ} [NeZero q]

def point (x z : ZMod q) : ℂ := if z = x then 1 else 0

theorem point_unit_sum (x : ZMod q) :
    (∑ u : (ZMod q)ˣ, point x u) = if IsUnit x then 1 else 0 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨v,rfl⟩ := hx
    simp only [point,Units.val_inj,Units.isUnit,↓reduceIte,sum_ite_eq',mem_univ]
  · have h (u : (ZMod q)ˣ) : u.val ≠ x := fun he => hx (he ▸ u.isUnit)
    simp [point,h,hx]

theorem point_curve_sum (a : (ZMod q)ˣ) (x y : ZMod q) :
    (∑ u : (ZMod q)ˣ, point x u * point y (↑(a*u⁻¹))) =
      if x*y = a.val then 1 else 0 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨v,rfl⟩ := hx
    have he : (↑(a*v⁻¹) : ZMod q) = y ↔ v.val*y = a.val := by
      constructor
      · rintro rfl
        simp [mul_left_comm]
      · intro h
        rw [Units.val_mul,← h]
        simp [mul_comm]
    simp only [point, Units.val_inj, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ↓reduceIte, he]
  · have hu (u : (ZMod q)ˣ) : u.val ≠ x := fun he => hx (he ▸ u.isUnit)
    have hxy : x*y ≠ a.val := fun h => hx ((Commute.all x y).isUnit_mul_iff.mp (h ▸ a.isUnit)).1
    simp [point,hu,hxy]

theorem pairing_point (a : (ZMod q)ˣ) (x y : ZMod q) :
    pairing a (point x) (point y) = (if x*y = a.val then 1 else 0) -
      (if IsUnit (x*y) then 1/(q.totient : ℂ) else 0) := by
  classical
  rw [pairing,point_curve_sum,point_unit_sum,point_unit_sum]
  simp only [(Commute.all x y).isUnit_mul_iff]
  split_ifs <;> simp_all

theorem point_weight (x h : ZMod q) :
    fourierWeight (point x) h = (q:ℂ)⁻¹ * wave (-h) x := by
  simp [fourierWeight,ZMod.dft_apply,point,wave,smul_eq_mul,mul_ite]

def completedPoint (a : (ZMod q)ˣ) (x y : ZMod q) : ℂ :=
  ∑ h ∈ univ.erase 0, ∑ j ∈ univ.erase 0,
    (((q:ℂ)⁻¹ * wave (-h) x) * ((q:ℂ)⁻¹ * wave (-j) y)) * coeff a h j

theorem completedPoint_eq (a : (ZMod q)ˣ) (x y : ZMod q) :
    completedPoint a x y = (if x*y = a.val then 1 else 0) -
      (if IsUnit (x*y) then 1/(q.totient : ℂ) else 0) := by
  rw [← pairing_point,completed_pairing]
  simp only [completedPoint,point_weight]

def completedRow (k r x y : ℕ) : ℂ :=
  if hr : Odd r then
    haveI : NeZero r := ⟨by rintro rfl; simp at hr⟩
    let a := ZMod.unitOfCoprime (height k) (hr.coprime_two_left.pow_left k)
    if Odd (x*y) then completedPoint a x y else 0
  else 0

theorem completedRow_eq (k r x y : ℕ) (hr : Odd r) :
    completedRow k r x y = (reducedKernel (height k) r (x*y) : ℂ) := by
  have : NeZero r := ⟨by rintro rfl; simp at hr⟩
  unfold completedRow reducedKernel
  rw [dite_eq_left hr]
  by_cases ho : Odd (x*y)
  · simp only [ho,↓reduceIte,true_and,completedPoint_eq,
      ← Nat.cast_mul,ZMod.isUnit_iff_coprime,
      Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_natCast,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_zero]
    change ((if (↑(x*y) : ZMod r) = (height k : ℕ) then 1 else 0) - _) = _
    simp only [ZMod.natCast_eq_natCast_iff']
  · simp [ho]

end
end Task3.ModularFourier
end

section
namespace Task3.Boxes

open Finset Task3HB
noncomputable section

private theorem crossing {ι : Type*} (s : Finset ι) (d : ι → ℕ) (L : ℕ)
    (hs : L ≤ 3*∑ i ∈ s, d i) (hd : ∀ i, 3*d i ≤ L) :
    ∃ t ⊆ s, L ≤ 3*∑ i ∈ t, d i ∧ 3*(∑ i ∈ t, d i) ≤ 2*L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hs,by simp⟩
  | insert i s hi ih =>
    by_cases h : L ≤ 3*∑ i ∈ s, d i
    · obtain ⟨t,ht,h₁,h₂⟩ := ih h
      exact ⟨t,ht.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert i s,Subset.rfl,hs,?_⟩
      rw [sum_insert hi]
      have := hd i
      omega

theorem middle_slots {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    let L := ∑ i, d i
    (∀ i, 3*d i ≤ 2*L) → ∃ t : Finset ι,
      L ≤ 3*(∑ i ∈ t, d i) ∧ 2*(∑ i ∈ t, d i) ≤ L := by
  classical
  intro L h
  have hmid : ∃ t : Finset ι, L ≤ 3*(∑ i ∈ t, d i) ∧ 3*(∑ i ∈ t, d i) ≤ 2*L := by
    by_cases hbig : ∃ i, L ≤ 3*d i
    · obtain ⟨i,hi⟩ := hbig
      exact ⟨{i},by simpa using hi,by simpa using h i⟩
    · push Not at hbig
      obtain ⟨t,_,h₁,h₂⟩ := crossing univ d L (by dsimp [L]; omega) (fun i => (hbig i).le)
      exact ⟨t,h₁,h₂⟩
  obtain ⟨t,h₁,h₂⟩ := hmid
  by_cases hshort : 2*(∑ i ∈ t, d i) ≤ L
  · exact ⟨t,h₁,hshort⟩
  · have he : (∑ i ∈ t, d i)+(∑ i ∈ tᶜ, d i)=L := sum_add_sum_compl t d
    exact ⟨tᶜ,by omega,by omega⟩

end
end Task3.Boxes
end

section
namespace Task3.FrequencyAssembly

open Finset Dyadic2k Task3HB Task3.Boxes Task3.ModularFourier
noncomputable section

def group (P k j : ℕ) (d : slots j → Fin (k+1)) (s : Finset (slots j)) : Arith :=
  ∏ i ∈ s, sift P (slice (word (cutoff (height k) 4) j i) (d i).val)

def frequencyRow (k r : ℕ) (f g : Arith) : ℂ :=
  ∑ n ∈ Ico 1 (height k), ∑ z ∈ n.divisorsAntidiagonal,
    ((f z.1 * g z.2 : ℝ) : ℂ) * completedRow k r z.1 z.2

theorem frequencyRow_eq (k r : ℕ) (hr : Odd r) (f g : Arith) :
    frequencyRow k r f g = (test (height k) (reducedKernel (height k) r) (f*g : Arith) : ℂ) := by
  unfold frequencyRow test
  push_cast
  refine sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [completedRow_eq _ _ _ _ hr,(Nat.mem_divisorsAntidiagonal.mp hz).1]
  push_cast
  ring

theorem groups_multiply (P k j : ℕ) (d : slots j → Fin (k+1)) (s : Finset (slots j)) :
    group P k j d s * group P k j d sᶜ = sift P (box (cutoff (height k) 4) j k d) := by
  rw [sifted_box_factors]
  exact prod_mul_prod_compl _ _

def frequencySum (k A B : ℕ) (α β : ℕ → ℝ) (f g : Arith) : ℂ :=
  ∑ z ∈ (Split.rectangle A B).filter (fun z => z.1*z.2 ∈ Split.band k),
    ((α z.1 * β z.2 : ℝ) : ℂ) * frequencyRow k (z.1*z.2) f g

theorem frequencySum_eq (P k j A B : ℕ) (d : slots j → Fin (k+1)) (s : Finset (slots j))
    (α β : ℕ → ℝ) (ha : ∀ n, A < n → α n = 0) (hb : ∀ n, B < n → β n = 0) :
    frequencySum k A B α β (group P k j d s) (group P k j d sᶜ) =
      (Split.pair k (Split.conv α β) (boxError P k j d) : ℂ) := by
  rw [Split.pair_as_rectangle k A B α β _ ha hb,Complex.ofReal_sum]
  unfold frequencySum
  refine sum_congr rfl fun z hz => ?_
  have ho : Odd (z.1*z.2) := (mem_filter.mp (mem_filter.mp hz).2).2
  rw [frequencyRow_eq _ _ ho,groups_multiply]
  simp only [Complex.ofReal_mul,boxError]

def CompletedBoxBound : Prop :=
  DirichletGRHProp → ∀ J A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ,
    ∀ k ≥ K, ∀ j ≤ 3, ∀ d : slots j → Fin (k+1),
      ∃ (s : Finset (slots j)) (x : ℝ), 332/1000 ≤ x ∧ x ≤ 14/25 ∧
        ∀ α β, Split.factor J k x α → Split.factor J k (14/25-x) β →
          ‖frequencySum k (level k x) (level k (14/25-x)) α β
            (group (smallPrimeProduct k) k j d s) (group (smallPrimeProduct k) k j d sᶜ)‖ ≤
            C * (height k : ℝ) / (1+(k:ℝ))^A

theorem stmt_lit_3_of_completedBoxBound (h : CompletedBoxBound) : stmt_lit_3 := by
  apply stmt_lit_3_of_dyadic_boxes
  intro grh J ε hε
  obtain ⟨C,hC,K,hmain⟩ := h grh J (J+8+2)
  obtain ⟨k₀,h₀⟩ := exists_nat_gt (15*C/ε)
  refine ⟨max 64 (max K k₀),le_max_left _ _,?_⟩
  intro k hk
  have hK := (le_max_left K k₀).trans ((le_max_right 64 _).trans hk)
  have hk₀ := (le_max_right K k₀).trans ((le_max_right 64 _).trans hk)
  have hpos : 0 < 1+(k:ℝ) := by positivity
  have hpay : 15*C ≤ ε*(1+(k:ℝ)) := by
    have := (div_lt_iff₀ hε).mp (h₀.trans_le (Nat.cast_le.mpr hk₀))
    linarith
  have hH : (0:ℝ) < height k := by exact_mod_cast Nat.two_pow_pos k
  refine ⟨C*(height k:ℝ)/(1+(k:ℝ))^(J+8+2),by positivity,?_,?_⟩
  · have hscale : Real.log (height k : ℝ) ≤ 1+(k:ℝ) := by
      unfold height
      push_cast
      rw [Real.log_pow]
      have ht := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k : (0:ℝ)≤k)]
    have hlog : 0 < Real.log (height k : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (Nat.one_lt_two_pow (show k ≠ 0 by omega))
    calc
      _ = (15*C / (1+(k:ℝ))) * ((height k:ℝ)/(1+(k:ℝ))) := by
        rw [pow_add (1+(k:ℝ)) (J+8) 2]
        field_simp
      _ ≤ ε * ((height k:ℝ)/(1+(k:ℝ))) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr hpay) (by positivity)
      _ ≤ ε * scale k := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hH.le hlog hscale) hε.le
  · intro j hj d
    obtain ⟨s,x,hx,ht,hb⟩ := hmain k hK j hj d
    refine ⟨x,hx,ht,fun α β ha hb' => ?_⟩
    have hrow := hb α β ha hb'
    rwa [frequencySum_eq _ _ _ _ _ _ _ _ _ ha.2 hb'.2,Complex.norm_real,Real.norm_eq_abs] at hrow

end
end Task3.FrequencyAssembly
end

end RemainingFreqReduction

import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpHarmonic
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpGramDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpWClass
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDiag

/-! Weighted sums under two residue maps.  A uniform bound for the
weight of a fibre suffices to push a nonnegative kernel down to the
finite residue field.  With equal moduli we retain the full weight
only on the first variable. -/
noncomputable section
namespace Dwork.FKM
open Finset

variable {ι κ X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem push_weight {I : Finset ι} {S : Finset X} (x : ι → X) (w : ι → ℝ)
    (hx : ∀ i ∈ I, x i ∈ S) {H : ℝ}
    (h : ∀ a ∈ S, (∑ i ∈ I with x i = a, w i) ≤ H)
    (F : X → ℝ) (hF : ∀ a ∈ S, 0 ≤ F a) :
    (∑ i ∈ I, w i * F (x i)) ≤ H * ∑ a ∈ S, F a := by
  rw [← sum_fiberwise_of_maps_to hx, mul_sum]
  refine sum_le_sum fun a ha => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h a ha) (hF a ha))
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem push_weights {I : Finset ι} {J : Finset κ} {S : Finset X} {T : Finset Y}
    (x : ι → X) (y : κ → Y) (w : ι → ℝ) (v : κ → ℝ)
    (hx : ∀ i ∈ I, x i ∈ S) (hy : ∀ j ∈ J, y j ∈ T) {H K : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hK : 0 ≤ K)
    (h : ∀ a ∈ S, (∑ i ∈ I with x i = a, w i) ≤ H)
    (k : ∀ b ∈ T, (∑ j ∈ J with y j = b, v j) ≤ K)
    (F : X → Y → ℝ) (hF : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ F a b) :
    (∑ i ∈ I, ∑ j ∈ J, w i * v j * F (x i) (y j)) ≤
      H * K * ∑ a ∈ S, ∑ b ∈ T, F a b := by
  have h₁ := push_weight x w hx h (fun a => K * ∑ b ∈ T, F a b)
    (fun a ha => mul_nonneg hK (sum_nonneg (hF a ha)))
  rw [← mul_sum, ← mul_assoc] at h₁
  refine le_trans (sum_le_sum fun i hi => ?_) h₁
  simp_rw [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (push_weight y v hy k (F (x i)) (hF (x i) (hx i hi))) (hw i hi)

omit [DecidableEq X] in
theorem push_weights_row {I : Finset ι} {J : Finset κ} {T : Finset Y}
    (x : ι → X) (y : κ → Y) (w : ι → ℝ) (v : κ → ℝ)
    (hy : ∀ j ∈ J, y j ∈ T) {W K R : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (h : (∑ i ∈ I, w i) ≤ W)
    (k : ∀ b ∈ T, (∑ j ∈ J with y j = b, v j) ≤ K)
    (F : X → Y → ℝ) (hF : ∀ a, ∀ b ∈ T, 0 ≤ F a b)
    (hrow : ∀ a, (∑ b ∈ T, F a b) ≤ R) :
    (∑ i ∈ I, ∑ j ∈ J, w i * v j * F (x i) (y j)) ≤ W * K * R := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (mul_nonneg hK hR))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp_rw [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((push_weight y v hy k (F (x i)) (hF (x i))).trans
      (mul_le_mul_of_nonneg_left (hrow (x i)) hK)) (hw i hi)

end Dwork.FKM

end

/-!
Bounds for one ordered pair of moduli in the amplified Gram sum.
Only the common-modulus, common-residue zero tone needs an arithmetic
exception estimate. All other terms are majorized by complete tone sums.
-/
noncomputable section
namespace Dwork.FKM.AmpPair
open Finset

private theorem harmonic {p X E P : ℝ} (hp : 1 ≤ p) (hP : p ≤ P) (hX : 0 < X)
    (hE : 1 + Real.log (p*X) ≤ E) (hE₀ : 0 ≤ E) :
    P * (32 * p * X * (1 + Real.log (p*X))) + 4 * p^2 * (32 * X * (1 + Real.log X)) ≤
      160 * P * p * E * X := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hP₀ := hp₀.trans_le hP
  have hx : 1 + Real.log X ≤ E :=
    le_trans (add_le_add le_rfl
      (Real.log_le_log hX (le_mul_of_one_le_left hX.le hp))) hE
  calc
    _ ≤ P * (32 * p * X * E) + 4 * p^2 * (32 * X * E) := by gcongr
    _ ≤ P * (32 * p * X * E) + 4 * (P*p) * (32 * X * E) := by
      rw [sq]
      gcongr
    _ = _ := by ring

private theorem rotate {ι κ υ : Type*} (I : Finset ι) (J : Finset κ) (T : Finset υ)
    (f : ι → κ → υ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ T, f i j k) = ∑ k ∈ T, ∑ i ∈ I, ∑ j ∈ J, f i j k := by
  rw [sum_comm (s := T) (t := I)]
  exact sum_congr rfl fun _ _ => sum_comm

variable {p c d : ℕ} [NeZero p] [NeZero c] [NeZero d]

def entry (p : ℕ) [NeZero p] (P : ℝ) (A : ℕ) (x : ZMod c) (y : ZMod d)
    (R : Prop) [Decidable R] : ℝ :=
  P * (∑ t : ZMod p, massTone t x y A) +
    if R then 4 * (p:ℝ)^2 * massTone (0:ZMod p) x y A else 0

private def cross (p : ℕ) [NeZero p] (P : ℝ) (A : ℕ) (x : ZMod c) (y : ZMod d) : ℝ :=
  P * (∑ t : ZMod p, massTone t x y A) + 4 * (p:ℝ)^2 * massTone (0:ZMod p) x y A

private def row (p : ℕ) [NeZero p] (P : ℝ) (A : ℕ) (x y : ZMod c) : ℝ :=
  P * (∑ t : ZMod p, massTone t x y A) +
    4 * (p:ℝ)^2 * (if x = y then 0 else massTone (0:ZMod p) x y A)

private theorem cross_sum {P E : ℝ} (hpc : p.Coprime c) (hpd : p.Coprime d)
    (hcd : c.Coprime d) (hP : (p:ℝ) ≤ P)
    (hE : 1 + Real.log ((p:ℝ)*c*d) ≤ E) (he : 0 ≤ E) (A : ℕ) :
    (∑ x ∈ (univ : Finset (ZMod c)).erase 0, ∑ y : ZMod d, cross p P A x y)
      ≤ 160 * P * p * E * ((c:ℝ)*d) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hc : 0 < c := NeZero.pos c
  have hP₀ := zero_lt_one.trans_le (hp.trans hP)
  have hd : 0 < d := NeZero.pos d
  simp only [cross, sum_add_distrib, ← mul_sum]
  rw [rotate _ _ _ (fun x y (t : ZMod p) => massTone t (x:ZMod c) (y:ZMod d) A)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (massTone_ne hpc hpd hcd A) hP₀.le)
    (mul_le_mul_of_nonneg_left (massTone_zero_ne p hcd A) (by positivity))) ?_
  simp only [mul_assoc] at hE ⊢
  simpa only [mul_assoc] using harmonic hp hP (show 0 < (c:ℝ)*d by positivity) hE he

private theorem row_sum {P E : ℝ} (hpc : p.Coprime c) (hP : (p:ℝ) ≤ P)
    (hE : 1 + Real.log ((p:ℝ)*c) ≤ E) (he : 0 ≤ E) (A : ℕ) (x : ZMod c) :
    (∑ y : ZMod c, row p P A x y) ≤ P * A + 160 * P * p * E * c := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hc : 0 < c := NeZero.pos c
  have hP₀ := zero_lt_one.trans_le (hp.trans hP)
  simp only [row, sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod c))) (t := (univ : Finset (ZMod p)))]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (massTone_same hpc x A) hP₀.le)
    (mul_le_mul_of_nonneg_left (massTone_zero_same_ne p x A) (by positivity))) ?_
  rw [mul_add, add_assoc]
  exact add_le_add le_rfl (harmonic hp hP (show 0 < (c:ℝ) by positivity) hE he)

private theorem entry_le_cross (p : ℕ) [NeZero p] (P : ℝ) (A : ℕ)
    (x : ZMod c) (y : ZMod d) (R : Prop) [Decidable R] :
    entry p P A x y R ≤ cross p P A x y := by
  unfold entry cross
  refine add_le_add le_rfl ?_
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (massTone_nonneg _ _ _ _)

private theorem entry_le_row (p : ℕ) [NeZero p] (P : ℝ) (A : ℕ)
    (x y : ZMod c) (R : Prop) [Decidable R] {b : ℝ} (hb : 0 ≤ b) :
    b * entry p P A x y R ≤ b * row p P A x y +
      4 * (p:ℝ)^2 * A * (if R ∧ x = y then b else 0) := by
  by_cases h : x = y
  · subst y
    by_cases hr : R <;> simp [entry, row, massTone_zero_eq, hr]
    ring_nf
    exact le_rfl
  · have he := mul_le_mul_of_nonneg_left (entry_le_cross p P A x y R) hb
    simpa only [cross, row, h, and_false, ite_false, mul_zero, add_zero] using he

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}

theorem distinct {P E H : ℝ} (hpc : p.Coprime c) (hpd : p.Coprime d)
    (hcd : c.Coprime d) (hP : (p:ℝ) ≤ P)
    (hE : 1 + Real.log ((p:ℝ)*c*d) ≤ E) (he : 0 ≤ E) (hH : 0 ≤ H)
    (x : ι → ZMod c) (y : κ → ZMod d) (w : ι → ℝ) (v : κ → ℝ)
    (hx : ∀ i ∈ I, x i ≠ 0) (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ j ∈ J, 0 ≤ v j)
    (h : ∀ a, (∑ i ∈ I with x i = a, w i) ≤ H)
    (k : ∀ b, (∑ j ∈ J with y j = b, v j) ≤ H)
    (R : ι → κ → Prop) [∀ i j, Decidable (R i j)] (A : ℕ) :
    (∑ i ∈ I, ∑ j ∈ J, w i * v j * entry p P A (x i) (y j) (R i j)) ≤
      H * H * (160 * P * p * E * ((c:ℝ)*d)) := by
  have hP₀ := (Nat.cast_nonneg p (α := ℝ)).trans hP
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cross_sum hpc hpd hcd hP hE he A)
    (mul_nonneg hH hH))
  refine le_trans ?_ (push_weights x y w v (fun i hi => mem_erase.mpr ⟨hx i hi, mem_univ _⟩)
    (fun j _ => mem_univ _) hw hH (fun a _ => h a) (fun b _ => k b)
    (cross p P A) (fun a _ b _ => ?_))
  · exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (entry_le_cross p P A (x i) (y j) (R i j))
        (mul_nonneg (hw i hi) (hv j hj))
  · exact add_nonneg (mul_nonneg hP₀ (sum_nonneg fun _ _ => massTone_nonneg _ _ _ _))
      (mul_nonneg (by positivity) (massTone_nonneg _ _ _ _))

theorem common {P E H W B : ℝ} (hpc : p.Coprime c) (hP : (p:ℝ) ≤ P)
    (hE : 1 + Real.log ((p:ℝ)*c) ≤ E) (he : 0 ≤ E) (hH : 0 ≤ H)
    (x : ι → ZMod c) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : (∑ i ∈ I, w i) ≤ W)
    (k : ∀ b, (∑ i ∈ I with x i = b, w i) ≤ H)
    (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (A : ℕ)
    (hB : (∑ i ∈ I, ∑ j ∈ I, if R i j ∧ x i = x j then w i * w j else 0) ≤ B) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * entry p P A (x i) (x j) (R i j)) ≤
      W * H * (P * A + 160 * P * p * E * c) + 4 * (p:ℝ)^2 * A * B := by
  have hP₀ := (Nat.cast_nonneg p (α := ℝ)).trans hP
  have hrow := push_weights_row x x w w (fun _ _ => mem_univ _) hw hH
    (show 0 ≤ P * A + 160 * P * p * E * c by positivity)
    h (fun b _ => k b) (row p P A) (fun a b _ => by
      refine add_nonneg (mul_nonneg hP₀ (sum_nonneg fun _ _ => massTone_nonneg _ _ _ _))
        (mul_nonneg (by positivity) ?_)
      split
      · exact le_rfl
      · exact massTone_nonneg _ _ _ _) (row_sum hpc hP hE he A)
  refine le_trans ?_ (add_le_add hrow (mul_le_mul_of_nonneg_left hB
    (show 0 ≤ 4 * (p:ℝ)^2 * A by positivity)))
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    entry_le_row p P A (x i) (x j) (R i j) (mul_nonneg (hw i hi) (hw j hj))

end Dwork.FKM.AmpPair

end

/-!
Summing the two residue estimates over the primes of the amplifier.
There is a uniform contribution for every ordered pair, and two additional
terms only when the primes coincide.
-/
noncomputable section
namespace Dwork.FKM
open Finset

namespace AmpPair

private theorem collect {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (I : ι → Finset κ)
    (F : (Σ _ : ι, κ) → (Σ _ : ι, κ) → ℝ) {U V R : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : (S.card:ℝ) ≤ R)
    (h : ∀ c ∈ S, ∀ d ∈ S, (∑ i ∈ I c, ∑ j ∈ I d, F ⟨c,i⟩ ⟨d,j⟩) ≤
      U + if c = d then V else 0) :
    (∑ i ∈ S.sigma I, ∑ j ∈ S.sigma I, F i j) ≤ R^2 * U + R * V := by
  calc
    _ ≤ ∑ c ∈ S, ∑ d ∈ S, (U + if c = d then V else 0) := by
      simp only [sum_sigma]
      refine sum_le_sum fun c hc => ?_
      rw [sum_comm]
      exact sum_le_sum (h c hc)
    _ = (S.card:ℝ)^2 * U + (S.card:ℝ) * V := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [sum_congr (s₁ := S) (f := fun c => if c ∈ S then V else 0)
        (g := fun _ => V) rfl (fun _ hc => by simp [hc]), sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr

private theorem common_cost {W H P E C c p A B : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (he : 0 ≤ E) (hp : 0 ≤ p) (hC : 0 ≤ C) (hc : c ≤ 2*C)
    (hw : W ≤ H*C) :
    W * H * (P * A + 160 * P * p * E * c) + 4 * p^2 * A * B ≤
      H * H * (640 * P * p * E * C^2) + (W * H * P * A + 4 * p^2 * A * B) := by
  have h' : W * H * (160 * P * p * E * c) ≤ H * C * H * (160 * P * p * E * (4*C)) := by
    have hc' : c ≤ 4*C := hc.trans (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' (by positivity)) (mul_nonneg hW hH))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hH) (by positivity))
  linarith only [h']

private theorem distinct_cost {H P E C c d p : ℝ} (hP : 0 ≤ P) (he : 0 ≤ E)
    (hp : 0 ≤ p) (hc : c ≤ 2*C) (hd : d ≤ 2*C) (hd₀ : 0 ≤ d) :
    H * H * (160 * P * p * E * (c*d)) ≤ H * H * (640 * P * p * E * C^2) := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _)
  have hcd := mul_le_mul hc hd hd₀ (hd₀.trans hd)
  refine le_trans (mul_le_mul_of_nonneg_left hcd (show 0 ≤ 160 * P * p * E by positivity)) ?_
  exact le_of_eq (by ring)

private abbrev exc {p : ℕ} (a : ZMod p) (s : ℤ) (i j : AmpIndex) : Prop :=
  ampU a s i * (j.2.1 : ZMod p) = ampU a s j * (i.2.1 : ZMod p) ∧
  ampU a s i * ampJ p s j = ampU a s j * ampJ p s i

private def item {p : ℕ} [Fact p.Prime] (P : ℝ) (a : ZMod p) (s : ℤ) (M : ℝ) (A : ℕ)
    (i j : AmpIndex) : ℝ :=
  letI : Fact i.1.val.Prime := ⟨i.1.property⟩
  letI : Fact j.1.val.Prime := ⟨j.1.property⟩
  ampW p M i * ampW p M j * entry p P A (ampX p s i) (ampX p s j) (exc a s i j)

variable {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p} {s : ℤ} {G : ℝ}

private theorem weighted (h : AmpRange p Cs Ls C L M T D) (ha : a ≠ 0) (hs : |s| = 1)
    {P W H E B : ℝ} (hP : (p:ℝ) ≤ P) (hE : 1 + Real.log ((p:ℝ)*(2*C)^2+D) ≤ E)
    (he : 0 ≤ E) (hw : W ≤ H*C) (hH : 0 ≤ H) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (h₁ : 2000*L*T*p*C*(1+Real.log D) ≤ W)
    (h₂ : 2000*L*T*(M+p)*(1+Real.log D) ≤ H)
    (h₃ : 10^8 * L*T * p*C * M * (1+Real.log D) ≤ B)
    (A : ℕ) :
    (∑ i ∈ ampSet Cs Ls T D, ∑ j ∈ ampSet Cs Ls T D, item P a s M A i j) ≤
      (3*C)^2 * (H * H * (640 * P * p * E * C^2)) +
      3*C * (W * H * P * A + 4 * (p:ℝ)^2 * A * B) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp₀ : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hP₀ := hp₀.trans hP
  have hC := h.hC
  let I := fun c : AmpPrime => Ls ×ˢ (bandNZ T ×ˢ jset c.val D)
  let x := fun (c : AmpPrime) (i : ℕ × ℤ × ℤ) => ampX p s ⟨c,i⟩
  let w := fun (c : AmpPrime) (i : ℕ × ℤ × ℤ) => ampW p M ⟨c,i⟩
  have hweight (c : AmpPrime) (i : ℕ × ℤ × ℤ) (_ : i ∈ I c) : 0 ≤ w c i := norm_nonneg _
  have hclass (c : AmpPrime) (hc : c ∈ Cs) (u : ZMod c.val) :
      (∑ i ∈ I c with x c i = u, w c i) ≤ H := (ampW_class h hs hc u).trans h₂
  have hcop (c : AmpPrime) (hc : c ∈ Cs) : p.Coprime c.val :=
    (Nat.coprime_primes Fact.out c.property).mpr (h.p_lt_c hc).ne
  refine collect Cs I (item P a s M A) (by positivity) (by positivity) h.hCp ?_
  intro c hc d hd
  let : Fact c.val.Prime := ⟨c.property⟩
  let : Fact d.val.Prime := ⟨d.property⟩
  have hcp := c.property.pos
  have hdp := d.property.pos
  have hcu := (h.hc c hc).2
  have hdu := (h.hc d hd).2
  by_cases hcd : c = d
  · subst d
    simp only [eq_self, ite_true]
    have hlog : 1 + Real.log ((p:ℝ)*c.val) ≤ E := by
      have hc' := hcu.trans (show 2*C ≤ (2*C)^2 by nlinarith)
      refine le_trans ?_ hE
      gcongr
      exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    refine le_trans ?_ (common_cost hW hH hP₀ he hp₀ (by positivity) hcu hw)
    exact common (hcop c hc) hP hlog he hH (x c) (w c) (hweight c)
      ((ampW_all h hc).trans h₁) (hclass c hc)
      (fun i j => exc a s ⟨c,i⟩ ⟨c,j⟩) A ((amp_diag h ha hs hc).trans h₃)
  · simp only [hcd, ite_false, add_zero]
    have hlog : 1 + Real.log ((p:ℝ)*c.val*d.val) ≤ E := by
      refine le_trans ?_ hE
      gcongr
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_assoc, sq]
      gcongr
    have hxy : c.val.Coprime d.val :=
      (Nat.coprime_primes c.property d.property).mpr (fun heq => hcd (Subtype.ext heq))
    have hx (i) (hi : i ∈ I c) : x c i ≠ 0 :=
      h.ampX_ne hs (i := ⟨c,i⟩) (mem_sigma.mpr ⟨hc,hi⟩)
    refine le_trans ?_ (distinct_cost hP₀ he hp₀ hcu hdu (by positivity))
    exact distinct (hcop c hc) (hcop d hd) hxy hP hlog he hH
      (x c) (x d) (w c) (w d) hx (hweight c) (hweight d) (hclass c hc) (hclass d hd)
      (fun i j => exc a s ⟨c,i⟩ ⟨d,j⟩) A

private theorem cost {p C L M T A G E : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hA : 0 ≤ A) (hG : 1 ≤ G) (he : 1 ≤ E) :
    (3*C)^2 * (2000*L*T*(M+p)*E * (2000*L*T*(M+p)*E) *
        (640 * (G*p*Real.sqrt p) * p * E * C^2)) +
      3*C * (2000*L*T*p*C*E * (2000*L*T*(M+p)*E) * (G*p*Real.sqrt p) * A +
        4 * p^2 * A * (10^8*L*T*p*C*M*E)) ≤
      10^20 * G * E^3 *
        ((p*Real.sqrt p * C * (L*T)^2 * (p*C) * (M+p) +
          p^2 * C * (L*T) * (p*C) * M) * A +
          p^2 * Real.sqrt p * C^4 * (L*T)^2 * (M+p)^2) := by
  let U := p^2 * Real.sqrt p * C^4 * (L*T)^2 * (M+p)^2
  let V := p*Real.sqrt p * C * (L*T)^2 * (p*C) * (M+p) * A
  let Y := p^2 * C * (L*T) * (p*C) * M * A
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  calc
    _ = 23040000000 * G * E^3 * U + 12000000 * G * E^2 * V + 1200000000 * 1 * E^1 * Y := by
      unfold U V Y
      ring
    _ ≤ 10^20 * G * E^3 * U + 10^20 * G * E^3 * V + 10^20 * G * E^3 * Y := by
      gcongr <;> norm_num
    _ = _ := by unfold U V Y; ring

end AmpPair

open AmpPair

theorem amp_gram {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p} {s : ℤ} {G : ℝ}
    (h : AmpRange p Cs Ls C L M T D) (ha : a ≠ 0) (hs : |s| = 1) (hG : 1 ≤ G) (A : ℕ) :
    ampGram G a s M T Cs Ls D A ≤
      10^20 * G * (1 + Real.log ((p:ℝ)*(2*C)^2 + D))^3 *
        (((p:ℝ)*Real.sqrt p * C * (L*T)^2 * (p*C) * (M+p) +
          (p:ℝ)^2 * C * (L*T) * (p*C) * M) * A +
          (p:ℝ)^2 * Real.sqrt p * C^4 * (L*T)^2 * (M+p)^2)
    := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD : (1:ℝ) ≤ D := by exact_mod_cast h.hDp
  have hC := h.hC
  have hL := h.hL
  have hM := h.hM
  have hT := h.hT
  let E := 1 + Real.log ((p:ℝ)*(2*C)^2 + D)
  have hd : (1:ℝ) ≤ 1 + Real.log D := le_add_of_nonneg_right (Real.log_nonneg hD)
  have hde : 1 + Real.log D ≤ E := by
    unfold E
    exact add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hD) (le_add_of_nonneg_left
      (by positivity)))
  have he := hd.trans hde
  have hp' : (p:ℝ) ≤ G * p * Real.sqrt p :=
    le_trans (le_mul_of_one_le_left (by positivity) hG)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hp))
  have hw : 2000*L*T*p*C*E ≤ 2000*L*T*(M+p)*E*C := by
    rw [mul_right_comm _ C E]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  exact le_trans (weighted h ha hs hp' (E := E) le_rfl (by positivity) hw
    (by positivity) (by positivity) (B := 10^8*L*T*p*C*M*E) (by positivity)
    (by gcongr) (by gcongr) (by gcongr) A)
    (cost (A := A) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hG he)

end Dwork.FKM

end

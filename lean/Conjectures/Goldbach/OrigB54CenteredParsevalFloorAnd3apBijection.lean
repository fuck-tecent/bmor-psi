import Mathlib

open Finset
namespace CenterFloor
noncomputable section

def phase (M : ℕ) [NeZero M] (k x : ℕ) : ℂ :=
  ZMod.stdAddChar (-((k : ZMod M) * (x : ZMod M)))

lemma phase_exp (M : ℕ) [NeZero M] (k x : ℕ) : phase M k x =
    Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * x / M)) := by
  have h := ZMod.stdAddChar_coe (N := M) (-((k : ℤ) * x))
  push_cast at h
  unfold phase
  rw [h]
  congr 1
  ring

lemma orth (M : ℕ) [NeZero M] (x y : ℕ) (hx : x < M) (hy : y < M) :
    ∑ k ∈ range M, phase M k x * star (phase M k y) =
      if x = y then (M : ℂ) else 0 := by
  have neg (a : ZMod M) : star (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, Complex.star_def]
    simp
  have e (k : ℕ) : phase M k x * star (phase M k y) =
      ZMod.stdAddChar ((k : ZMod M) * ((y : ZMod M) - (x : ZMod M))) := by
    unfold phase
    rw [neg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e]
  trans ∑ k : ZMod M, ZMod.stdAddChar (k * ((y : ZMod M) - (x : ZMod M)))
  · refine sum_bij (fun k _ => (k : ZMod M)) (fun k _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb he
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
    · exact fun z _ => ⟨z.val, mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  have aux : (y : ZMod M) - (x : ZMod M) = 0 ↔ x = y := by
    rw [sub_eq_zero]
    exact ⟨fun h => (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt hy hx).symm,
      fun h => by rw [h]⟩
  simp only [aux, Nat.cast_ite, Nat.cast_zero]

def ft (M : ℕ) [NeZero M] (A : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ x ∈ A, (f x : ℂ) * phase M k x

lemma parseval (M : ℕ) [NeZero M] (A : Finset ℕ) (ha : ∀ x ∈ A, x < M) (f : ℕ → ℝ) :
    ∑ k ∈ range M, ‖ft M A f k‖^2 = (M : ℝ) * ∑ x ∈ A, (f x)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.star_def, ft, star_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have e (y k : ℕ) :
      (f x : ℂ) * phase M k x * star ((f y : ℂ) * phase M k y) =
        ((f x : ℂ) * f y) * (phase M k x * star (phase M k y)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [e, ← mul_sum]
  have aux (y) (hy : y ∈ A) := orth M x y (ha _ hx) (ha _ hy)
  rw [sum_eq_single_of_mem x hx]
  · rw [aux x hx, ite_eq_left rfl]; ring
  · intro y hy h
    rw [aux y hy, ite_eq_right (Ne.symm h), mul_zero]

def conv (N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ range N, ∑ y ∈ range N, if x+y=n then f x * f y else 0

lemma ftconv (N : ℕ) [NeZero (2*N)] (f : ℕ → ℝ) (k : ℕ) :
    ft (2*N) (range (2*N)) (conv N f) k = (ft (2*N) (range N) f k)^2 := by
  unfold ft conv
  rw [pow_two]
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have hb : x+y ∈ range (2*N) := by simp only [mem_range] at *; omega
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    sum_ite_eq, ite_eq_left hb, Complex.ofReal_mul]
  have he : phase (2*N) k (x+y) = phase (2*N) k x * phase (2*N) k y := by
    unfold phase
    rw [Nat.cast_add, mul_add, neg_add, AddChar.map_add_eq_mul]
  rw [he]
  ring

def quad {R : Type} [AddCommMonoid R] (A : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → R) :=
  ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A, ∑ w ∈ A, F x z y w

section
variable {R : Type} [AddCommMonoid R] {A : Finset ℕ}
variable (F G : ℕ → ℕ → ℕ → ℕ → R)

lemma qcongr (h : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ A, ∀ w ∈ A, F x z y w = G x z y w) :
    quad A F = quad A G :=
  sum_congr rfl fun x hx => sum_congr rfl fun z hz => sum_congr rfl fun y hy =>
    sum_congr rfl (h x hx z hz y hy)

lemma qadd : quad A (fun x z y w => F x z y w + G x z y w) = quad A F + quad A G := by
  simp only [quad, sum_add_distrib]

lemma qlast : quad A F = quad A (fun x z y w => F x z w y) := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma qmid : quad A F = quad A (fun x z y w => F x y z w) := by
  exact sum_congr rfl fun _ _ => sum_comm

lemma qrev : quad A F = quad A (fun x z y w => F y w x z) := by
  unfold quad
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

end

lemma expand {R : Type} [CommSemiring R] (A S : Finset ℕ)
    (P : ℕ → ℕ → R) (f : ℕ → ℕ → ℕ → R) :
    (∑ n ∈ S, ∑ x ∈ A, ∑ z ∈ A, P x z * ((∑ y ∈ A, f n x y) * ∑ w ∈ A, f n z w)) =
      quad A (fun x z y w => P x z * ∑ n ∈ S, f n x y * f n z w) := by
  unfold quad
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma expandSq {R : Type} [CommSemiring R] (A S : Finset ℕ) (f : ℕ → ℕ → ℕ → R) :
    (∑ n ∈ S, (∑ x ∈ A, ∑ y ∈ A, f n x y)^2) =
      quad A (fun x z y w => ∑ n ∈ S, f n x y * f n z w) := by
  have e := expand A S (fun _ _ => 1) f
  simp only [one_mul] at e
  rw [← e]
  refine sum_congr rfl fun n _ => ?_
  rw [pow_two, sum_mul]
  exact sum_congr rfl fun x _ => mul_sum _ _ _

lemma eqSum {R : Type} [CommSemiring R] (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (u v : R) :
    (∑ n ∈ S, (if a=n then u else 0) * (if b=n then v else 0)) =
    if a=b then u*v else 0 := by
  rw [sum_eq_single_of_mem a ha]
  · by_cases h : a=b <;> simp [h, Ne.symm]
  · intro n _ hn; simp [Ne.symm hn]

lemma eqDiff {R : Type} [CommSemiring R] (N x z y w : ℕ) (hy : y < N) (u v : R) :
    (∑ h ∈ Ico 1 N, (if x+h=y then u else 0) * (if z+h=w then v else 0)) =
      if x < y ∧ x+w=z+y then u*v else 0 := by
  by_cases h : x < y
  · rw [sum_eq_single_of_mem (y-x) (mem_Ico.mpr ⟨by omega, by omega⟩)]
    · have he : z+(y-x)=w ↔ x+w=z+y := by omega
      simp [h, Nat.add_sub_of_le h.le, he]
    · intro n _ hn
      rw [ite_eq_right (by omega : x+n ≠ y), zero_mul]
  · rw [ite_eq_right (by tauto : ¬ (x < y ∧ x+w=z+y))]
    apply sum_eq_zero
    intro n hn
    rw [mem_Ico] at hn
    rw [ite_eq_right (by omega : x+n ≠ y), zero_mul]

def lag (N : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ range (N-h), f x * f (x+h)

lemma lag_eq (N : ℕ) (f : ℕ → ℝ) (h : ℕ) :
    lag N f h = ∑ x ∈ range N, ∑ y ∈ range N, if x+h=y then f x * f y else 0 := by
  symm
  simp only [sum_ite_eq, mem_range]
  rw [← sum_filter]
  have e : (range N).filter (fun x => x+h<N) = range (N-h) := by
    ext x; simp; omega
  rw [e]
  rfl

def corr (f : ℕ → ℝ) (x z y w : ℕ) :=
  if x < y ∧ x+w=z+y then (f x * f y) * (f z * f w) else 0

def diag (f : ℕ → ℝ) (x z y w : ℕ) :=
  if x=y ∧ z=w then (f x)^2 * (f z)^2 else 0

lemma corr_id (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (2*N), (conv N f n)^2) =
      (∑ x ∈ range N, (f x)^2)^2 + 2 * ∑ h ∈ Ico 1 N, (lag N f h)^2 := by
  let A := range N
  have d : quad A (diag f) = (∑ x ∈ range N, (f x)^2)^2 := by
    rw [pow_two, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [sum_eq_single_of_mem x hx]
    · simp [diag, A, hz]
    · intro y _ hy; simp [diag, Ne.symm hy]
  have c : (∑ h ∈ Ico 1 N, (lag N f h)^2) = quad A (corr f) := by
    simp_rw [lag_eq]
    rw [expandSq]
    exact qcongr _ _ fun x _ z _ y hy w _ => eqDiff N x z y w (mem_range.mp hy) _ _
  rw [c, ← d, two_mul (quad A (corr f)), ← add_assoc]
  conv_rhs => rhs; rw [qrev]
  rw [← qadd, ← qadd]
  unfold conv
  rw [expandSq, qlast]
  refine qcongr _ _ fun x hx z hz y hy w hw => ?_
  simp only [mem_range] at hx hy hz hw
  rw [eqSum _ _ _ (mem_range.mpr (by omega))]
  unfold diag corr
  split_ifs <;> first | ring1 | (exfalso; omega) | (obtain ⟨rfl, rfl⟩ := (by assumption : x=y ∧ z=w); ring)

def ltI (x z : ℕ) : ℕ := if x < z then 1 else 0

lemma choose_card (A : Finset ℕ) : A.card.choose 2 = ∑ x ∈ A, ∑ z ∈ A, ltI x z := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, ih]
    simp only [sum_insert ha, sum_add_distrib]
    have e : (∑ x ∈ A, ltI a x) + (∑ x ∈ A, ltI x a) = A.card := by
      rw [← sum_add_distrib]
      trans ∑ _ ∈ A, 1
      · refine sum_congr rfl fun x hx => ?_
        have h : a ≠ x := fun h => ha (h.symm ▸ hx)
        unfold ltI
        split_ifs <;> omega
      · simp
    have : ltI a a = 0 := by simp [ltI]
    omega

lemma choose_sum (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ A, f x ≤ 1) :
    (A.sum f).choose 2 = ∑ x ∈ A, ∑ z ∈ A, ltI x z * (f x * f z) := by
  have e : A.sum f = (A.filter fun x => f x = 1).card := by
    rw [← Nat.cast_id ((A.filter fun x => f x = 1).card), ← sum_boole]
    refine sum_congr rfl fun x hx => ?_
    have := hf x hx
    split <;> omega
  rw [e, choose_card]
  simp only [sum_filter, ite_sum_zero]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  have ex : f x = 0 ∨ f x = 1 := by have := hf x hx; omega
  have ez : f z = 0 ∨ f z = 1 := by have := hf z hz; omega
  rcases ex with h|h <;> rcases ez with g|g <;> simp [h, g]

def diffI (h x y : ℕ) : ℕ := if x+h=y then 1 else 0
def sumI (n x y : ℕ) : ℕ := if x+y=n then ltI x y else 0

def sumQuad (x z y w : ℕ) := ltI x z * (if x+w=z+y then ltI x w * ltI z y else 0)
def apQuad (x z y w : ℕ) : ℕ := if z=y ∧ x<z ∧ z<w ∧ x+w=2*z then 1 else 0

lemma combos (N : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a < N) :
    (∑ h ∈ Ico 1 N, (∑ x ∈ A, ∑ y ∈ A, diffI h x y).choose 2) =
      2 * (∑ n ∈ range (2*N), (∑ x ∈ A, ∑ y ∈ A, sumI n x y).choose 2) +
      quad A apQuad := by
  have hd (h x : ℕ) : (∑ y ∈ A, diffI h x y) ≤ 1 := by
    simp only [diffI, sum_ite_eq]; split <;> omega
  have hs (n x : ℕ) : (∑ y ∈ A, sumI n x y) ≤ 1 := by
    by_cases h : n-x ∈ A
    · rw [sum_eq_single_of_mem (n-x) h]
      · unfold sumI ltI; split_ifs <;> omega
      · intro y _ hy; exact ite_eq_right (by omega : x+y ≠ n)
    · have : (∑ y ∈ A, sumI n x y) = 0 := by
        refine sum_eq_zero fun y hy => ite_eq_right ?_
        intro he
        apply h
        rwa [show n-x=y by omega]
      omega
  have hu : (∑ n ∈ range (2*N), (∑ x ∈ A, ∑ y ∈ A, sumI n x y).choose 2) =
      quad A sumQuad := by
    have e (n) := choose_sum A (fun x => ∑ y ∈ A, sumI n x y) (fun x _ => hs n x)
    simp_rw [e]
    rw [expand, qlast]
    refine qcongr _ _ fun x hx z hz y hy w hw => ?_
    have := ha x hx
    have := ha w hw
    unfold sumI sumQuad
    rw [eqSum _ _ _ (mem_range.mpr (by omega))]
  rw [hu, two_mul (quad A sumQuad)]
  conv_rhs => lhs; rhs; rw [qmid]
  rw [← qadd, ← qadd]
  have e (h) := choose_sum A (fun x => ∑ y ∈ A, diffI h x y) (fun x _ => hd h x)
  simp_rw [e]
  rw [expand]
  refine qcongr _ _ fun x hx z hz y hy w hw => ?_
  unfold diffI
  rw [eqDiff N x z y w (ha y hy)]
  unfold sumQuad apQuad ltI
  split_ifs <;> omega

end
end CenterFloor
open CenterFloor

set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.OrigB54CenteredParsevalFloorAnd3apBijection : (letI := Classical.propDecidable;
(∀ (N : ℕ) (f : ℕ → ℝ),
  1 ≤ N → (Finset.range N).sum f = 0 →
  let Q : ℕ → ℝ := fun n =>
    (Finset.range N).sum (fun x => ((Finset.range N).filter (fun y => x + y = n)).sum (fun y => f x * f y))
  let Df : ℕ → ℝ := fun h => (Finset.range (N - h)).sum (fun x => f x * f (x + h))
  let E2 : ℝ := (Finset.range N).sum (fun x => (f x) ^ 2)
  let fhat : ℕ → ℂ := fun k =>
    (Finset.range N).sum (fun x => ((f x : ℝ) : ℂ) *
      Complex.exp (- 2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) * (x : ℂ)) / ((2 * N : ℕ) : ℂ))))
  let SQ2 : ℝ := (Finset.range (2 * N)).sum (fun n => (Q n) ^ 2)
  SQ2 = (1 / ((2 * N : ℕ) : ℝ)) * (Finset.range (2 * N)).sum (fun k => ‖fhat k‖ ^ 4) ∧
  SQ2 = E2 ^ 2 + 2 * (Finset.Ico 1 N).sum (fun h => (Df h) ^ 2) ∧
  (((2 * N : ℕ) : ℝ) / (((2 * N - 1 : ℕ) : ℝ))) * E2 ^ 2 ≤ SQ2) ∧
(∀ (N : ℕ) (A : Finset ℕ),
  1 ≤ N → (∀ a ∈ A, a < N) →
  let DA : ℕ → ℕ := fun h => (A.filter (fun x => x + h ∈ A)).card
  let rlt : ℕ → ℕ := fun n => A.sum (fun x => (A.filter (fun y => x < y ∧ x + y = n)).card)
  let T3 : ℕ := A.sum (fun x => A.sum (fun y => (A.filter (fun z => x < y ∧ y < z ∧ x + z = 2 * y)).card))
  (Finset.Ico 1 N).sum (fun h => Nat.choose (DA h) 2) =
    2 * (Finset.range (2 * N)).sum (fun n => Nat.choose (rlt n) 2) + T3)) := by
  classical
  constructor
  · intro N f hn hf Q D E F T
    let _ : NeZero (2*N) := ⟨by omega⟩
    have eq : Q = conv N f := by
      funext n
      simp only [Q, conv, sum_filter]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x+y=n <;> simp [h]
    have ef : F = ft (2*N) (range N) f := by
      funext k
      simp only [F, ft, phase_exp]
    have ne : (0 : ℝ) < ((2*N : ℕ) : ℝ) := by positivity
    have nm : (0 : ℝ) < ((2*N-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*N-1)
    have p4 : (∑ k ∈ range (2*N), ‖F k‖^4) = ((2*N : ℕ) : ℝ) * T := by
      unfold T
      rw [eq, ef, ← parseval _ _ (fun _ h => mem_range.mp h)]
      refine sum_congr rfl fun k _ => ?_
      rw [ftconv, norm_pow]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [p4]
      field_simp
    · unfold T
      rw [eq]
      exact corr_id N f
    · have p2 : ∑ k ∈ range (2*N), ‖F k‖^2 = ((2*N : ℕ) : ℝ) * E := by
        rw [ef]
        exact parseval _ _ (fun x hx => by rw [mem_range] at hx; omega) _
      have zero : F 0 = 0 := by simp [F, ← Complex.ofReal_sum, hf]
      have h0 : 0 ∈ range (2*N) := mem_range.mpr (by omega)
      have cs := sum_mul_sq_le_sq_mul_sq ((range (2*N)).erase 0)
        (fun k => ‖F k‖^2) (fun _ => (1 : ℝ))
      simp only [mul_one, ← pow_mul, show 2*2 = 4 by rfl, one_pow, sum_const, nsmul_eq_mul,
        card_range, sum_erase_eq_sub h0, zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), sub_zero, p2, p4] at cs
      rw [div_mul_eq_mul_div, div_le_iff₀ nm]
      apply le_of_mul_le_mul_left _ ne
      rw [Nat.cast_sub (by omega : 1 ≤ 2*N), Nat.cast_one]
      linarith only [cs]
  · intro N A _ ha D R T
    have d (h) : D h = ∑ x ∈ A, ∑ y ∈ A, diffI h x y := by
      simp only [diffI, sum_ite_eq, D]
      symm
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp
    letI := Classical.propDecidable
    have r (n) : R n = ∑ x ∈ A, ∑ y ∈ A, sumI n x y := by
      refine sum_congr rfl fun x _ => ?_
      rw [← Nat.cast_id (A.filter _).card, ← sum_boole]
      refine sum_congr rfl fun y _ => ?_
      unfold sumI ltI
      by_cases h : x+y=n <;> by_cases g : x<y <;> simp [h,g]
    have t : T = quad A apQuad := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun z hz => ?_
      rw [sum_eq_single_of_mem z hz]
      · rw [← Nat.cast_id (A.filter _).card, ← sum_boole]
        refine sum_congr rfl fun w _ => ?_
        by_cases h : x<z ∧ z<w ∧ x+w=2*z <;> simp [apQuad, h]
      · intro y _ hy; simp [apQuad, Ne.symm hy]
    simp_rw [d, r, t]
    exact combos N A ha

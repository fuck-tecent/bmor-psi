import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Shear
section
section

namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial

noncomputable section

namespace Shear

variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)

def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)

lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h

def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i

@[simp] lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _

lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rfl

lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add, MvPolynomial.coeff_add_apply,
      MvPolynomial.coeff_add_apply, hp, hq]

end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Eval
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl

@[simp] theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f

section
variable [Algebra R A]

@[simp] theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..

@[simp] theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..

theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..

theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]

end

variable [Fact p.Prime]

@[simp] theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]

@[simp] theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  waeval_zero f

namespace W

@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl

theorem map_map {F G : Type*} [FunLike F R A] [RingHomClass F R A]
    [FunLike G A B] [RingHomClass G A B] (g : G) (f : F) (x : W p s R) :
    map g (map f x) = map ((g : A →+* B).comp (f : R →+* A)) x := rfl

theorem map_injective {F : Type*} [FunLike F R A] [RingHomClass F R A] {f : F}
    (h : Function.Injective f) :
    Function.Injective (map (p := p) (s := s) f) := by
  intro _ _ he
  apply ext
  intro j
  apply h
  rw [← slot_map, ← slot_map, he]

@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl

@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _

@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _

end W

@[simp] theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro ji; simp

@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by apply W.ext; intro ji; simp

@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by apply W.ext; intro ji; simp

theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..

theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]

theorem ringHom_waeval_self (g : R →+* A) (x : σ → W p s R) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g f) :=
  ringHom_waeval g g (fun _ => rfl) x f

theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f

variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]

variable (p) in

theorem algHom_ext_wx [Algebra R A] {g h : WP σ s R →ₐ[R] A}
    (he : ∀ i, W.map g (wx (p := p) i) = W.map h (wx i)) :
    g = h :=
  AlgHom.ext fun f => by rw [algHom_eq_waeval p g, algHom_eq_waeval p h, waeval_congr he]

@[simp] theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := waeval_C ..

theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := waeval_X ..

@[simp] theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    W.map (shift z) (wx i) = W.map C (z i) + wx i := map_waeval_wx ..

@[simp] theorem shift_zero (f : WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]

theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  simp [shift, algHom_waeval]

theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  simp [algHom_shift]

theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f

theorem shift_shift (y z : σ → W p s R) (f : WP σ s R) :
    shift y (shift z f) = shift (z + y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx, Pi.add_apply, map_add, add_assoc, algebraMap_eq]

@[simp] theorem shift_neg_shift (z : σ → W p s R) (f : WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem shift_shift_neg (z : σ → W p s R) (f : WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift, neg_add_cancel, shift_zero]

theorem shift_injective (z : σ → W p s R) : Function.Injective (shift z) :=
  Function.LeftInverse.injective (shift_neg_shift z)

@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f

theorem map_shift (g : R →+* A) (z : σ → W p s R) (f : WP σ s R) :
    map g (shift z f) = shift (fun i => W.map g (z i)) (map g f) := by
  simp [shift, map_waeval]

@[simp] theorem expandW_C (a : W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..

@[simp] theorem expandW_X (i : σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..

theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]

theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]

theorem map_waeval_expandW_self (x : σ → W p s R) (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl

theorem map_map_expandW (g : R →+* A) (f : MvPolynomial σ (W p s R)) :
    W.map (map g) (expandW f) = expandW (map (W.map g) f) := by
  rw [expandW, expandW, map_eval₂Hom, eval₂Hom_map_hom]
  rw [show (W.map (map g)).comp (W.map C) = (W.map C).comp (W.map g)
        from RingHom.ext (map_map_map_C (σ := σ × Fin s) g)]
  simp only [map_map_wx]

@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl

theorem base_expandW [NeZero s] (f : MvPolynomial σ (W p s R)) :
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

end OAI.NumberTheory.ABC.Witt
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Count.Pull
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]

theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

theorem waeval_pull_self (x : Fin 2 → W p s R) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval (c.mulVec x) f :=
  waeval_pull ..

theorem pull_pull (c c' : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    pull c (pull c' f) = pull (c' * c) f := by
  rw [pull, waeval_pull, Matrix.mulVec_mulVec, pull, Matrix.map_mul]
  rfl

@[simp] theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _

theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

@[simp] theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]

theorem map_pull (g : R →+* A) (c : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    map g (pull c f) = pull (c.map (W.map g)) (map g f) := by
  rw [pull, map_waeval, pull]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    map_map_map_C, map_map_wx]

theorem map_powX (g : R →+* A) (e : ℕ) (f : WP (Fin 2) s R) :
    map g (powX p e f) = powX p e (map g f) := by
  rw [powX, map_waeval, powX]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

end OAI.NumberTheory.ABC.Count
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

 def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0

@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl

variable [Fact p.Prime]

section
open WittVector MvPolynomial

private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp

private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this

private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]

private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [ite_eq_right (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]

end

private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro ji; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl

theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl

private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl

theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  apply W.ext; intro ji; simp [slot_sum_single]

@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by apply W.ext; intro ji; simp

theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]

theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]

theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]

variable {m n : ℕ} {x y : W p s R}

 def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))

theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))

theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h

omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)

namespace Starts

theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)

omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)

theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))

theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))

theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))

open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨WittVector.mk p (fun k => (mathEquiv x).out.coeff (k+n)), ?_⟩
    apply W.ext; rintro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]

theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    WittVector.add_coeff_zero]

end Starts

theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))

theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl

omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]

theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)

theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i

theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; rintro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [ite_eq_right (lt_irrefl _)]; exact hx
  | succ i =>
    rw [ite_eq_left (Nat.zero_lt_succ _)]
    simp [hi]

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.WeightsSupport
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

section
variable [AddCommMonoid M]

theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]

theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]

theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]

variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}

theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _

theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _

theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)

theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)

end

theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]

theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]

theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]

theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]

end

open MvPolynomial
variable {σ R S K ι : Type*}

theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  simp [keep, MvPolynomial.coeff, Finsupp.filterAddHom, Finsupp.filter_apply]

@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]

theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2

theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by change MvPolynomial.coeff m (f - keep P f) = 0; rw [MvPolynomial.coeff_sub_apply, coeff_keep, ite_eq_left hm, sub_self])

theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl

@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem

theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg

theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h

theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf

theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)

theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r

theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)

theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1

theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h

theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)

theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.WeightsBasic
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

@[simp] theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg

theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf

theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg

theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c

theorem Deg.C_mul (hf : Deg w d f) (r : R) : Deg w d (C r * f) := OnSupp.C_mul hf r

theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ

theorem Deg.keep (hf : Deg w d f) (P : (σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P

theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h

theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)

theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h

theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

theorem Deg.constantCoeff_eq_zero (hf : Deg w d f) (h : d < 0) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)

theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h

theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)

@[simp] theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg

theorem Low.neg {f : MvPolynomial σ K} (hf : Low w d f) : Low w d (-f) :=
  OnSupp.neg hf

theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg

theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c

theorem Low.C_mul (hf : Low w d f) (r : R) : Low w d (C r * f) := OnSupp.C_mul hf r

theorem Low.map (hf : Low w d f) (φ : R →+* S) : Low w d (map φ f) := OnSupp.map hf φ

theorem Low.keep (hf : Low w d f) (P : (σ →₀ ℕ) → Prop) : Low w d (keep P f) :=
  OnSupp.keep hf P

theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h

theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)

theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h

theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

theorem Low.add_weight (hf : Low w d f) (hg : Low v e f) : Low (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)

theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)

theorem Low.mono_weight (hf : Low w d f) (h : ∀ i, w i ≤ v i) : Low v d f :=
  fun m hm => (hf m hm).trans (weight_mono h m)

@[simp] theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg

theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf

theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg

theorem High.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, High w d (p i)) :
    High w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem High.smul {M : Type*} [SMulZeroClass M R] (hf : High w d f) (c : M) :
    High w d (c • f) := OnSupp.smul hf c

theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r

theorem High.map (hf : High w d f) (φ : R →+* S) : High w d (map φ f) := OnSupp.map hf φ

theorem High.keep (hf : High w d f) (P : (σ →₀ ℕ) → Prop) : High w d (keep P f) :=
  OnSupp.keep hf P

theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h

theorem High.C {r : R} (h : d < 0) : High w d (C r) :=
  High.monomial (by rw [map_zero]; exact h)

theorem High.one (h : d < 0) : High w d (1 : MvPolynomial σ R) := High.C h

theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem High.coeff_eq_zero (hf : High w d f) (h : Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)

theorem High.constantCoeff_eq_zero (hf : High w d f) (h : 0 ≤ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

theorem High.mul (hf : High w d f) (hg : High w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add hm hn

theorem High.add_weight (hf : High w d f) (hg : High v e f) : High (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_lt_add (hf m hm) (hg m hm)

theorem High.scaled (hf : High w d f) {c : ℝ} (hc : 0 < c) :
    High (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)

theorem High.mono_weight (hf : High w d f) (h : ∀ i, w i ≤ v i) : High v d f :=
  fun m hm => (hf m hm).trans_le (weight_mono h m)

@[simp] theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg

theorem Homog.neg {f : MvPolynomial σ K} (hf : Homog w d f) : Homog w d (-f) :=
  OnSupp.neg hf

theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg

theorem Homog.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Homog w d (p i)) :
    Homog w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c

theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (C r * f) := OnSupp.C_mul hf r

theorem Homog.map (hf : Homog w d f) (φ : R →+* S) : Homog w d (map φ f) := OnSupp.map hf φ

theorem Homog.keep (hf : Homog w d f) (P : (σ →₀ ℕ) → Prop) : Homog w d (keep P f) :=
  OnSupp.keep hf P

theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h

theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)

theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h

theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h

theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn

theorem Homog.add_weight (hf : Homog w d f) (hg : Homog v e f) : Homog (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact congrArg₂ (· + ·) (hf m hm) (hg m hm)

theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]

theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem Homog.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Homog w (d i) (p i)) : Homog w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Homog.one rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le

theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge

theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)

theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le

theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)

theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)

theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m

theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn

theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf

theorem High.mul_right (hf : High w d f) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)

theorem High.mul_left (hg : High w d g) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw

theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)

theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw

theorem Deg.sub_weight (hf : Deg w d f) (hg : Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)

theorem Low.sub_weight (hf : Low w d f) (hg : Deg v e f) : Low (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)

theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf

theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl

theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl

theorem deg_one_iff (hd : 0 ≤ d) : Deg 1 d f ↔ (f.totalDegree : ℝ) ≤ d := by
  refine ⟨fun h => ?_, fun h => (Deg.total f).mono h⟩
  rw [← Nat.le_floor_iff hd, ← deg_one_nat_iff]
  intro m hm
  have hm' := h m hm
  rwa [weight_one, Nat.cast_le, Nat.le_floor_iff hd, ← weight_one]

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.WeightsSubst
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}

section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}

private theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _

theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)

theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))

private theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _

theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)

theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))

theorem High.subst_of_coeff
    (hc : ∀ m ∈ f.support, High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f, map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)

theorem High.subst (hf : High w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))

theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))

theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _

end

theorem Deg.eval₂Hom (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (c r)) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']

theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]

theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)

theorem Low.eval₂Hom (hf : Low w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']

theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)

theorem High.eval₂Hom (hf : High w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']

theorem High.aeval [Algebra R S] (hf : High w d f) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)

theorem Homog.eval₂Hom (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (c r)) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']

theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]

theorem Homog.rename (hf : Homog w d f) (hj : ∀ i, v (j i) = w i) :
    Homog v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Homog.C rfl
  · intro i; rw [rename_X]; exact Homog.X (hj i)

end OAI.NumberTheory.ABC.Witt
end
end
end

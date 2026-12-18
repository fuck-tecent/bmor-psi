import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part012

open Finsupp
open MvPolynomial

namespace Port322
section Source052
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
universe v w u a b
variable {p s : ℕ} {σ : Type v} {τ : Type w} {R : Type u} {A : Type a} {B : Type b}
variable [CommRing R] [CommRing A] [CommRing B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  intro _wa
  simp [waeval, W.slot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  let _wa := @W.ringData.{a}
  waeval_zero f
namespace W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_map {F G : Type*} [FunLike F R A] [RingHomClass F R A]
    [FunLike G A B] [RingHomClass G A B] (g : G) (f : F) (x : W p s R) :
    map g (map f x) = map ((g : A →+* B).comp (f : R →+* A)) x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_injective {F : Type*} [FunLike F R A] [RingHomClass F R A] {f : F}
    (h : Function.Injective f) :
    Function.Injective (map (p := p) (s := s) f) := by
  intro _ _ he
  apply ext
  intro j
  apply h
  rw [← slot_map, ← slot_map, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext
  intro j
  simp only [slot_map]
  exact g.commutes _
end W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by
  apply W.ext
  intro j
  rw [W.slot_map, slot_wx, waeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by
  apply W.ext
  intro j
  rw [W.slot_map, slot_wx, slot_wx, map_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by
  apply W.ext
  intro j
  rw [W.slot_map, W.slot_map, W.slot_map, W.slot_map, map_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ringHom_waeval_self (g : R →+* A) (x : σ → W p s R) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g f) :=
  ringHom_waeval g g (fun _ => rfl) x f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_ext_wx [Algebra R A] {g h : WP σ s R →ₐ[R] A}
    (he : ∀ i, W.map g (wx (p := p) i) = W.map h (wx i)) :
    g = h :=
  AlgHom.ext fun f => by rw [algHom_eq_waeval p g, algHom_eq_waeval p h, waeval_congr he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := by simp [shift, waeval_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    let _ws := @W.ringData.{max u v}
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := by
  intro _ws
  simp only [shift, waeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    let _ws := @W.ringData.{max u v}
    W.map (shift z) (wx i) = W.map C (z i) + wx i := by
  intro _ws
  simp only [shift, map_waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_zero (f : WP σ s R) :
    let _wr := @W.ringData.{u}
    shift (p := p) 0 f = f := by
  intro _wr
  let _ws := @W.ringData.{max u v}
  simp [shift, waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  intro _wa
  let _ws := @W.ringData.{max u v}
  simp [shift, algHom_waeval, W.algHom_map_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  intro _wa
  simp [algHom_shift, map_waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    let _wr := @W.ringData.{u}
    waeval x (shift z f) = waeval (z + x) f :=
  let _wr := @W.ringData.{u}
  waeval_shift x z f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_shift (y z : σ → W p s R) (f : WP σ s R) :
    let _wr := @W.ringData.{u}
    shift y (shift z f) = shift (z + y) f := by
  intro _wr
  let _ws := @W.ringData.{max u v}
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx, Pi.add_apply, map_add, add_assoc, algebraMap_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_neg_shift (z : σ → W p s R) (f : WP σ s R) :
    let _wr := @W.ringData.{u}
    shift (-z) (shift z f) = f := by
  intro _wr
  rw [shift_shift, add_neg_cancel, shift_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_shift_neg (z : σ → W p s R) (f : WP σ s R) :
    let _wr := @W.ringData.{u}
    shift z (shift (-z) f) = f := by
  intro _wr
  rw [shift_shift, neg_add_cancel, shift_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_injective (z : σ → W p s R) :
    Function.Injective (shift z) :=
  let _wr := @W.ringData.{u}
  Function.LeftInverse.injective (shift_neg_shift z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  let _wr := @W.ringData.{u}
  simpa [waeval_zero] using waeval_shift_self 0 z f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_shift (g : R →+* A) (z : σ → W p s R) (f : WP σ s R) :
    map g (shift z f) = shift (fun i => W.map g (z i)) (map g f) := by
  let _ws := @W.ringData.{max u v}
  let _wt := @W.ringData.{max a v}
  simp [shift, map_waeval, map_map_map_C, map_map_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expandW_C (a : W p s R) :
    let _wr := @W.ringData.{u}
    let _ws := @W.ringData.{max u v}
    expandW (σ := σ) (C a) = W.map C a :=
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  eval₂Hom_C ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expandW_X (i : σ) :
    let _wr := @W.ringData.{u}
    let _ws := @W.ringData.{max u v}
    expandW (p := p) (s := s) (R := R) (X i) = wx i :=
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  eval₂Hom_X' ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : let _wr := @W.ringData.{u}
         MvPolynomial σ (W p s R)) :
    let _wr := @W.ringData.{u}
    let _wa := @W.ringData.{a}
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  intro _wr _wa
  let _ws := @W.ringData.{max u v}
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : let _wr := @W.ringData.{u}
         MvPolynomial σ (W p s R)) :
    let _wr := @W.ringData.{u}
    let _wa := @W.ringData.{a}
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  intro _wr _wa
  let _ws := @W.ringData.{max u v}
  simp [map_algHom_expandW, map_waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_waeval_expandW_self (x : σ → W p s R) (f : let _wr := @W.ringData.{u}
         MvPolynomial σ (W p s R)) :
    let _wr := @W.ringData.{u}
    W.map (waeval x) (expandW f) = eval x f := by
  intro _wr
  let _ws := @W.ringData.{max u v}
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_map_expandW (g : R →+* A) (f : let _wr := @W.ringData.{u}
         MvPolynomial σ (W p s R)) :
    let _wr := @W.ringData.{u}
    let _wa := @W.ringData.{a}
    W.map (map g) (expandW f) = expandW (map (W.map g) f) := by
  intro _wr _wa
  let _ws := @W.ringData.{max u v}
  let _wt := @W.ringData.{max a v}
  rw [expandW, expandW, map_eval₂Hom, eval₂Hom_map_hom]
  rw [show (W.map (map g)).comp (W.map C) = (W.map C).comp (W.map g)
        from RingHom.ext (map_map_map_C (σ := σ × Fin s) g)]
  simp only [map_map_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_expandW [NeZero s] (f : let _wr := @W.ringData.{u}
         MvPolynomial σ (W p s R)) :
    let _wr := @W.ringData.{u}
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  intro _wr
  let _ws := @W.ringData.{max u v}
  induction f using MvPolynomial.induction_on with
  | C => simp [expandW_C, W.base_map]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha, expandW_X, base_wx]
end OAI.NumberTheory.ABC.Witt
end
end Source052
section Source059
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt.W
universe u
variable {p s : ℕ} {R : Type u} [CommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
variable [Fact p.Prime]
section
open WittVector MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext
  intro j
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro j; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    let _wr := @W.ringData.{u}
    (x + y).slot i = x.slot i + y.slot i := by
  intro _wr
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    let _wr := @W.ringData.{u}
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  intro _wr
  induction t using Finset.induction_on generalizing i with
  | empty => simp [slot_zero]
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [slot_single, ih, hj]
      · simp [slot_single, ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_single (x : W p s R) :
    let _wr := @W.ringData.{u}
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  intro _wr
  apply W.ext; intro j; simp [slot_sum_single]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_zero (i : ℕ) :
    let _wr := @W.ringData.{u}
    single (p := p) (s := s) i (0 : R) = 0 := by
  intro _wr
  apply W.ext; intro j; simp [slot_single, slot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    let _wr := @W.ringData.{u}
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  intro _wr
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    let _wr := @W.ringData.{u}
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  intro _wr
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    let _wr := @W.ringData.{u}
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  intro _wr
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]
variable {m n : ℕ} {x y : W p s R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ideal (n : ℕ) :
    let _wr := @W.ringData.{u}
    Ideal (W p s R) :=
  let _wr := @W.ringData.{u}
  RingHom.ker (trunc (min_le_right n s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_ideal :
    let _wr := @W.ringData.{u}
    x ∈ ideal n ↔ Starts n x := by
  intro _wr
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext
    intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
namespace Starts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero :
    let _wr := @W.ringData.{u}
    Starts n (0 : W p s R) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (Ideal.zero_mem _)
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_zero (hx : Starts n x) (h : s ≤ n) :
    let _wr := @W.ringData.{u}
    x = 0 := by
  intro _wr
  apply W.ext
  intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (hx : Starts n x) (hy : Starts n y) :
    let _wr := @W.ringData.{u}
    Starts n (x + y) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg (hx : Starts n x) :
    let _wr := @W.ringData.{u}
    Starts n (-x) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub (hx : Starts n x) (hy : Starts n y) :
    let _wr := @W.ringData.{u}
    Starts n (x - y) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) :
    let _wr := @W.ringData.{u}
    Starts n (∑ i ∈ t, f i) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_right (hx : Starts n x) (y : W p s R) :
    let _wr := @W.ringData.{u}
    Starts n (x * y) :=
  let _wr := @W.ringData.{u}
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))
open WittVector in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine Exists.intro (WittVector.mk p (fun k => (mathEquiv x).out.coeff (k+n))) ?_
    apply W.ext
    rintro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) :
    let _wr := @W.ringData.{u}
    Starts (m+n) (x*y) := by
  intro _wr
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) :
    let _wr := @W.ringData.{u}
    Starts (k*m) (x^k) := by
  intro _wr
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx
open WittVector in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    let _wr := @W.ringData.{u}
    (x+y).slot i = x.slot i + y.slot i := by
  intro _wr
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    (add_coeff_zero)]
end Starts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_mul [CharP R p] (m n : ℕ) :
    let _wr := @W.ringData.{u}
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  intro _wr
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    let _wr := @W.ringData.{u}
    (x+y).slot i = x.slot i + y.slot i := by
  intro _wr
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext
    intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]
section
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_s_eq_zero [NeZero s] (h : base x = 0) :
    let _wr := @W.ringData.{u}
    x^s = 0 :=
  let _wr := @W.ringData.{u}
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_one_pow :
    let _wr := @W.ringData.{u}
    (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  intro _wr
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl
omit [CharP R p] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply, slot_teich]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isUnit_iff [NeZero s] (x : W p s R) :
    let _wr := @W.ringData.{u}
    IsUnit x ↔ IsUnit (base x) := by
  intro _wr
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp [base_teich])⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    let _wr := @W.ringData.{u}
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  intro _wr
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    let _wr := @W.ringData.{u}
    (p : W p s R) ∣ x ↔ base x = 0 := by
  intro _wr
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext
  rintro ⟨i,hi⟩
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
end Source059
section Source060
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
section
open Finsupp
variable {σ τ M : Type*}
section
variable [AddCommMonoid M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]
end
open MvPolynomial
variable {σ R S K ι : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  simp [keep, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [MvPolynomial.mem_support_iff, coeff_keep, and_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact MvPolynomial.mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, ite_eq_left hm, sub_self])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (MvPolynomial.support_smul h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.NumberTheory.ABC.Witt
end
end
end Source060
section Source061
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.C_mul (hf : Deg w d f) (r : R) : Deg w d (C r * f) := OnSupp.C_mul hf r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.keep (hf : Deg w d f) (P : (σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.constantCoeff_eq_zero (hf : Deg w d f) (h : d < 0) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.neg {f : MvPolynomial σ K} (hf : Low w d f) : Low w d (-f) :=
  OnSupp.neg hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.C_mul (hf : Low w d f) (r : R) : Low w d (C r * f) := OnSupp.C_mul hf r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.map (hf : Low w d f) (φ : R →+* S) : Low w d (map φ f) := OnSupp.map hf φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.keep (hf : Low w d f) (P : (σ →₀ ℕ) → Prop) : Low w d (keep P f) :=
  OnSupp.keep hf P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.add_weight (hf : Low w d f) (hg : Low v e f) : Low (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mono_weight (hf : Low w d f) (h : ∀ i, w i ≤ v i) : Low v d f :=
  fun m hm => (hf m hm).trans (weight_mono h m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, High w d (p i)) :
    High w d (∑ i ∈ s, p i) := OnSupp.sum h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.smul {M : Type*} [SMulZeroClass M R] (hf : High w d f) (c : M) :
    High w d (c • f) := OnSupp.smul hf c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.map (hf : High w d f) (φ : R →+* S) : High w d (map φ f) := OnSupp.map hf φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.keep (hf : High w d f) (P : (σ →₀ ℕ) → Prop) : High w d (keep P f) :=
  OnSupp.keep hf P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.C {r : R} (h : d < 0) : High w d (C r) :=
  High.monomial (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.one (h : d < 0) : High w d (1 : MvPolynomial σ R) := High.C h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.coeff_eq_zero (hf : High w d f) (h : Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.constantCoeff_eq_zero (hf : High w d f) (h : 0 ≤ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mul (hf : High w d f) (hg : High w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.add_weight (hf : High w d f) (hg : High v e f) : High (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_lt_add (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.scaled (hf : High w d f) {c : ℝ} (hc : 0 < c) :
    High (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mono_weight (hf : High w d f) (h : ∀ i, w i ≤ v i) : High v d f :=
  fun m hm => (hf m hm).trans_le (weight_mono h m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.neg {f : MvPolynomial σ K} (hf : Homog w d f) : Homog w d (-f) :=
  OnSupp.neg hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Homog w d (p i)) :
    Homog w d (∑ i ∈ s, p i) := OnSupp.sum h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (C r * f) := OnSupp.C_mul hf r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.map (hf : Homog w d f) (φ : R →+* S) : Homog w d (map φ f) := OnSupp.map hf φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.keep (hf : Homog w d f) (P : (σ →₀ ℕ) → Prop) : Homog w d (keep P f) :=
  OnSupp.keep hf P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.add_weight (hf : Homog w d f) (hg : Homog v e f) : Homog (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact congrArg₂ (· + ·) (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Homog w (d i) (p i)) : Homog w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Homog.one rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mul_right (hf : High w d f) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.mul_left (hg : High w d g) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.sub_weight (hf : Deg w d f) (hg : Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.sub_weight (hf : Low w d f) (hg : Deg v e f) : Low (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deg_one_iff (hd : 0 ≤ d) : Deg 1 d f ↔ (f.totalDegree : ℝ) ≤ d := by
  refine ⟨fun h => ?_, fun h => (Deg.total f).mono h⟩
  rw [← Nat.le_floor_iff hd, ← deg_one_nat_iff]
  intro m hm
  have hm' := h m hm
  rwa [weight_one, Nat.cast_le, Nat.le_floor_iff hd, ← weight_one]
end OAI.NumberTheory.ABC.Witt
end
end
end Source061
end Port322
namespace Port322
section Source053
namespace MvPolynomial
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev coeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=
  AddMonoidAlgebra.coeff p m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end Source053
section Source054
section
noncomputable section
namespace MvPolynomial
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) := {
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp [coeff_zero_apply]
  , add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _) }
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa [coeff_monomial_apply] using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end
end Source054
section Source055
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
open MvPolynomial
variable {σ R : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def addNorm : AddGroupSeminorm (MvPolynomial σ R) := {
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  , add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [coeff, not_not.mp (mt MvPolynomial.mem_support_iff.mpr hd)]
    rw [extSum _ MvPolynomial.support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [coeff, not_not.mp (mt MvPolynomial.mem_support_iff.mpr hd)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply, radiusWeight_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (MvPolynomial.mem_support_iff.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa [radiusWeight_one] using coeff_weight_le_l1 v 1 d p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mvSemi [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end MvPolynomial
namespace MvPolynomial
open MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eq_sum (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  intro _np
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp [radiusWeight_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_monomial (d : σ →₀ ℕ) (a : R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖monomial d a‖ = ‖a‖ := by
  intro _np
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_C (a : R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_X [NormOneClass R] (i : σ) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace MvPolynomial
open MvPolynomial
variable {σ R : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mvNormed [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) := by
  letI := mvSemi (σ := σ) (R := R)
  exact {
    __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
    eq_of_dist_eq_zero := by
      intro p q h
      rw [dist_eq_norm] at h
      apply sub_eq_zero.mp
      ext d
      rw [AddMonoidAlgebra.coeff_zero]
      exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _)) }
variable [SeminormedCommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mvNormOne [NormOneClass R] :
    let _np := mvSemi (σ := σ) (R := R)
    NormOneClass (MvPolynomial σ R) := by
  intro _np
  exact ⟨(norm_C (σ := σ) (1 : R)).trans norm_one⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mvSmul {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    let _np := mvSemi (σ := σ) (R := R)
    IsBoundedSMul S (MvPolynomial σ R) := by
  intro _np
  refine IsBoundedSMul.of_norm_smul_le (α := S) (β := MvPolynomial σ R) fun c p => ?_
  rw [norm_eq_sum_of_support_subset MvPolynomial.support_smul, norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mvAlg {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    let _np := mvSemi (σ := σ) (R := R)
    NormedAlgebra 𝕜 (MvPolynomial σ R) := by
  intro _np
  letI := mvSmul (S := 𝕜) (σ := σ) (R := R)
  exact {
    toAlgebra := (inferInstance : Algebra 𝕜 (MvPolynomial σ R))
    norm_smul_le := fun c p => norm_smul_le c p }
end MvPolynomial
namespace MvPolynomial
open MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [MvPolynomial.mem_support_iff, coeff_rename_mapDomain f hf, ← MvPolynomial.mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff, coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) :
    let _np := mvSemi (σ := σ) (R := R)
    let _nq := mvSemi (σ := σ) (R := S)
    ‖p‖ ≤ ‖q‖ := by
  intro _np _nq
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    let _nq := mvSemi (σ := σ) (R := S)
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    let _nq := mvSemi (σ := σ) (R := S)
    ‖map φ p‖ = ‖p‖ := by
  intro _np _nq
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) :
    let _nt := mvSemi (σ := τ) (R := R)
    let _np := mvSemi (σ := σ) (R := R)
    ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    let _nt := mvSemi (σ := τ) (R := R)
    let _np := mvSemi (σ := σ) (R := R)
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  intro _np
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    let _np := mvSemi (σ := σ) (R := R)
    ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_bind₁_le {x : σ → MvPolynomial τ R} :
    let _nt := mvSemi (σ := τ) (R := R)
    let _np := mvSemi (σ := σ) (R := R)
    ∀ (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R),
    ‖bind₁ x p‖ ≤ ‖p‖ := by
  intro _nt _np hx p
  exact l1_bind₁_le (v := SeminormedRing.toRingSeminorm R)
    (r := 1) (r' := 1) (x := x) hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) :
    let _nt := mvSemi (σ := τ) (R := R)
    let _np := mvSemi (σ := σ) (R := R)
    ∀ (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R),
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  intro _nt _np hx p
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  exact (l1_bind₁_le (v := SeminormedRing.toRingSeminorm R)
    (r := fun _ => b) (r' := 1) (x := x) hx p).trans (l1_const_le _ (r := b) hB p)
end MvPolynomial
end
end
end Source055
section Source056
section
namespace MvPolynomial
open MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (MvPolynomial.support_add h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finsupp_induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize AddMonoidAlgebra.coeff p d = a
  induction d using finsupp_induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finsupp_card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finsupp_card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using finsupp_card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  finsupp_card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end Source056
section Source057
section
noncomputable section
open scoped NNReal
variable {σ τ : Type*}
namespace Finsupp
open Finsupp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
open MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h, coeff_zero_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [MvPolynomial.mem_support_iff]
  change coeff a (sumAlgEquiv R σ τ p) ≠ 0 ↔ ∃ b, coeff (a.sumElim b) p ≠ 0
  simp only [← coeff_coeff_sumAlgEquiv]
  simp [Ne, Erdos322Aux.rootAlias13, coeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply MvPolynomial.mem_support_iff.mpr
      intro hz
      simp [coeff, hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun e => coeff e p ∈ s) d h, fun h _ _ => h _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    let _nb := mvSemi (σ := σ ⊕ τ) (R := R)
    let _nt := mvSemi (σ := τ) (R := R)
    let _nu := mvSemi (σ := σ) (R := MvPolynomial τ R)
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  intro _nb _nt _nu
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    let _nb := mvSemi (σ := σ ⊕ τ) (R := R)
    let _nt := mvSemi (σ := τ) (R := R)
    let _nu := mvSemi (σ := σ) (R := MvPolynomial τ R)
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  intro _nb _nt _nu
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    let _nt := mvSemi (σ := τ) (R := R)
    let _nu := mvSemi (σ := σ) (R := MvPolynomial τ R)
    let _np := mvSemi (σ := σ) (R := R)
    let _nv := mvSemi (σ := τ) (R := MvPolynomial σ R)
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end
end Source057
end Port322


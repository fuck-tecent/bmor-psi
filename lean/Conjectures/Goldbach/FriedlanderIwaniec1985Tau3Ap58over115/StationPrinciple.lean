import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationDefs

/-!
# A finite stationary phase estimate

Compare the bound of D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), Lemma 2, pp. 38–39. Here the shifts act on
units by multiplication. Averaging the shifts first detects critical points.
Squaring the shifted sum then detects the kernel of the mixed differences. The
count of kernel vectors replaces diagonalization and works even at 2.
-/

noncomputable section
namespace Dwork.Tau.Station
open Finset
open scoped ComplexConjugate

variable {q m l n s b : ℕ}

lemma Layer.dm (h : Layer q m l) : m ∣ q := by
  rw [h.eqn, mul_assoc]
  exact Nat.dvd_mul_right _ _

lemma Layer.dl (h : Layer q m l) : l ∣ q := h.dvd.trans h.dm

def red (hs : s ∣ q) (x : Fin n → ZMod q) : Fin n → ZMod s :=
  fun i => ZMod.castHom hs (ZMod s) (x i)

def ured (hs : s ∣ q) (x : Fin n → (ZMod q)ˣ) : Fin n → (ZMod s)ˣ :=
  fun i => Units.map (ZMod.castHom hs (ZMod s)).toMonoidHom (x i)

lemma ured_val (hs : s ∣ q) (x : Fin n → (ZMod q)ˣ) (i : Fin n) :
    (ured hs x i).val = ZMod.castHom hs (ZMod s) (x i).val := rfl

lemma ured_inv (hs : s ∣ q) (x : Fin n → (ZMod q)ˣ) (i j : Fin n) :
    ((ured hs x i * ured hs x j)⁻¹).val =
      ZMod.castHom hs (ZMod s) ((x i * x j)⁻¹).val := by
  let f := Units.map (ZMod.castHom hs (ZMod s)).toMonoidHom
  change ((f (x i) * f (x j))⁻¹).val = (f ((x i * x j)⁻¹)).val
  rw [map_inv, map_mul]

lemma red_trans (hs : s ∣ m) (hm : m ∣ q) (x : Fin n → ZMod q) :
    red hs (red hm x) = red (hs.trans hm) x := by
  funext i
  exact DFunLike.congr_fun (ZMod.castHom_comp hs hm) (x i)

lemma red_zero (hs : s ∣ m) : red hs (0 : Fin n → ZMod m) = 0 :=
  funext fun _ => map_zero (ZMod.castHom hs (ZMod s))

private lemma underlying_inj :
    Function.Injective (fun x : Fin n → (ZMod q)ˣ => fun i => (x i).val) :=
  fun _ _ he => funext fun i => Units.val_injective (congrFun he i)

section Nonzero

variable [NeZero q]

lemma cast_zero_iff (hs : s ∣ q) (he : q = s * b) (z : ZMod q) :
    ZMod.castHom hs (ZMod s) z = 0 ↔ (b : ZMod q) * z = 0 := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos
    (show b ∣ q by rw [he]; exact Nat.dvd_mul_left _ _) (NeZero.pos q)
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff,
    ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left hb).symm.trans
    (by rw [show b * s = q from (Nat.mul_comm b s).trans he.symm])

/-- A reduction map has constant fiber size, also on tuples. -/
private lemma lifts [NeZero s] (hs : s ∣ q) (he : q = s * b)
    (C : Finset (Fin n → ZMod s)) :
    (univ.filter fun z : Fin n → ZMod q => red hs z ∈ C).card = C.card * b ^ n := by
  let f : (Fin n → ZMod q) →+ (Fin n → ZMod s) :=
    { toFun := red hs
      map_zero' := red_zero hs
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  have hf : Function.Surjective f := by
    intro z
    choose x hx using fun i => ZMod.castHom_surjective hs (z i)
    exact ⟨x, funext hx⟩
  have hc (v : Fin n → ZMod s) :
      (univ.filter fun z => f z = v).card = b ^ n := by
    have heq (w : Fin n → ZMod s) :
        (univ.filter fun z => f z = w).card = (univ.filter fun z => f z = v).card :=
      AddMonoidHom.card_fiber_eq_of_mem_range f (hf w) (hf v)
    have ht := sum_card_fiberwise_eq_card_filter univ univ f
    simp only [heq, mem_univ, filter_true, sum_const, card_univ, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ZMod.card] at ht
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos s) n)
      (ht.trans ((congrArg (· ^ n) he).trans (mul_pow _ _ _)))
  change (univ.filter fun z => f z ∈ C).card = _
  rw [← sum_card_fiberwise_eq_card_filter]
  simp only [hc, sum_const, smul_eq_mul]

private lemma lifts_units [NeZero s] (hs : s ∣ q) (he : q = s * b)
    (C : Finset (Fin n → (ZMod s)ˣ)) :
    (univ.filter fun z : Fin n → (ZMod q)ˣ => ured hs z ∈ C).card ≤ C.card * b ^ n := by
  let C' := C.image (fun x i => (x i).val)
  have hh : C'.card = C.card := card_image_of_injective _ underlying_inj
  rw [← hh, ← lifts hs he C']
  refine card_le_card_of_injOn _ ?_ underlying_inj.injOn
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_filter.mp hz).2⟩

variable {V : Type*} [Fintype V] [AddCommGroup V]

private lemma phase_sub (x y : ZMod q) :
    phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add]
  exact congrArg (phase x * ·) (AddChar.map_neg_eq_conj ZMod.stdAddChar y)

private lemma detects (f : V → ZMod q) (a : V) (c : ZMod q)
    (ha : ∀ x, f (x + a) - f x = c)
    (hn : (∑ x, phase (f x)) ≠ 0) : c = 0 := by
  have he : (∑ x, phase (f x)) * phase c = ∑ x, phase (f x) := by
    rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight a) (fun x => phase (f x))]
    refine sum_congr rfl fun x _ => ?_
    rw [← phase_add, ← ha x, add_sub_cancel]
    rfl
  have h1 : phase c = phase (0 : ZMod q) :=
    mul_left_cancel₀ hn (by rw [he, phase_zero, mul_one])
  exact ZMod.injective_stdAddChar h1

private lemma shifted_sq (f : V → ZMod q) :
    ‖∑ u, phase (f u)‖ ^ 2 = ‖∑ z, ∑ u, phase (f (u + z) - f u)‖ := by
  have he : (∑ z, ∑ u, phase (f (u + z) - f u)) =
      (∑ u, phase (f u)) * conj (∑ u, phase (f u)) := by
    rw [sum_comm, map_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp_rw [phase_sub]
    rw [← sum_mul]
    exact congrArg (· * conj (phase (f u)))
      (Equiv.sum_comp (Equiv.addLeft u) (fun v => phase (f v)))
  rw [he, norm_mul, RCLike.norm_conj, sq]

end Nonzero

private lemma norm_over {V : Type*} [Fintype V] (f : V → ℂ) (C : Finset V) (y : ℝ)
    (hy : 0 ≤ y) (hf : ∀ z, f z ≠ 0 → z ∈ C ∧ ‖f z‖ ≤ y) :
    ‖∑ z, f z‖ ≤ (C.card : ℝ) * y := by
  have he : ∑ z ∈ C, f z = ∑ z, f z :=
    sum_subset (subset_univ _) (fun z _ hz => by_contra fun hn => hz (hf z hn).1)
  rw [← he, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  by_cases hz : f z = 0
  · rw [hz, norm_zero]
    exact hy
  · exact (hf z hz).2

section

variable [NeZero q] {h : Layer q m l}
  {F : (Fin n → (ZMod q)ˣ) → ZMod q}
  {G : (Fin n → (ZMod q)ˣ) → Fin n → ZMod q}
  {H : (Fin n → (ZMod q)ˣ) → (Fin n → ZMod q) → Fin n → ZMod q}

private def orbit (h : Layer q m l) (F : (Fin n → (ZMod q)ˣ) → ZMod q)
    (x : Fin n → (ZMod q)ˣ) : ℂ :=
  ∑ u, phase (F (shift h x u))

private theorem Jet.critical (hj : Jet h F G H) {x : Fin n → (ZMod q)ˣ}
    (hn : orbit h F x ≠ 0) : red h.dm (G x) = 0 := by
  funext i
  change ZMod.castHom h.dm (ZMod m) (G x i) = 0
  rw [cast_zero_iff h.dm (h.eqn.trans (mul_assoc m m l)), Nat.cast_mul]
  exact detects (fun u => F (shift h x u)) (Pi.single i (l : ZMod q)) _
    (fun u => hj.first x u i) hn

private theorem Jet.inner_le [NeZero l] (hj : Jet h F G H) (x : Fin n → (ZMod q)ˣ)
    (V : Finset (Fin n → ZMod l))
    (hV : ∀ z, red h.dl (H x z) = 0 → red h.dl z ∈ V) :
    ‖orbit h F x‖ ≤ (m : ℝ)^n * Real.sqrt ((q : ℝ)^n * V.card) := by
  let f := fun u => F (shift h x u)
  let g := fun z => ∑ u, phase (f (u + z) - f u)
  have hbound : ‖∑ z, g z‖ ≤
      ((univ.filter fun z : Fin n → ZMod q => red h.dl z ∈ V).card : ℝ) * (q : ℝ)^n := by
    refine norm_over g _ _ (by positivity) ?_
    intro z hz
    refine ⟨mem_filter.mpr ⟨mem_univ _, hV z ?_⟩, ?_⟩
    · funext i
      change ZMod.castHom h.dl (ZMod l) (H x z i) = 0
      rw [cast_zero_iff h.dl (h.eqn.trans (mul_comm _ _)), Nat.cast_mul, ← pow_two]
      refine detects (fun u => f (u + z) - f u) (Pi.single i 1) _ ?_ hz
      intro u
      dsimp only [f]
      rw [add_right_comm u (Pi.single i 1) z, ← hj.second x u z i]
      abel
    · exact (norm_sum_le _ _).trans_eq (by simp [norm_phase, ZMod.card])
  rw [lifts h.dl (h.eqn.trans (mul_comm _ _)) V] at hbound
  apply le_of_sq_le_sq _ (by positivity)
  change ‖∑ u, phase (f u)‖ ^ 2 ≤ _
  rw [shifted_sq]
  refine hbound.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- Stationary phase on the units, with a bound in terms of critical points and
the size of the kernel of the mixed difference at such a point. -/
theorem Jet.norm_le [NeZero m] [NeZero l] (hj : Jet h F G H)
    (C : Finset (Fin n → (ZMod m)ˣ)) (hG : ∀ x, red h.dm (G x) = 0 → ured h.dm x ∈ C)
    (D : ℕ) (hH : ∀ x, red h.dm (G x) = 0 →
      ∃ V : Finset (Fin n → ZMod l), V.card ≤ D ∧
        ∀ z, red h.dl (H x z) = 0 → red h.dl z ∈ V) :
    ‖∑ x, phase (F x)‖ ≤ (C.card : ℝ) * Real.sqrt ((q : ℝ)^n * D) := by
  have ho : ∑ x, orbit h F x = (q : ℂ)^n * ∑ x, phase (F x) := by
    unfold orbit
    rw [sum_comm]
    calc
      _ = ∑ _u : Fin n → ZMod q, ∑ x, phase (F x) :=
        sum_congr rfl fun u _ => sum_shift h u (fun x => phase (F x))
      _ = _ := by simp [ZMod.card]
  let S := univ.filter fun x : Fin n → (ZMod q)ˣ => ured h.dm x ∈ C
  let y := Real.sqrt ((q : ℝ)^n * D)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hsum : ‖∑ x, orbit h F x‖ ≤ (S.card : ℝ) * ((m : ℝ)^n * y) := by
    refine norm_over _ _ _ (by positivity) ?_
    intro x hx
    have hc := hj.critical hx
    obtain ⟨V, hV, he⟩ := hH x hc
    refine ⟨mem_filter.mpr ⟨mem_univ _, hG x hc⟩, (hj.inner_le x V he).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hV) (by positivity))) (by positivity)
  have hS : (S.card : ℝ) ≤ (C.card : ℝ) * ((m : ℝ) * l)^n := by
    exact_mod_cast lifts_units h.dm (h.eqn.trans (mul_assoc m m l)) C
  rw [ho, norm_mul, norm_pow, Complex.norm_natCast] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ)^n by have := NeZero.pos q; positivity)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_)
  have he : (q : ℝ) = (m : ℝ) * m * l := by exact_mod_cast h.eqn
  change _ = (q : ℝ)^n * ((C.card : ℝ) * y)
  rw [he, mul_pow, mul_pow, mul_pow]
  ring

end
end Dwork.Tau.Station

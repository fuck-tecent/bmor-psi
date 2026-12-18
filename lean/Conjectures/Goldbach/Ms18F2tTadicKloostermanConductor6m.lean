import Mathlib

open PowerSeries Finset
namespace TadicSix
noncomputable section
variable {F : Type} [Field F] {n : ℕ}

def pol (c : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

def s (c : Fin n → F) : F⟦X⟧ := ↑(pol c)

lemma digit (c : Fin n → F) (i : ℕ) :
    coeff i (s c) = if h : i < n then c ⟨i,h⟩ else 0 := by
  rw [s, Polynomial.coeff_coe, pol, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [sum_eq_single (⟨i,h⟩ : Fin n)]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun e => hj (Fin.ext e.symm))
    · simp
  next h =>
    exact sum_eq_zero fun j _ => ite_eq_right (by have := j.isLt; omega)

lemma matchD (c : Fin n → F) (i : ℕ) (hi : i < n) :
    coeff i (s c) = c ⟨i,hi⟩ := by rw [digit, dite_eq_left hi]

def invD (c : Fin n → F) (j : Fin n) := coeff j.val (s c)⁻¹

lemma condition (hn : 0 < n) (c d : Fin n → F) :
    (∀ j : Fin n, (pol c * pol d).coeff j.val = if j.val = 0 then 1 else 0) ↔
    constantCoeff (s c) ≠ 0 ∧ invD c = d := by
  simp only [← Polynomial.coeff_coe, Polynomial.coe_mul, ← PowerSeries.coeff_one]
  change (∀ j : Fin n, coeff j.val (s c * s d) = coeff j.val 1) ↔ _
  constructor
  · intro h
    have hc : constantCoeff (s c) ≠ 0 := by
      have e := h ⟨0,hn⟩
      change coeff 0 _ = coeff 0 _ at e
      rw [coeff_zero_eq_constantCoeff, map_mul, map_one] at e
      exact left_ne_zero_of_mul_eq_one e
    refine ⟨hc, ?_⟩
    have hd : X ^ n ∣ s c * s d - 1 := X_pow_dvd_iff.mpr fun i hi => by
      rw [map_sub, sub_eq_zero]; exact h ⟨i,hi⟩
    have he : X ^ n ∣ s d - (s c)⁻¹ := by
      have e := dvd_mul_of_dvd_right hd (s c)⁻¹
      rwa [mul_sub, ← mul_assoc, PowerSeries.inv_mul_cancel _ hc, one_mul, mul_one] at e
    funext j
    have e := X_pow_dvd_iff.mp he j.val j.isLt
    rw [map_sub, sub_eq_zero, matchD _ _ j.isLt] at e
    exact e.symm
  · rintro ⟨hc,rfl⟩ j
    have hd : X ^ n ∣ s (invD c) - (s c)⁻¹ := X_pow_dvd_iff.mpr fun i hi => by
      rw [map_sub, matchD _ _ hi, sub_eq_zero]; rfl
    have e := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd (s c)) j.val j.isLt
    rwa [mul_sub, PowerSeries.mul_inv_cancel _ hc, map_sub, sub_eq_zero] at e

variable [CharP F 2]
local instance psChar : CharP F⟦X⟧ 2 := charP_of_injective_ringHom PowerSeries.C_injective 2

lemma oddSq (x : F⟦X⟧) (N : ℕ) (ho : ¬ 2 ∣ N) : coeff N (x ^ 2) = 0 := by
  rw [sq, coeff_mul]
  apply sum_involution (fun p _ => p.swap)
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (coeff p.2 x), CharTwo.add_self_eq_zero]
  · intro p hp _ he
    have := mem_antidiagonal.mp hp
    have e : p.2 = p.1 := congrArg Prod.fst he
    omega
  · intros; rfl
  · intro p hp
    exact HasAntidiagonal.mem_antidiagonal.mpr ((add_comm _ _).trans (HasAntidiagonal.mem_antidiagonal.mp hp))

def phase (N : ℕ) (x : F⟦X⟧) := coeff N (x + x⁻¹)

lemma phaseForm (N : ℕ) (x : F⟦X⟧) (hx : constantCoeff x ≠ 0) :
    phase N x = coeff N ((x + 1)^2 * x⁻¹) := by
  rw [CharTwo.add_sq, one_pow, add_mul, one_mul, sq, mul_assoc,
    PowerSeries.mul_inv_cancel _ hx, mul_one]; rfl

lemma invNear {k : ℕ} {x : F⟦X⟧} (hx : constantCoeff x ≠ 0)
    (hd : X ^ k ∣ x + 1) : X ^ k ∣ x⁻¹ - 1 := by
  have e := dvd_mul_of_dvd_right hd x⁻¹
  rwa [mul_add, PowerSeries.inv_mul_cancel _ hx, mul_one, add_comm,
    ← CharTwo.sub_eq_add] at e

lemma lastPhase {k N : ℕ} (ho : ¬ 2 ∣ N) (hl : N < 3*k)
    (x : F⟦X⟧) (hx : constantCoeff x ≠ 0) (hd : X ^ k ∣ x + 1) :
    phase N x = 0 := by
  have e := mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (invNear hx hd)
  rw [← pow_mul, ← pow_add] at e
  have h := X_pow_dvd_iff.mp e N (by omega)
  rw [mul_sub, mul_one, map_sub, oddSq _ _ ho, sub_zero] at h
  rwa [phaseForm _ _ hx]

lemma changePhase {k N l : ℕ} (ho : ¬ 2 ∣ N) (hl : N = l + 2*k)
    (hb : N < 2*l + k) (hp : k < l) (x : F⟦X⟧)
    (hx : constantCoeff x ≠ 0) (hd : X ^ k ∣ x + 1) (t : F) :
    phase N (x + X^l * C t) = phase N x +
      (coeff k (x+1))^2 * (constantCoeff x)⁻¹ ^ 2 * t := by
  let h := (X : F⟦X⟧)^l * C t
  have h0 : constantCoeff h = 0 := by
    simp [h, zero_pow (show l ≠ 0 by omega)]
  have hc : constantCoeff (x+h) = constantCoeff x := by rw [map_add,h0,add_zero]
  have he : X ^ k ∣ x+h+1 := by
    rw [add_right_comm]
    exact dvd_add hd (dvd_mul_of_dvd_left (pow_dvd_pow _ hp.le) _)
  have hz : coeff N (h^2 * (x+h)⁻¹) = 0 := by
    have e := mul_dvd_mul (pow_dvd_pow_of_dvd (show X^l ∣ h from dvd_mul_right _ _) 2)
      (invNear (hc.trans_ne hx) he)
    rw [← pow_mul, ← pow_add] at e
    have a := X_pow_dvd_iff.mp e N (by omega)
    rwa [mul_sub, mul_one, map_sub, oddSq _ _ ho, sub_zero] at a
  have hi : (x+h)⁻¹ = x⁻¹ + h*x⁻¹*(x+h)⁻¹ := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one (hc.trans_ne hx)).mpr
    rw [add_mul, mul_assoc (h*x⁻¹), PowerSeries.inv_mul_cancel _ (hc.trans_ne hx),
      mul_one, mul_add, PowerSeries.inv_mul_cancel _ hx, mul_comm x⁻¹ h,
      CharTwo.add_cancel_right]
  change phase N (x+h) = _
  rw [phaseForm _ _ (hc.trans_ne hx), add_right_comm x h 1, CharTwo.add_sq, add_mul, map_add, hz, add_zero, hi, mul_add, map_add, phaseForm _ _ hx]
  congr 1
  obtain ⟨u,hu'⟩ := hd
  rw [hu']
  have ha : (X^k * u)^2 * (h*x⁻¹*(x+h)⁻¹) =
      X^N * (u^2 * x⁻¹ * (x+h)⁻¹ * C t) := by
    rw [hl, pow_add, pow_mul]; dsimp [h]; ring
  rw [ha, coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [le_refl, ite_true, tsub_self, coeff_zero_eq_constantCoeff, map_mul,
    map_pow, constantCoeff_inv, hc, constantCoeff_C]
  ring

def shift (c : Fin n → F) (l : ℕ) (t : F) (i : Fin n) :=
  c i + if i.val = l then t else 0

omit [CharP F 2] in
lemma shiftS (c : Fin n → F) {l : ℕ} (hl : l < n) (t : F) :
    s (shift c l t) = s c + X^l * C t := by
  ext i
  rw [map_add, digit, digit, mul_comm _ (C t), coeff_C_mul_X_pow]
  by_cases e : i < n
  · simp [e, shift]
  · simp [e, show i ≠ l by omega]

def amp (k : ℕ) (x : F⟦X⟧) : F :=
  (coeff k (x+1))^2 * (constantCoeff x)⁻¹ ^ 2

omit [CharP F 2] in
lemma low {l k : ℕ} (hp : k < l) (x : F⟦X⟧) (t : F) :
    constantCoeff (x + X^l * C t) = constantCoeff x ∧
    (X^k ∣ x + X^l * C t + 1 ↔ X^k ∣ x + 1) ∧
    amp k (x + X^l * C t) = amp k x := by
  have e : constantCoeff (x + X^l * C t) = constantCoeff x := by
    simp [zero_pow (show l ≠ 0 by omega)]
  refine ⟨e, ?_, ?_⟩
  · rw [add_right_comm, dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hp.le) _)]
  · unfold amp
    rw [e, add_right_comm, map_add, X_pow_dvd_iff.mp
      (show X^l ∣ X^l * C t from dvd_mul_right _ _) _ hp, add_zero]

variable [Fintype F] [Algebra (ZMod 2) F]

def sign (a : F) : ℤ := if Algebra.trace (ZMod 2) F a = 0 then 1 else -1

omit [CharP F 2] [Fintype F] in
lemma flipSign (a b : F) (hb : Algebra.trace (ZMod 2) F b ≠ 0) :
    sign (a+b) = -sign a := by
  unfold sign
  rw [map_add]
  exact (show ∀ x y : ZMod 2, y ≠ 0 →
    (if x+y = 0 then (1 : ℤ) else -1) = -(if x = 0 then 1 else -1) by decide) _ _ hb

omit [CharP F 2] in
lemma traceChoice : ∃ f : F → F, ∀ a : F, a ≠ 0 →
    Algebra.trace (ZMod 2) F (a * f a) ≠ 0 := by
  classical
  have h : ∀ a : F, ∃ b : F, a ≠ 0 → Algebra.trace (ZMod 2) F (a*b) ≠ 0 := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun hn => (hn ha).elim⟩
    have ht := (traceForm_nondegenerate (ZMod 2) F).1 a
    simp_rw [Algebra.traceForm_apply] at ht
    by_contra! hf
    exact ha (ht fun b => (hf b).2)
  choose f hf using h
  exact ⟨f,hf⟩

def ok (k : ℕ) (c : Fin n → F) := constantCoeff (s c) ≠ 0 ∧ X^k ∣ s c + 1

omit [CharP F 2] [Fintype F] [Algebra (ZMod 2) F] in
lemma nextOk {k : ℕ} (c : Fin n → F) :
    ok (k+1) c ↔ ok k c ∧ amp k (s c) = 0 := by
  unfold ok amp
  rw [X_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨h, fun i hi => e i (by omega)⟩, by simp [e k (by omega)]⟩
  · rintro ⟨⟨h,e⟩,a⟩
    refine ⟨h, fun i hi => ?_⟩
    by_cases hi' : i < k
    · exact e i hi'
    have : i = k := by omega
    subst i
    simpa [h] using a

open Classical

def pool (F : Type) [Field F] [Fintype F] (n k : ℕ) :=
  univ.filter (fun c : Fin n → F => ok k c)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma memPool (k : ℕ) (c : Fin n → F) : c ∈ pool F n k ↔ ok k c := by simp [pool]

lemma cancelLayer {N k l : ℕ} (ho : ¬ 2 ∣ N) (hl : N = l + 2*k)
    (hb : N < 2*l + k) (hp : k < l) (hn : N < n) :
    (∑ c ∈ pool F n k with amp k (s c) ≠ 0, sign (phase N (s c))) = 0 := by
  obtain ⟨f,hf⟩ := traceChoice (F := F)
  let A := fun c : Fin n → F => amp k (s c)
  let g := fun c : Fin n → F => shift c l (f (A c))
  let B := (pool F n k).filter (fun c => A c ≠ 0)
  let w := fun c : Fin n → F => sign (phase N (s c))
  have hln : l < n := by omega
  have ha (c : Fin n → F) : A (g c) = A c := by
    unfold A g
    rw [shiftS _ hln]
    exact (low hp _ _).2.2
  have hg (c : Fin n → F) (hc : c ∈ B) : g c ∈ B := by
    simp only [B, mem_filter, memPool, ok] at hc ⊢
    rw [ha]
    unfold g
    rw [shiftS _ hln, (low hp _ _).1, (low hp _ _).2.1]
    exact hc
  have hi (c : Fin n → F) : g (g c) = c := by
    change shift (g c) l (f (A (g c))) = c
    rw [ha]
    funext i
    exact CharTwo.add_cancel_right _ _
  have hw (c : Fin n → F) (hc : c ∈ B) : w (g c) = - w c := by
    simp only [B, mem_filter, memPool, ok] at hc
    unfold w g
    rw [shiftS _ hln, changePhase ho hl hb hp _ hc.1.1 hc.1.2]
    exact flipSign _ _ (hf (A c) hc.2)
  change ∑ c ∈ B, w c = 0
  have he : ∑ c ∈ B, w c = -∑ c ∈ B, w c := by
    rw [← sum_neg_distrib]
    exact sum_bij' (fun c _ => g c) (fun c _ => g c) hg hg
      (fun c _ => hi c) (fun c _ => hi c) (fun c hc => by simp [hw c hc])
  omega

lemma descend (m k : ℕ) (hk : k ≤ 2*m) :
    (∑ c ∈ pool F (6*m) 0, sign (phase (6*m-1) (s c))) =
    ∑ c ∈ pool F (6*m) k, sign (phase (6*m-1) (s c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (by omega)]
    have H : pool F (6*m) (k+1) =
        (pool F (6*m) k).filter (fun c => amp k (s c) = 0) := by
      ext c
      simp [pool, nextOk]
    rw [H, ← sum_filter_add_sum_filter_not (pool F (6*m) k)
      (fun c => amp k (s c) = 0)]
    have e := cancelLayer (F := F) (n := 6*m) (N := 6*m-1) (k := k)
      (l := 6*m-1-2*k) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact (congrArg (_ + ·) e).trans (add_zero _)

omit [Algebra (ZMod 2) F] in
lemma tailCond {k : ℕ} (hk : 0 < k) (hn : k ≤ n) (c : Fin n → F) :
    c ∈ pool F n k ↔ ∀ i : Fin n, i.val < k → c i = coeff i.val (1 : F⟦X⟧) := by
  rw [memPool, ok, X_pow_dvd_iff]
  constructor
  · intro h i hi
    have e := h.2 i.val hi
    rw [map_add, matchD _ _ i.isLt, CharTwo.add_eq_zero] at e
    exact e
  · intro h
    constructor
    · have e := h ⟨0,by omega⟩ hk
      rw [← coeff_zero_eq_constantCoeff, matchD _ _ (show 0 < n by omega), e]
      simp
    · intro i hi
      rw [map_add, matchD _ _ (show i < n by omega), CharTwo.add_eq_zero]
      exact h _ hi

lemma count (m : ℕ) (hm : 1 ≤ m) :
    (∑ c ∈ pool F (6*m) (2*m), sign (phase (6*m-1) (s c))) =
      (Fintype.card F : ℤ) ^ (4*m) := by
  let dropD (c : Fin (6*m) → F) (j : Fin (4*m)) := c ⟨j.val+2*m,by omega⟩
  let fillD (d : Fin (4*m) → F) (i : Fin (6*m)) :=
    if h : i.val < 2*m then coeff i.val (1 : F⟦X⟧) else d ⟨i.val-2*m,by omega⟩
  have H := tailCond (F := F) (k := 2*m) (n := 6*m) (by omega) (by omega)
  calc
    _ = ∑ _d : Fin (4*m) → F, (1 : ℤ) := by
      refine sum_bij' (fun c _ => dropD c) (fun d _ => fillD d)
        (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
      · intro d _
        exact (H _).mpr fun i hi => by simp [fillD, hi]
      · intro c hc
        funext i
        dsimp [fillD, dropD]
        split
        next hi => exact ((H c).mp hc i hi).symm
        next hi => congr 1; exact Fin.ext (by simp; omega)
      · intro d _
        funext j
        simp [dropD, fillD]
      · intro c hc
        have h := (memPool _ _).mp hc
        rw [lastPhase (by omega) (by omega) _ h.1 h.2]
        simp [sign]
    _ = _ := by simp

omit [CharP F 2] in
lemma inner (hn : 0 < n) (c : Fin n → F) :
    (∑ d : Fin n → F,
      if (∀ j : Fin n, (pol c * pol d).coeff j.val = if j.val = 0 then 1 else 0)
      then sign ((pol c + pol d).coeff (n-1)) else 0) =
      if ok 0 c then sign (phase (n-1) (s c)) else 0 := by
  simp_rw [condition hn]
  by_cases hx : constantCoeff (s c) = 0
  · simp [ok,hx]
  · simp only [hx, ne_eq, not_false_eq_true, true_and, Fintype.sum_ite_eq]
    have he : ok 0 c := ⟨hx, by simp⟩
    rw [ite_eq_left he, Polynomial.coeff_add, phase, map_add,
      show (pol (invD c)).coeff (n-1) = coeff (n-1) (s c)⁻¹ from
        (Polynomial.coeff_coe _ _).symm.trans (matchD (invD c) _ (by omega))]
    rw [s, Polynomial.coeff_coe]

end
end TadicSix
open TadicSix

theorem Conjectures.Goldbach.Ms18F2tTadicKloostermanConductor6m : (∀ (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq 2] [Algebra (ZMod 2) Fq],
  ∀ (m : ℕ), 1 ≤ m →
  letI := Classical.propDecidable;
  let n : ℕ := 6 * m
  let P : (Fin n → Fq) → Polynomial Fq :=
    fun c => ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let psi : Fq → ℤ := fun x => if Algebra.trace (ZMod 2) Fq x = 0 then 1 else -1
  (∑ c : Fin n → Fq, ∑ d : Fin n → Fq,
      if (∀ j : Fin n, (P c * P d).coeff (j : ℕ) = if (j : ℕ) = 0 then 1 else 0)
      then psi ((P c + P d).coeff (n - 1)) else 0)
    = (Fintype.card Fq : ℤ) ^ (4 * m)) := by

  intro F _ _ _ _ m hm
  classical
  dsimp only
  have result : (∑ c : Fin (6*m) → F, ∑ d : Fin (6*m) → F,
    if (∀ j : Fin (6*m), (pol c * pol d).coeff j.val = if j.val = 0 then 1 else 0)
    then sign ((pol c + pol d).coeff (6*m-1)) else 0) = (Fintype.card F : ℤ) ^ (4*m) := by
    simp_rw [inner (show 0 < 6*m by omega)]
    rw [← Finset.sum_filter]
    exact (descend m (2*m) le_rfl).trans (count m hm)
  convert result using 1
  unfold sign pol
  congr!

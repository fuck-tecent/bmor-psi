import Mathlib
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm





















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section




def eZMod {q : ℕ} [NeZero q] (x : ZMod q) : ℂ :=
  ZMod.stdAddChar x

lemma eZMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    eZMod (x + y) = eZMod x * eZMod y :=
  AddChar.map_add_eq_mul _ _ _

@[simp] lemma eZMod_zero {q : ℕ} [NeZero q] :
    eZMod (0 : ZMod q) = 1 := by
  simp [eZMod]

lemma eZMod_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    eZMod (-x) = (eZMod x)⁻¹ :=
  AddChar.map_neg_eq_inv _ _

@[simp] lemma norm_eZMod {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖eZMod x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

lemma conj_eZMod {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (eZMod x) = eZMod (-x) :=
  (AddChar.map_neg_eq_conj _ _).symm

lemma eZMod_eq_exp {q : ℕ} [NeZero q] (x : ZMod q) :
    eZMod x =
      Complex.exp ((((2 * Real.pi * ((x.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  unfold eZMod
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  ring

lemma eZMod_orthog {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ t : ZMod q, eZMod (x * t)) = if x = 0 then (q : ℂ) else 0 := by
  simp_rw [eZMod, mul_comm x]
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split <;> simp

lemma eZMod_orthog' {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ t : ZMod q, eZMod (t * x)) = if x = 0 then (q : ℂ) else 0 := by
  simpa only [mul_comm x] using eZMod_orthog x

lemma eZMod_reduce_left {m n : ℕ} [NeZero m] [NeZero n] (x : ZMod (m * n)) :
    eZMod ((n : ZMod (m * n)) * x) =
      eZMod (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod (m * n)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  unfold eZMod
  rw [map_natCast, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma eZMod_reduce_right {m n : ℕ} [NeZero m] [NeZero n] (x : ZMod (m * n)) :
    eZMod ((m : ZMod (m * n)) * x) =
      eZMod (ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod (m * n)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  unfold eZMod
  rw [map_natCast, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp


def invModL {m n : ℕ} (h : Nat.Coprime m n) : (ZMod m)ˣ :=
  (ZMod.unitOfCoprime n h.symm)⁻¹


def invModR {m n : ℕ} (h : Nat.Coprime m n) : (ZMod n)ˣ :=
  (ZMod.unitOfCoprime m h)⁻¹

lemma invModL_mul {m n : ℕ} (h : Nat.Coprime m n) :
    ((invModL h : (ZMod m)ˣ) : ZMod m) * (n : ZMod m) = 1 := by
  unfold invModL
  have hn : ((ZMod.unitOfCoprime n h.symm : (ZMod m)ˣ) : ZMod m) = (n : ZMod m) :=
    ZMod.coe_unitOfCoprime n h.symm
  rw [← hn, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma invModR_mul {m n : ℕ} (h : Nat.Coprime m n) :
    ((invModR h : (ZMod n)ˣ) : ZMod n) * (m : ZMod n) = 1 := by
  unfold invModR
  have hm : ((ZMod.unitOfCoprime m h : (ZMod n)ˣ) : ZMod n) = (m : ZMod n) :=
    ZMod.coe_unitOfCoprime m h
  rw [← hm, ← Units.val_mul, inv_mul_cancel, Units.val_one]


theorem eZMod_crt {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (z : ZMod (m * n)) :
    eZMod z =
      eZMod (((invModL h : (ZMod m)ˣ) : ZMod m) *
        ZMod.castHom (dvd_mul_right m n) (ZMod m) z) *
      eZMod (((invModR h : (ZMod n)ˣ) : ZMod n) *
        ZMod.castHom (dvd_mul_left n m) (ZMod n) z) := by
  obtain ⟨u, v, huv⟩ := h.isCoprime
  have he (k : ℕ) : (u : ZMod k) * (m : ZMod k) + (v : ZMod k) * (n : ZMod k) = 1 := by
    have := congrArg (Int.cast (R := ZMod k)) huv
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
  have hvL : (v : ZMod m) = ((invModL h : (ZMod m)ˣ) : ZMod m) := by
    have hm0 : (u : ZMod m) * (m : ZMod m) = 0 := by simp
    have hvn : (v : ZMod m) * (n : ZMod m) = 1 := by simpa [hm0] using he m
    calc
      (v : ZMod m) = (v : ZMod m) * ((n : ZMod m) * ((invModL h : (ZMod m)ˣ) : ZMod m)) := by
        rw [mul_comm (n : ZMod m), invModL_mul h, mul_one]
      _ = ((v : ZMod m) * (n : ZMod m)) * ((invModL h : (ZMod m)ˣ) : ZMod m) := by ring
      _ = ((invModL h : (ZMod m)ˣ) : ZMod m) := by rw [hvn, one_mul]
  have huR : (u : ZMod n) = ((invModR h : (ZMod n)ˣ) : ZMod n) := by
    have hn0 : (v : ZMod n) * (n : ZMod n) = 0 := by simp
    have hum : (u : ZMod n) * (m : ZMod n) = 1 := by simpa [hn0] using he n
    calc
      (u : ZMod n) = (u : ZMod n) * ((m : ZMod n) * ((invModR h : (ZMod n)ˣ) : ZMod n)) := by
        rw [mul_comm (m : ZMod n), invModR_mul h, mul_one]
      _ = ((u : ZMod n) * (m : ZMod n)) * ((invModR h : (ZMod n)ˣ) : ZMod n) := by ring
      _ = ((invModR h : (ZMod n)ˣ) : ZMod n) := by rw [hum, one_mul]
  have hz : z = (n : ZMod (m * n)) * ((v : ZMod (m * n)) * z) +
      (m : ZMod (m * n)) * ((u : ZMod (m * n)) * z) := by
    calc
      z = 1 * z := (one_mul z).symm
      _ = ((u : ZMod (m * n)) * (m : ZMod (m * n)) +
           (v : ZMod (m * n)) * (n : ZMod (m * n))) * z := by rw [he (m * n)]
      _ = _ := by ring
  conv_lhs => rw [hz]
  rw [eZMod_add, eZMod_reduce_left, eZMod_reduce_right, map_mul, map_mul,
    map_intCast, map_intCast, hvL, huR]


def crtUnits {m n : ℕ} (h : Nat.Coprime m n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

lemma crtUnits_fst_val {m n : ℕ} (h : Nat.Coprime m n) (x : (ZMod (m * n))ˣ) :
    ((crtUnits h x).1 : ZMod m) = ZMod.castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [crtUnits, MulEquiv.prodUnits, Units.mapEquiv, ZMod.chineseRemainder]

lemma crtUnits_snd_val {m n : ℕ} (h : Nat.Coprime m n) (x : (ZMod (m * n))ˣ) :
    ((crtUnits h x).2 : ZMod n) = ZMod.castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [crtUnits, MulEquiv.prodUnits, Units.mapEquiv, ZMod.chineseRemainder]

lemma sum_crtUnits {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (f : (ZMod m)ˣ → ℂ) (g : (ZMod n)ˣ → ℂ) :
    (∑ x : (ZMod (m * n))ˣ, f (crtUnits h x).1 * g (crtUnits h x).2) =
      (∑ x : (ZMod m)ˣ, f x) * (∑ y : (ZMod n)ˣ, g y) := by
  refine (Equiv.sum_comp (crtUnits h).toEquiv (fun z => f z.1 * g z.2)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]




def Ksum {q : ℕ} [NeZero q] (r s t : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
    eZMod (r * (x : ZMod q) + s * (y : ZMod q) + t * (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q))


def K3sum {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  Ksum 1 1 a


def Kl3 {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * K3sum a


def Fsum {q : ℕ} [NeZero q] (h₁ h₂ h₃ a : ZMod q) : ℂ :=
  if IsUnit a then Ksum h₁ h₂ (h₃ * a) else 0


def ramanujanSum {q : ℕ} [NeZero q] (t : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, eZMod (t * (x : ZMod q))

lemma Ksum_scale_units {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) (r s t : ZMod q) :
    Ksum (r * (u : ZMod q)) (s * (v : ZMod q)) t =
      Ksum r s (t * ((u * v : (ZMod q)ˣ) : ZMod q)) := by
  unfold Ksum
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun y => ?_
  change eZMod (r * (u : ZMod q) * (x : ZMod q) + s * (v : ZMod q) * (y : ZMod q) +
      t * (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q)) =
    eZMod (r * ((u * x : (ZMod q)ˣ) : ZMod q) + s * ((v * y : (ZMod q)ˣ) : ZMod q) +
      t * ((u * v : (ZMod q)ˣ) : ZMod q) * ((((u * x) * (v * y))⁻¹ : (ZMod q)ˣ) : ZMod q))
  congr 1
  have hinv : ((u * v : (ZMod q)ˣ) : ZMod q) * ((((u * x) * (v * y))⁻¹ : (ZMod q)ˣ) : ZMod q) =
      (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [← Units.val_mul]
    congr 1
    rw [show (u * x) * (v * y) = (u * v) * (x * y) by ac_rfl, mul_inv_rev, ← mul_assoc,
      mul_comm (u * v), mul_assoc, mul_inv_cancel, mul_one]
  rw [mul_assoc t, hinv, Units.val_mul, Units.val_mul]
  ring

lemma Ksum_swap {q : ℕ} [NeZero q] (r s t : ZMod q) :
    Ksum r s t = Ksum s r t := by
  unfold Ksum
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm y x, add_comm (r * (y : ZMod q))]

lemma Ksum_swap_last {q : ℕ} [NeZero q] (r s t : ZMod q) :
    Ksum r s t = Ksum r t s := by
  unfold Ksum
  refine sum_congr rfl fun x _ => ?_
  let e : Equiv.Perm (ZMod q)ˣ := (Equiv.mulLeft x).trans (Equiv.inv _)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  change eZMod (r * (x : ZMod q) + s * (y : ZMod q) + t * (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q)) =
    eZMod (r * (x : ZMod q) + t * (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q) +
      s * (((x * (x * y)⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [show (x * (x * y)⁻¹)⁻¹ = y by simp, add_right_comm]

lemma Ksum_zero_last {q : ℕ} [NeZero q] (r s : ZMod q) :
    Ksum r s 0 = ramanujanSum r * ramanujanSum s := by
  simp only [Ksum, ramanujanSum, zero_mul, add_zero, eZMod_add, ← mul_sum, ← sum_mul]


theorem Fsum_eq_triple_units {q : ℕ} [NeZero q] (h₁ h₂ h₃ a : ZMod q) :
    Fsum h₁ h₂ h₃ a =
      ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ, ∑ b₃ : (ZMod q)ˣ,
        if ((b₁ * b₂ * b₃ : (ZMod q)ˣ) : ZMod q) = a then
          eZMod (h₁ * (b₁ : ZMod q) + h₂ * (b₂ : ZMod q) + h₃ * (b₃ : ZMod q))
        else 0 := by
  unfold Fsum
  split_ifs with ha
  · obtain ⟨u, rfl⟩ := ha
    unfold Ksum
    refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
    let w : (ZMod q)ˣ := u * (b₁ * b₂)⁻¹
    have hw : ∀ b₃ : (ZMod q)ˣ,
        (((b₁ * b₂ * b₃ : (ZMod q)ˣ) : ZMod q) = (u : ZMod q)) ↔ b₃ = w := by
      intro b₃
      rw [Units.val_inj]
      constructor
      · intro h
        calc
          b₃ = (b₁ * b₂)⁻¹ * (b₁ * b₂ * b₃) := by group
          _ = (b₁ * b₂)⁻¹ * u := by rw [h]
          _ = w := by simp [w, mul_comm]
      · intro h
        rw [h]
        simp only [w]
        rw [mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
    simp_rw [hw]
    rw [sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    congr 1
    simp only [w, Units.val_mul]
    ring
  · symm
    refine sum_eq_zero fun b₁ _ => sum_eq_zero fun b₂ _ => sum_eq_zero fun b₃ _ => ?_
    have hne : ((b₁ * b₂ * b₃ : (ZMod q)ˣ) : ZMod q) ≠ a := fun h => ha (h ▸ (b₁ * b₂ * b₃).isUnit)
    simp only [hne, ↓reduceIte]

lemma Ksum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (r s t : ZMod (m * n)) :
    Ksum r s t =
      Ksum (((invModL h : (ZMod m)ˣ) : ZMod m) * ZMod.castHom (dvd_mul_right m n) (ZMod m) r)
           (((invModL h : (ZMod m)ˣ) : ZMod m) * ZMod.castHom (dvd_mul_right m n) (ZMod m) s)
           (((invModL h : (ZMod m)ˣ) : ZMod m) * ZMod.castHom (dvd_mul_right m n) (ZMod m) t) *
      Ksum (((invModR h : (ZMod n)ˣ) : ZMod n) * ZMod.castHom (dvd_mul_left n m) (ZMod n) r)
           (((invModR h : (ZMod n)ˣ) : ZMod n) * ZMod.castHom (dvd_mul_left n m) (ZMod n) s)
           (((invModR h : (ZMod n)ˣ) : ZMod n) * ZMod.castHom (dvd_mul_left n m) (ZMod n) t) := by
  unfold Ksum
  rw [← sum_crtUnits h]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_crtUnits h]
  refine sum_congr rfl fun y _ => ?_
  rw [eZMod_crt h]
  have hinvL : ZMod.castHom (dvd_mul_right m n) (ZMod m) (((x * y)⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n)) =
      ((((crtUnits h x).1 * (crtUnits h y).1)⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [← crtUnits_fst_val h (x * y)⁻¹, map_inv, map_mul, Prod.fst_inv, Prod.fst_mul]
  have hinvR : ZMod.castHom (dvd_mul_left n m) (ZMod n) (((x * y)⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n)) =
      ((((crtUnits h x).2 * (crtUnits h y).2)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [← crtUnits_snd_val h (x * y)⁻¹, map_inv, map_mul, Prod.snd_inv, Prod.snd_mul]
  simp only [map_add, map_mul, crtUnits_fst_val, crtUnits_snd_val, hinvL, hinvR, mul_add, ← mul_assoc]


theorem Fsum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (h₁ h₂ h₃ a : ZMod (m * n)) :
    Fsum h₁ h₂ h₃ a =
      Fsum (ZMod.castHom (dvd_mul_right m n) (ZMod m) h₁)
           (ZMod.castHom (dvd_mul_right m n) (ZMod m) h₂)
           (ZMod.castHom (dvd_mul_right m n) (ZMod m) h₃)
           (ZMod.castHom (dvd_mul_right m n) (ZMod m) a * ((invModL h : (ZMod m)ˣ) : ZMod m) ^ 3) *
      Fsum (ZMod.castHom (dvd_mul_left n m) (ZMod n) h₁)
           (ZMod.castHom (dvd_mul_left n m) (ZMod n) h₂)
           (ZMod.castHom (dvd_mul_left n m) (ZMod n) h₃)
           (ZMod.castHom (dvd_mul_left n m) (ZMod n) a * ((invModR h : (ZMod n)ˣ) : ZMod n) ^ 3) := by
  have hu : IsUnit a ↔
      IsUnit (ZMod.castHom (dvd_mul_right m n) (ZMod m) a) ∧
      IsUnit (ZMod.castHom (dvd_mul_left n m) (ZMod n) a) := by
    let e := ZMod.chineseRemainder h
    constructor
    · intro ha
      exact ⟨ha.map _, ha.map _⟩
    · rintro ⟨ha₁, ha₂⟩
      have h1 : (e a).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) a := by
        simp [e, ZMod.chineseRemainder]
      have h2 : (e a).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) a := by
        simp [e, ZMod.chineseRemainder]
      have hp : IsUnit (e a) := by
        rw [Prod.isUnit_iff, h1, h2]
        exact ⟨ha₁, ha₂⟩
      simpa [e.symm_apply_apply] using hp.map e.symm.toRingHom
  have huL : IsUnit (ZMod.castHom (dvd_mul_right m n) (ZMod m) a *
      ((invModL h : (ZMod m)ˣ) : ZMod m) ^ 3) ↔
      IsUnit (ZMod.castHom (dvd_mul_right m n) (ZMod m) a) :=
    ⟨fun h' => (IsUnit.mul_iff.mp h').1, fun h' => h'.mul ((invModL h).isUnit.pow 3)⟩
  have huR : IsUnit (ZMod.castHom (dvd_mul_left n m) (ZMod n) a *
      ((invModR h : (ZMod n)ˣ) : ZMod n) ^ 3) ↔
      IsUnit (ZMod.castHom (dvd_mul_left n m) (ZMod n) a) :=
    ⟨fun h' => (IsUnit.mul_iff.mp h').1, fun h' => h'.mul ((invModR h).isUnit.pow 3)⟩
  by_cases ha : IsUnit a
  · obtain ⟨ha₁, ha₂⟩ := hu.mp ha
    simp only [Fsum, ha, huL.mpr ha₁, huR.mpr ha₂, ↓reduceIte]
    rw [Ksum_crt h]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [mul_comm (((invModL h : (ZMod m)ˣ) : ZMod m)) (ZMod.castHom _ _ h₁),
        mul_comm (((invModL h : (ZMod m)ˣ) : ZMod m)) (ZMod.castHom _ _ h₂),
        Ksum_scale_units (invModL h) (invModL h)]
      congr 1
      simp only [map_mul, Units.val_mul]
      ring
    · rw [mul_comm (((invModR h : (ZMod n)ˣ) : ZMod n)) (ZMod.castHom _ _ h₁),
        mul_comm (((invModR h : (ZMod n)ˣ) : ZMod n)) (ZMod.castHom _ _ h₂),
        Ksum_scale_units (invModR h) (invModR h)]
      congr 1
      simp only [map_mul, Units.val_mul]
      ring
  · simp only [Fsum, ha, ↓reduceIte]
    have hnot : ¬ (IsUnit (ZMod.castHom (dvd_mul_right m n) (ZMod m) a) ∧
        IsUnit (ZMod.castHom (dvd_mul_left n m) (ZMod n) a)) := mt hu.mpr ha
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp only [mt huL.mp h1, ↓reduceIte, zero_mul]
    · simp only [mt huR.mp h2, ↓reduceIte, mul_zero]


theorem K3sum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (a : ZMod (m * n)) :
    K3sum a =
      K3sum (ZMod.castHom (dvd_mul_right m n) (ZMod m) a * ((invModL h : (ZMod m)ˣ) : ZMod m) ^ 3) *
      K3sum (ZMod.castHom (dvd_mul_left n m) (ZMod n) a * ((invModR h : (ZMod n)ˣ) : ZMod n) ^ 3) := by
  unfold K3sum
  rw [Ksum_crt h, map_one, map_one, mul_one, mul_one]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [show ((invModL h : (ZMod m)ˣ) : ZMod m) = 1 * ((invModL h : (ZMod m)ˣ) : ZMod m) by ring,
      Ksum_scale_units (invModL h) (invModL h)]
    congr 1
    simp only [Units.val_mul]
    ring
  · rw [show ((invModR h : (ZMod n)ˣ) : ZMod n) = 1 * ((invModR h : (ZMod n)ˣ) : ZMod n) by ring,
      Ksum_scale_units (invModR h) (invModR h)]
    congr 1
    simp only [Units.val_mul]
    ring


theorem Kl3_crt {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (a : ZMod (m * n)) :
    Kl3 a =
      Kl3 (ZMod.castHom (dvd_mul_right m n) (ZMod m) a * ((invModL h : (ZMod m)ˣ) : ZMod m) ^ 3) *
      Kl3 (ZMod.castHom (dvd_mul_left n m) (ZMod n) a * ((invModR h : (ZMod n)ˣ) : ZMod n) ^ 3) := by
  unfold Kl3
  rw [K3sum_crt h, Nat.cast_mul, mul_inv]
  ring


theorem Fsum_scale {q : ℕ} [NeZero q] (b : (ZMod q)ˣ) (h₁ h₂ h₃ a : ZMod q) :
    Fsum h₁ h₂ h₃ a =
      Fsum ((b : ZMod q) * h₁) ((b : ZMod q) * h₂) ((b : ZMod q) * h₃)
        (a * ((b⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 3) := by
  have hu : IsUnit (a * ((b⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 3) ↔ IsUnit a :=
    ⟨fun h' => (IsUnit.mul_iff.mp h').1, fun h' => h'.mul (b⁻¹.isUnit.pow 3)⟩
  by_cases ha : IsUnit a
  · simp only [Fsum, ha, hu.mpr ha, ↓reduceIte]
    rw [mul_comm (b : ZMod q) h₁, mul_comm (b : ZMod q) h₂, Ksum_scale_units b b]
    congr 1
    have hb : ((b : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      h₃ * a = h₃ * a * ((b : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 3 := by
        rw [hb, one_pow, mul_one]
      _ = ((b : ZMod q) * h₃ * (a * ((b⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 3)) *
          ((b * b : (ZMod q)ˣ) : ZMod q) := by
        simp only [Units.val_mul]
        ring
  · simp only [Fsum, ha, mt hu.mp ha, ↓reduceIte]


theorem Fsum_of_not_isUnit {q : ℕ} [NeZero q] {h₁ h₂ h₃ a : ZMod q} (ha : ¬ IsUnit a) :
    Fsum h₁ h₂ h₃ a = 0 := by
  simp [Fsum, ha]

lemma Fsum_zero_args {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Fsum 0 0 0 a = (q.totient : ℂ) ^ 2 := by
  simp only [Fsum, ha, ↓reduceIte, Ksum, zero_mul, add_zero, eZMod_zero, sum_const,
    card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one, sq]


theorem Fsum_mul_factor_coprime {d q' : ℕ} [NeZero d] [NeZero q'] (h : Nat.Coprime d q')
    (h₁ h₂ h₃ a : ZMod (d * q')) (ha : IsUnit a) :
    Fsum ((d : ZMod (d * q')) * h₁) ((d : ZMod (d * q')) * h₂) ((d : ZMod (d * q')) * h₃) a =
      (d.totient : ℂ) ^ 2 *
        Fsum (ZMod.castHom (dvd_mul_left q' d) (ZMod q') h₁)
             (ZMod.castHom (dvd_mul_left q' d) (ZMod q') h₂)
             (ZMod.castHom (dvd_mul_left q' d) (ZMod q') h₃)
             (ZMod.castHom (dvd_mul_left q' d) (ZMod q') a) := by
  rw [Fsum_crt h]
  have hzL (x : ZMod (d * q')) :
      ZMod.castHom (dvd_mul_right d q') (ZMod d) ((d : ZMod (d * q')) * x) = 0 := by
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [hzL h₁, hzL h₂, hzL h₃]
  have haL : IsUnit (ZMod.castHom (dvd_mul_right d q') (ZMod d) a *
      ((invModL h : (ZMod d)ˣ) : ZMod d) ^ 3) :=
    (ha.map _).mul ((invModL h).isUnit.pow 3)
  rw [Fsum_zero_args haL]
  congr 1
  simp only [map_mul, map_natCast]
  have hunit : ((ZMod.unitOfCoprime d h : (ZMod q')ˣ) : ZMod q') = (d : ZMod q') :=
    ZMod.coe_unitOfCoprime d h
  have hinv : ((ZMod.unitOfCoprime d h)⁻¹ : (ZMod q')ˣ) = invModR h := rfl
  symm
  rw [Fsum_scale (ZMod.unitOfCoprime d h), hunit, hinv]


theorem Fsum_units_eq_Kl3 {q : ℕ} [NeZero q] {h₁ h₂ h₃ a : ZMod q}
    (ha : IsUnit a) (h1 : IsUnit h₁) (h2 : IsUnit h₂) (h3 : IsUnit h₃) :
    Fsum h₁ h₂ h₃ a = (q : ℂ) * Kl3 (a * h₁ * h₂ * h₃) := by
  obtain ⟨u1, rfl⟩ := h1
  obtain ⟨u2, rfl⟩ := h2
  obtain ⟨u3, rfl⟩ := h3
  simp only [Fsum, ha, ↓reduceIte, Kl3, mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne q : (q : ℂ) ≠ 0),
    K3sum]
  rw [show (u1 : ZMod q) = 1 * (u1 : ZMod q) by ring,
      show (u2 : ZMod q) = 1 * (u2 : ZMod q) by ring,
      Ksum_scale_units u1 u2]
  congr 1
  simp only [Units.val_mul]
  ring

lemma ramanujanSum_prime {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ramanujanSum t = if t = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  have hsplit : ramanujanSum t + eZMod (t * 0) =
      ∑ x : ZMod p, eZMod (t * x) := by
    have h1 : ramanujanSum t =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0), eZMod (t * x) := by
      unfold ramanujanSum
      refine sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p))
        (fun x _ => mem_filter.mpr ⟨mem_univ _, x.ne_zero⟩)
        (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
      intro x hx
      exact ⟨Units.mk0 x (mem_filter.mp hx).2, mem_univ _, rfl⟩
    rw [h1, sum_filter]
    have h0 : (∑ x : ZMod p, if x = 0 then eZMod (t * x) else 0) = eZMod (t * 0) := by
      rw [sum_ite_eq']
      simp only [mem_univ, ↓reduceIte]
    rw [← h0, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0 <;> simp [hx]
  rw [mul_zero, eZMod_zero, eZMod_orthog] at hsplit
  split_ifs with ht
  · subst ht
    simp only [↓reduceIte] at hsplit
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    rw [Nat.cast_sub hp, Nat.cast_one]
    linear_combination hsplit
  · simp only [ht, ↓reduceIte] at hsplit
    linear_combination hsplit


def Hprime (p : ℕ) (b₁ b₂ b₃ : Bool) : ℂ :=
  match b₁, b₂, b₃ with
  | true, true, true => (((p - 1 : ℕ) : ℂ) ^ 2)
  | true, true, false => -((p - 1 : ℕ) : ℂ)
  | true, false, true => -((p - 1 : ℕ) : ℂ)
  | false, true, true => -((p - 1 : ℕ) : ℂ)
  | true, false, false => 1
  | false, true, false => 1
  | false, false, true => 1
  | false, false, false => 0

lemma Fsum_prime_of_zero {p : ℕ} [Fact p.Prime] {h₁ h₂ h₃ a : ZMod p}
    (ha : IsUnit a) (h0 : h₁ = 0 ∨ h₂ = 0 ∨ h₃ = 0) :
    Fsum h₁ h₂ h₃ a = Hprime p (decide (h₁ = 0)) (decide (h₂ = 0)) (decide (h₃ = 0)) := by
  have eval_pair (u v : ZMod p) :
      ramanujanSum u * ramanujanSum v =
        Hprime p true (decide (u = 0)) (decide (v = 0)) := by
    rw [ramanujanSum_prime, ramanujanSum_prime]
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, Hprime, sq]
  have h3a : decide (h₃ * a = 0) = decide (h₃ = 0) := by
    obtain ⟨u, rfl⟩ := ha
    have hiff : h₃ * (u : ZMod p) = 0 ↔ h₃ = 0 :=
      ⟨fun h => by
         have h1 := congrArg (· * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) h
         simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1
         exact h1,
       fun h => by rw [h, zero_mul]⟩
    exact decide_eq_decide.mpr hiff
  simp only [Fsum, ha, ↓reduceIte]
  rcases h0 with rfl | rfl | rfl
  · rw [Ksum_swap, Ksum_swap_last, Ksum_zero_last, eval_pair, h3a]
    simp only [decide_true]
  · rw [Ksum_swap_last, Ksum_zero_last, eval_pair, h3a]
    simp only [decide_true]
    cases decide (h₁ = 0) <;> cases decide (h₃ = 0) <;> rfl
  · rw [zero_mul, Ksum_zero_last, eval_pair]
    simp only [decide_true]
    cases decide (h₁ = 0) <;> cases decide (h₂ = 0) <;> rfl

lemma norm_Hprime_le {p : ℕ} (hp : 1 ≤ p) (b₁ b₂ b₃ : Bool) :
    ‖Hprime p b₁ b₂ b₃‖ ≤
      ((if b₁ then (p : ℝ) else 1) * (if b₂ then (p : ℝ) else 1) *
        (if b₃ then (p : ℝ) else 1)) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
  have hpm1_nonneg : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [Hprime, Bool.false_eq_true, ↓reduceIte]
  · rw [norm_zero]; positivity
  · rw [norm_one, one_mul, one_mul, div_self hp0.ne']
  · rw [norm_one, one_mul, mul_one, div_self hp0.ne']
  · rw [norm_neg, Complex.norm_natCast, one_mul, mul_div_cancel_right₀ _ hp0.ne']
    exact hpm1
  · rw [norm_one, mul_one, mul_one, div_self hp0.ne']
  · rw [norm_neg, Complex.norm_natCast, mul_one, mul_div_cancel_right₀ _ hp0.ne']
    exact hpm1
  · rw [norm_neg, Complex.norm_natCast, mul_one, mul_div_cancel_right₀ _ hp0.ne']
    exact hpm1
  · rw [norm_pow, Complex.norm_natCast, mul_div_cancel_right₀ _ hp0.ne', sq]
    exact mul_le_mul hpm1 hpm1 hpm1_nonneg hp0.le


def Hsqfree (e₁ e₂ e₃ d₁ : ℕ) : ℂ :=
  ∏ p ∈ d₁.primeFactors, Hprime p (decide (p ∣ e₁)) (decide (p ∣ e₂)) (decide (p ∣ e₃))

private lemma isUnit_intCast_of_coprime {m : ℕ} [NeZero m] {a : ℤ}
    (ha : Nat.Coprime a.natAbs m) : IsUnit (a : ZMod m) := by
  have hu : IsUnit (a.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime a.natAbs m).mpr ha
  rcases Int.natAbs_eq a with h | h
  · have hcast : (a : ZMod m) = (a.natAbs : ZMod m) := by
      conv_lhs => rw [h]
      simp
    exact hcast ▸ hu
  · have hcast : (a : ZMod m) = -(a.natAbs : ZMod m) := by
      conv_lhs => rw [h]
      simp
    exact hcast ▸ hu.neg

private lemma not_isUnit_of_prime {p : ℕ} (hp : p.Prime) : ¬ IsUnit p :=
  mt Nat.isUnit_iff.mp hp.ne_one



private lemma nat_sqfree_induction {P : ∀ (n : ℕ), [NeZero n] → Squarefree n → Prop}
    (hone : P 1 squarefree_one)
    (hprime : ∀ (p : ℕ) [Fact p.Prime], P p (Nat.prime_iff.mp Fact.out).irreducible.squarefree)
    (hmul : ∀ (m n : ℕ) [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
      (hm : Squarefree m) (hn : Squarefree n), P m hm → P n hn →
        P (m * n) ((Nat.squarefree_mul hcop).mpr ⟨hm, hn⟩)) :
    ∀ (n : ℕ) [NeZero n] (hsq : Squarefree n), P n hsq := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; exact absurd rfl h0.out
  | one => intro _ _; exact hone
  | prime_pow p k hp hk =>
    intro hne hsq
    have hk1 : k = 1 := by
      by_contra hne1
      have hp2 : p * p ∣ p ^ k := by rw [← sq]; exact pow_dvd_pow p (by omega)
      exact not_isUnit_of_prime hp (hsq p hp2)
    subst hk1
    generalize hq : p ^ 1 = q at hne hsq ⊢
    rw [pow_one] at hq
    subst hq
    have : Fact p.Prime := ⟨hp⟩
    exact hprime p
  | coprime m n hm hn hcop ihm ihn =>
    intro _ hsq
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    exact hmul m n hcop hsq.of_mul_left hsq.of_mul_right
      (ihm hsq.of_mul_left) (ihn hsq.of_mul_right)



theorem Fsum_sqfree_eq_Hsqfree {d₁ : ℕ} [NeZero d₁] (hsq : Squarefree d₁)
    (h₁ h₂ h₃ a : ℤ) (ha : Nat.Coprime a.natAbs d₁)
    (hdiv : (d₁ : ℤ) ∣ h₁ * h₂ * h₃) :
    Fsum (h₁ : ZMod d₁) (h₂ : ZMod d₁) (h₃ : ZMod d₁) (a : ZMod d₁) =
      Hsqfree (Int.gcd h₁ d₁) (Int.gcd h₂ d₁) (Int.gcd h₃ d₁) d₁ := by
  revert a ha hdiv
  refine nat_sqfree_induction
    (P := fun d _ _ => ∀ (a : ℤ), Nat.Coprime a.natAbs d → (d : ℤ) ∣ h₁ * h₂ * h₃ →
      Fsum (h₁ : ZMod d) (h₂ : ZMod d) (h₃ : ZMod d) (a : ZMod d) =
        Hsqfree (Int.gcd h₁ d) (Int.gcd h₂ d) (Int.gcd h₃ d) d)
    ?_ ?_ ?_ d₁ hsq
  · intro a _ _
    have h1 : Fsum (h₁ : ZMod 1) (h₂ : ZMod 1) (h₃ : ZMod 1) (a : ZMod 1) = 1 := by
      have ha1 : IsUnit (a : ZMod 1) := Subsingleton.elim (a : ZMod 1) 1 ▸ isUnit_one
      simp only [Fsum, ha1, ↓reduceIte, Ksum]
      have hcard : Fintype.card (ZMod 1)ˣ = 1 := by simp
      have : Unique (ZMod 1)ˣ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard |>.some
      simp [Subsingleton.elim _ (0 : ZMod 1)]
    simpa [Hsqfree] using h1
  · intro p _ a ha hdiv
    have hp : p.Prime := Fact.out
    have haU : IsUnit (a : ZMod p) := isUnit_intCast_of_coprime ha
    have h0 : (h₁ : ZMod p) = 0 ∨ (h₂ : ZMod p) = 0 ∨ (h₃ : ZMod p) = 0 := by
      have hz : ((h₁ * h₂ * h₃ : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
      push_cast at hz
      rcases mul_eq_zero.mp hz with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rw [Fsum_prime_of_zero haU h0, Hsqfree, hp.primeFactors, prod_singleton]
    have hdvd_iff (h : ℤ) : (h : ZMod p) = 0 ↔ p ∣ Int.gcd h p := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      exact ⟨fun h' => Nat.dvd_gcd h' dvd_rfl, fun h' => h'.trans (Nat.gcd_dvd_left _ _)⟩
    simp only [hdvd_iff]
  · intro m n _ _ hcop _ _ ihm ihn a ha hdiv
    have ham : Nat.Coprime a.natAbs m := ha.coprime_dvd_right (dvd_mul_right m n)
    have han : Nat.Coprime a.natAbs n := ha.coprime_dvd_right (dvd_mul_left n m)
    have hdivm : (m : ℤ) ∣ h₁ * h₂ * h₃ :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right m n)).trans hdiv
    have hdivn : (n : ℤ) ∣ h₁ * h₂ * h₃ :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left n m)).trans hdiv
    rw [Fsum_crt hcop]
    simp only [map_intCast]
    let aL : ℤ := (((a : ZMod m) * ((invModL hcop : (ZMod m)ˣ) : ZMod m) ^ 3).val : ℕ)
    let aR : ℤ := (((a : ZMod n) * ((invModR hcop : (ZMod n)ˣ) : ZMod n) ^ 3).val : ℕ)
    have haL_eq : (aL : ZMod m) = (a : ZMod m) * ((invModL hcop : (ZMod m)ˣ) : ZMod m) ^ 3 := by
      simp [aL]
    have haR_eq : (aR : ZMod n) = (a : ZMod n) * ((invModR hcop : (ZMod n)ˣ) : ZMod n) ^ 3 := by
      simp [aR]
    have haL_cop : Nat.Coprime aL.natAbs m := by
      have hu : IsUnit (aL : ZMod m) :=
        haL_eq ▸ (isUnit_intCast_of_coprime ham).mul ((invModL hcop).isUnit.pow 3)
      have hcast : (aL : ZMod m) = (aL.natAbs : ZMod m) := by
        simp only [aL, Int.natAbs_natCast, Int.cast_natCast]
      rw [hcast, ZMod.isUnit_iff_coprime] at hu
      exact hu
    have haR_cop : Nat.Coprime aR.natAbs n := by
      have hu : IsUnit (aR : ZMod n) :=
        haR_eq ▸ (isUnit_intCast_of_coprime han).mul ((invModR hcop).isUnit.pow 3)
      have hcast : (aR : ZMod n) = (aR.natAbs : ZMod n) := by
        simp only [aR, Int.natAbs_natCast, Int.cast_natCast]
      rw [hcast, ZMod.isUnit_iff_coprime] at hu
      exact hu
    rw [← haL_eq, ← haR_eq, ihm aL haL_cop hdivm, ihn aR haR_cop hdivn]
    unfold Hsqfree
    rw [Nat.Coprime.primeFactors_mul hcop, prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun p hp => ?_
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hdiv_eq (x : ℤ) : (p ∣ Int.gcd x (m : ℤ)) ↔ (p ∣ Int.gcd x ((m * n : ℕ) : ℤ)) := by
        simp only [Int.gcd, Int.natAbs_natCast]
        exact ⟨fun h' => Nat.dvd_gcd (h'.trans (Nat.gcd_dvd_left _ _)) (hpm.trans (dvd_mul_right m n)),
               fun h' => Nat.dvd_gcd (h'.trans (Nat.gcd_dvd_left _ _)) hpm⟩
      simp only [hdiv_eq]
    · refine prod_congr rfl fun p hp => ?_
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hdiv_eq (x : ℤ) : (p ∣ Int.gcd x (n : ℤ)) ↔ (p ∣ Int.gcd x ((m * n : ℕ) : ℤ)) := by
        simp only [Int.gcd, Int.natAbs_natCast]
        exact ⟨fun h' => Nat.dvd_gcd (h'.trans (Nat.gcd_dvd_left _ _)) (hpn.trans (dvd_mul_left n m)),
               fun h' => Nat.dvd_gcd (h'.trans (Nat.gcd_dvd_left _ _)) hpn⟩
      simp only [hdiv_eq]


theorem norm_Hsqfree_le {e₁ e₂ e₃ d₁ : ℕ} (hsq : Squarefree d₁) (hd0 : d₁ ≠ 0)
    (he₁ : e₁ ∣ d₁) (he₂ : e₂ ∣ d₁) (he₃ : e₃ ∣ d₁) :
    ‖Hsqfree e₁ e₂ e₃ d₁‖ ≤ ((e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ)) / (d₁ : ℝ) := by
  have he_prod (e : ℕ) (he : e ∣ d₁) :
      (∏ p ∈ d₁.primeFactors, if p ∣ e then (p : ℝ) else 1) = (e : ℝ) := by
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hd0 he
    have hsqe : Squarefree e := hsq.squarefree_of_dvd he
    have hsub : e.primeFactors ⊆ d₁.primeFactors := Nat.primeFactors_mono he hd0
    rw [← prod_filter]
    have hfilt : d₁.primeFactors.filter (fun p => p ∣ e) = e.primeFactors := by
      ext p
      simp only [mem_filter, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨hp, _, _⟩, hpe⟩; exact ⟨hp, hpe, he0⟩
      · rintro ⟨hp, hpe, _⟩; exact ⟨⟨hp, hpe.trans he, hd0⟩, hpe⟩
    rw [hfilt, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqe]
  have hd_prod : (∏ p ∈ d₁.primeFactors, (p : ℝ)) = (d₁ : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  unfold Hsqfree
  rw [norm_prod]
  calc
    ∏ p ∈ d₁.primeFactors, ‖Hprime p (decide (p ∣ e₁)) (decide (p ∣ e₂)) (decide (p ∣ e₃))‖
      ≤ ∏ p ∈ d₁.primeFactors,
          ((if p ∣ e₁ then (p : ℝ) else 1) * (if p ∣ e₂ then (p : ℝ) else 1) *
            (if p ∣ e₃ then (p : ℝ) else 1)) / (p : ℝ) := by
        gcongr with p hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        simpa using norm_Hprime_le hpp.one_le (decide (p ∣ e₁)) (decide (p ∣ e₂)) (decide (p ∣ e₃))
    _ = ((∏ p ∈ d₁.primeFactors, if p ∣ e₁ then (p : ℝ) else 1) *
         (∏ p ∈ d₁.primeFactors, if p ∣ e₂ then (p : ℝ) else 1) *
         (∏ p ∈ d₁.primeFactors, if p ∣ e₃ then (p : ℝ) else 1)) /
        (∏ p ∈ d₁.primeFactors, (p : ℝ)) := by
      rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib]
    _ = ((e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ)) / (d₁ : ℝ) := by
      rw [he_prod e₁ he₁, he_prod e₂ he₂, he_prod e₃ he₃, hd_prod]



private lemma sum_eZMod_units_prime {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    (∑ x : (ZMod p)ˣ, eZMod (t * (x : ZMod p))) = if t = 0 then ((p - 1 : ℕ) : ℂ) else -1 :=
  ramanujanSum_prime t


theorem kl3_fourier_prime_zero {p : ℕ} [Fact p.Prime] (c : (ZMod p)ˣ) :
    (∑ h : (ZMod p)ˣ, Kl3 ((c : ZMod p) * (h : ZMod p))) = -(p : ℂ)⁻¹ := by
  unfold Kl3 K3sum Ksum
  rw [← mul_sum]
  have hswap : (∑ h : (ZMod p)ˣ, ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
      eZMod (1 * (x : ZMod p) + 1 * (y : ZMod p) +
        (c : ZMod p) * (h : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        eZMod ((x : ZMod p) + (y : ZMod p)) *
          ∑ h : (ZMod p)ˣ, eZMod (((c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)) * (h : ZMod p)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← eZMod_add]
    congr 1
    ring
  rw [hswap]
  have hinner (x y : (ZMod p)ˣ) :
      (∑ h : (ZMod p)ˣ, eZMod (((c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)) * (h : ZMod p))) = -1 := by
    rw [sum_eZMod_units_prime]
    have hne : (c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
      mul_ne_zero c.ne_zero (x * y)⁻¹.ne_zero
    simp only [hne, ↓reduceIte]
  simp_rw [hinner, mul_neg_one, sum_neg_distrib, eZMod_add, ← mul_sum, ← sum_mul]
  have h1 : (∑ x : (ZMod p)ˣ, eZMod (x : ZMod p)) = -1 := by
    simpa [one_ne_zero] using sum_eZMod_units_prime (1 : ZMod p)
  rw [h1]
  ring


theorem kl3_fourier_prime_nonzero {p : ℕ} [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0)
    (c : (ZMod p)ˣ) :
    (∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) * Kl3 ((c : ZMod p) * (h : ZMod p))) =
      (∑ x : (ZMod p)ˣ, eZMod ((x : ZMod p) + (-(c : ZMod p) * k⁻¹) * (x : ZMod p)⁻¹)) -
        (p : ℂ)⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold Kl3 K3sum Ksum
  have hpull : (∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) *
      ((p : ℂ)⁻¹ * ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        eZMod (1 * (x : ZMod p) + 1 * (y : ZMod p) +
          (c : ZMod p) * (h : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
      (p : ℂ)⁻¹ * ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        eZMod ((x : ZMod p) + (y : ZMod p)) *
          ∑ h : (ZMod p)ˣ,
            eZMod ((k + (c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)) * (h : ZMod p)) := by
    have hstep1 :
        (∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) *
          ((p : ℂ)⁻¹ * ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
            eZMod (1 * (x : ZMod p) + 1 * (y : ZMod p) +
              (c : ZMod p) * (h : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
        (p : ℂ)⁻¹ * ∑ h : (ZMod p)ˣ, ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
          eZMod (k * (h : ZMod p)) *
            eZMod (1 * (x : ZMod p) + 1 * (y : ZMod p) +
              (c : ZMod p) * (h : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_left_comm, mul_sum]
      refine congrArg ((p : ℂ)⁻¹ * ·) (sum_congr rfl fun x _ => mul_sum _ _ _)
    rw [hstep1]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← eZMod_add, ← eZMod_add]
    congr 1
    ring
  rw [hpull]
  have hsplit (x y : (ZMod p)ˣ) :
      (∑ h : (ZMod p)ˣ,
        eZMod ((k + (c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p)) * (h : ZMod p))) =
      (if y = Units.mk0 (-(c : ZMod p) * k⁻¹ * (x : ZMod p)⁻¹)
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c.ne_zero) (inv_ne_zero hk))
            (inv_ne_zero x.ne_zero))
        then (p : ℂ) else 0) - 1 := by
    rw [sum_eZMod_units_prime]
    have hiff : k + (c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 ↔
        y = Units.mk0 (-(c : ZMod p) * k⁻¹ * (x : ZMod p)⁻¹)
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c.ne_zero) (inv_ne_zero hk))
            (inv_ne_zero x.ne_zero)) := by
      rw [← Units.val_inj]
      change _ ↔ (y : ZMod p) = -(c : ZMod p) * k⁻¹ * (x : ZMod p)⁻¹
      rw [Units.val_inv_eq_inv_val, Units.val_mul, mul_inv_rev]
      have hx := x.ne_zero
      have hy := y.ne_zero
      constructor
      · intro h
        have h1 : (c : ZMod p) * ((y : ZMod p)⁻¹ * (x : ZMod p)⁻¹) = -k := eq_neg_of_add_eq_zero_right h
        have h2 : (y : ZMod p)⁻¹ = -k * (c : ZMod p)⁻¹ * (x : ZMod p) := by
          have := congrArg (fun z => z * (c : ZMod p)⁻¹ * (x : ZMod p)) h1
          have hc := c.ne_zero
          field_simp at this ⊢
          linear_combination this
        have h3 := congrArg Inv.inv h2
        simp only [inv_inv, mul_inv_rev, inv_neg] at h3
        rw [h3]
        ring
      · intro h
        rw [h]
        have hc := c.ne_zero
        field_simp
        ring
    by_cases h1 : k + (c : ZMod p) * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p) = 0
    · have h2 := hiff.mp h1
      simp only [h1, ↓reduceIte]
      split_ifs
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    · have h2 := mt hiff.mpr h1
      simp only [h1, ↓reduceIte]
      split_ifs
      ring
  simp_rw [hsplit, mul_sub, mul_one, sum_sub_distrib]
  have hleft : (∑ x : (ZMod p)ˣ,
      ∑ y : (ZMod p)ˣ,
        eZMod ((x : ZMod p) + (y : ZMod p)) *
          (if y = Units.mk0 (-(c : ZMod p) * k⁻¹ * (x : ZMod p)⁻¹)
              (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c.ne_zero) (inv_ne_zero hk))
                (inv_ne_zero x.ne_zero))
            then (p : ℂ) else 0)) =
      (p : ℂ) * ∑ x : (ZMod p)ˣ, eZMod ((x : ZMod p) + (-(c : ZMod p) * k⁻¹) * (x : ZMod p)⁻¹) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [mul_comm]
    rfl
  have hright : (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, eZMod ((x : ZMod p) + (y : ZMod p))) = 1 := by
    simp_rw [eZMod_add, ← mul_sum, ← sum_mul]
    have h1 : (∑ x : (ZMod p)ˣ, eZMod (x : ZMod p)) = -1 := by
      simpa [one_ne_zero] using sum_eZMod_units_prime (1 : ZMod p)
    rw [h1]
    ring
  rw [hleft, hright, mul_sub, inv_mul_cancel_left₀ hp0, mul_one]


theorem norm_kl3_fourier_prime_le {p : ℕ} [Fact p.Prime] (k : ZMod p) (c : (ZMod p)ˣ) :
    ‖∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) * Kl3 ((c : ZMod p) * (h : ZMod p))‖ ≤
      3 * Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp1
  have hinv_le : (p : ℝ)⁻¹ ≤ Real.sqrt (p : ℝ) :=
    (inv_le_one_of_one_le₀ hp1).trans hsqrt1
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, eZMod_zero, one_mul, kl3_fourier_prime_zero, norm_neg, norm_inv,
      Complex.norm_natCast]
    linarith
  · rw [kl3_fourier_prime_nonzero hk c]
    have hweil := Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.1
      p (1 : ZMod p) (-(c : ZMod p) * k⁻¹) (Or.inl one_ne_zero)
    dsimp only at hweil
    have hsum_eq :
        (∑ x : (ZMod p)ˣ, eZMod ((x : ZMod p) + (-(c : ZMod p) * k⁻¹) * (x : ZMod p)⁻¹)) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
          Complex.exp ((((2 * Real.pi *
            ((((1 : ZMod p) * x + (-(c : ZMod p) * k⁻¹) * x⁻¹).val : ℕ) : ℝ) /
              (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      refine sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p))
        (fun x _ => mem_filter.mpr ⟨mem_univ _, x.ne_zero⟩)
        (fun _ _ _ _ h => Units.ext h) ?_ ?_
      · intro x hx
        exact ⟨Units.mk0 x (mem_filter.mp hx).2, mem_univ _, rfl⟩
      · intro x _
        rw [one_mul, eZMod_eq_exp]
    rw [hsum_eq]
    calc
      ‖_ - (p : ℂ)⁻¹‖ ≤ ‖_‖ + ‖(p : ℂ)⁻¹‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt (p : ℝ) + (p : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
        exact add_le_add hweil le_rfl
      _ ≤ 3 * Real.sqrt (p : ℝ) := by linarith


theorem norm_conj_kl3_fourier_prime_le {p : ℕ} [Fact p.Prime] (k : ZMod p) (c : (ZMod p)ˣ) :
    ‖∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) * conj (Kl3 ((c : ZMod p) * (h : ZMod p)))‖ ≤
      3 * Real.sqrt (p : ℝ) := by
  have hconj :
      conj (∑ h : (ZMod p)ˣ, eZMod ((-k) * (h : ZMod p)) * Kl3 ((c : ZMod p) * (h : ZMod p))) =
      ∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) * conj (Kl3 ((c : ZMod p) * (h : ZMod p))) := by
    rw [map_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [map_mul, conj_eZMod, neg_mul, neg_neg]
  rw [← hconj, Complex.norm_conj]
  exact norm_kl3_fourier_prime_le (-k) c




theorem card_cube_roots_prime_le {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    ((Finset.univ : Finset (ZMod p)ˣ).filter (fun x => x ^ 3 = u)).card ≤ 3 := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C (u : ZMod p)
  have hdeg : P.natDegree = 3 := by
    have hC : (Polynomial.C (u : ZMod p)).natDegree < (Polynomial.X ^ 3 : Polynomial (ZMod p)).natDegree := by
      simp
    rw [show P = Polynomial.X ^ 3 - Polynomial.C (u : ZMod p) from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC, Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard_roots : P.roots.toFinset.card ≤ 3 := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 3 := hdeg
  refine le_trans ?_ hcard_roots
  refine card_le_card_of_injOn (fun (x : (ZMod p)ˣ) => (x : ZMod p)) ?_ ?_
  · intro x hx
    have hxu : x ^ 3 = u := (mem_filter.mp hx).2
    change (x : ZMod p) ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, ← Units.val_pow_eq_pow_val, hxu]
  · intro x _ y _ hxy
    exact Units.ext hxy


theorem card_cube_roots_sqfree_le {d : ℕ} [NeZero d] (hsq : Squarefree d) (u : (ZMod d)ˣ) :
    ((Finset.univ : Finset (ZMod d)ˣ).filter (fun x => x ^ 3 = u)).card ≤
      3 ^ d.primeFactors.card := by
  revert u
  refine nat_sqfree_induction
    (P := fun d _ _ => ∀ (u : (ZMod d)ˣ),
      ((Finset.univ : Finset (ZMod d)ˣ).filter (fun x => x ^ 3 = u)).card ≤
        3 ^ d.primeFactors.card)
    ?_ ?_ ?_ d hsq
  · intro u
    have hc : Fintype.card (ZMod 1)ˣ = 1 := by simp
    calc
      ((Finset.univ : Finset (ZMod 1)ˣ).filter (fun x => x ^ 3 = u)).card
        ≤ (Finset.univ : Finset (ZMod 1)ˣ).card := card_filter_le _ _
      _ = 1 := hc
      _ = 3 ^ (1 : ℕ).primeFactors.card := by simp
  · intro p _ u
    have hp : p.Prime := Fact.out
    simpa [hp.primeFactors] using card_cube_roots_prime_le u
  · intro m n _ _ hcop _ _ ihm ihn u
    have hbij :
        ((Finset.univ : Finset (ZMod (m * n))ˣ).filter (fun x => x ^ 3 = u)).card =
        ((Finset.univ : Finset (ZMod m)ˣ).filter (fun x => x ^ 3 = (crtUnits hcop u).1)).card *
        ((Finset.univ : Finset (ZMod n)ˣ).filter (fun x => x ^ 3 = (crtUnits hcop u).2)).card := by
      rw [← card_product]
      refine card_bij (fun x _ => crtUnits hcop x) ?_ ?_ ?_
      · intro x hx
        have hxu : x ^ 3 = u := (mem_filter.mp hx).2
        have hmap := congrArg (crtUnits hcop) hxu
        rw [map_pow] at hmap
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hmap⟩,
          mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd hmap⟩⟩
      · intro x _ y _ hxy
        exact (crtUnits hcop).injective hxy
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        refine ⟨(crtUnits hcop).symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, (crtUnits hcop).apply_symm_apply p⟩
        apply (crtUnits hcop).injective
        rw [map_pow, (crtUnits hcop).apply_symm_apply]
        exact Prod.ext (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
    rw [hbij, Nat.Coprime.primeFactors_mul hcop,
      card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), pow_add]
    exact Nat.mul_le_mul (ihm _) (ihn _)




theorem norm_Kl3_sqfree_of_prime
    (hprime : ∀ (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ), ‖Kl3 (u : ZMod p)‖ ≤ 3)
    {q : ℕ} [NeZero q] (hsq : Squarefree q) {a : ZMod q} (ha : IsUnit a) :
    ‖Kl3 a‖ ≤ 3 ^ q.primeFactors.card := by
  exact nat_sqfree_induction
    (P := fun q _ _ => ∀ (a : ZMod q), IsUnit a → ‖Kl3 a‖ ≤ 3 ^ q.primeFactors.card)
    (by
      intro a _
      have h1 : Kl3 a = 1 := by
        unfold Kl3 K3sum Ksum
        have hc : Fintype.card (ZMod 1)ˣ = 1 := by simp
        have : Unique (ZMod 1)ˣ := Fintype.card_eq_one_iff_nonempty_unique.mp hc |>.some
        simp [Subsingleton.elim _ (0 : ZMod 1)]
      simp [h1])
    (by
      intro p _ a ha
      have hp : p.Prime := Fact.out
      obtain ⟨u, rfl⟩ := ha
      simpa [hp.primeFactors] using hprime p u)
    (by
      intro m n _ _ hcop _ _ ihm ihn a ha
      rw [Kl3_crt hcop, norm_mul, Nat.Coprime.primeFactors_mul hcop,
        card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), pow_add]
      exact mul_le_mul
        (ihm _ ((ha.map _).mul ((invModL hcop).isUnit.pow 3)))
        (ihn _ ((ha.map _).mul ((invModR hcop).isUnit.pow 3)))
        (norm_nonneg _) (by positivity))
    q hsq a ha


def kl3CorrComplete (s r₁ r₂ : ℕ)
    [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)]
    (a₁ a₂ k : ℤ) : ℂ :=
  ∑ h : (ZMod (Nat.lcm r₁ r₂ * s))ˣ,
    eZMod ((k : ZMod (Nat.lcm r₁ r₂ * s)) * (h : ZMod (Nat.lcm r₁ r₂ * s))) *
      Kl3 ((a₁ : ZMod (r₁ * s)) *
        ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s) (ZMod (r₁ * s))
          (h : ZMod (Nat.lcm r₁ r₂ * s))) *
      conj (Kl3 ((a₂ : ZMod (r₂ * s)) *
        ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s) (ZMod (r₂ * s))
          (h : ZMod (Nat.lcm r₁ r₂ * s))))



def kl3CorrGen {q q₁ q₂ : ℕ} [NeZero q] [NeZero q₁] [NeZero q₂]
    (h₁ : q₁ ∣ q) (h₂ : q₂ ∣ q) (t₁ : ZMod q₁) (t₂ : ZMod q₂) (k : ZMod q) : ℂ :=
  ∑ h : (ZMod q)ˣ,
    eZMod (k * (h : ZMod q)) *
      Kl3 (t₁ * ZMod.castHom h₁ (ZMod q₁) (h : ZMod q)) *
      conj (Kl3 (t₂ * ZMod.castHom h₂ (ZMod q₂) (h : ZMod q)))

lemma kl3CorrComplete_eq_gen (s r₁ r₂ : ℕ)
    [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)] (a₁ a₂ k : ℤ) :
    kl3CorrComplete s r₁ r₂ a₁ a₂ k =
      kl3CorrGen (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s)
        (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s)
        (a₁ : ZMod (r₁ * s)) (a₂ : ZMod (r₂ * s)) (k : ZMod (Nat.lcm r₁ r₂ * s)) :=
  rfl

lemma kl3CorrGen_crt {m n m₁ n₁ m₂ n₂ : ℕ}
    [NeZero m] [NeZero n] [NeZero m₁] [NeZero n₁] [NeZero m₂] [NeZero n₂]
    (hmn : Nat.Coprime m n) (hm₁ : m₁ ∣ m) (hn₁ : n₁ ∣ n) (hm₂ : m₂ ∣ m) (hn₂ : n₂ ∣ n)
    (t₁ : ZMod (m₁ * n₁)) (t₂ : ZMod (m₂ * n₂)) (k : ZMod (m * n)) :
    have hcop₁ : Nat.Coprime m₁ n₁ := hmn.coprime_dvd_left hm₁ |>.coprime_dvd_right hn₁
    have hcop₂ : Nat.Coprime m₂ n₂ := hmn.coprime_dvd_left hm₂ |>.coprime_dvd_right hn₂
    kl3CorrGen (Nat.mul_dvd_mul hm₁ hn₁) (Nat.mul_dvd_mul hm₂ hn₂) t₁ t₂ k =
      kl3CorrGen hm₁ hm₂
        (ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁) t₁ * ((invModL hcop₁ : (ZMod m₁)ˣ) : ZMod m₁) ^ 3)
        (ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂) t₂ * ((invModL hcop₂ : (ZMod m₂)ˣ) : ZMod m₂) ^ 3)
        (((invModL hmn : (ZMod m)ˣ) : ZMod m) * ZMod.castHom (dvd_mul_right m n) (ZMod m) k) *
      kl3CorrGen hn₁ hn₂
        (ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁) t₁ * ((invModR hcop₁ : (ZMod n₁)ˣ) : ZMod n₁) ^ 3)
        (ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂) t₂ * ((invModR hcop₂ : (ZMod n₂)ˣ) : ZMod n₂) ^ 3)
        (((invModR hmn : (ZMod n)ˣ) : ZMod n) * ZMod.castHom (dvd_mul_left n m) (ZMod n) k) := by
  intro hcop₁ hcop₂
  unfold kl3CorrGen
  rw [← sum_crtUnits hmn]
  refine sum_congr rfl fun h _ => ?_
  rw [eZMod_crt hmn, Kl3_crt hcop₁, Kl3_crt hcop₂, map_mul]
  have hcastL₁ : ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁)
      (ZMod.castHom (Nat.mul_dvd_mul hm₁ hn₁) (ZMod (m₁ * n₁)) (h : ZMod (m * n))) =
      ZMod.castHom hm₁ (ZMod m₁) ((crtUnits hmn h).1 : ZMod m) := by
    rw [crtUnits_fst_val]
    simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  have hcastR₁ : ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁)
      (ZMod.castHom (Nat.mul_dvd_mul hm₁ hn₁) (ZMod (m₁ * n₁)) (h : ZMod (m * n))) =
      ZMod.castHom hn₁ (ZMod n₁) ((crtUnits hmn h).2 : ZMod n) := by
    rw [crtUnits_snd_val]
    simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  have hcastL₂ : ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂)
      (ZMod.castHom (Nat.mul_dvd_mul hm₂ hn₂) (ZMod (m₂ * n₂)) (h : ZMod (m * n))) =
      ZMod.castHom hm₂ (ZMod m₂) ((crtUnits hmn h).1 : ZMod m) := by
    rw [crtUnits_fst_val]
    simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  have hcastR₂ : ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂)
      (ZMod.castHom (Nat.mul_dvd_mul hm₂ hn₂) (ZMod (m₂ * n₂)) (h : ZMod (m * n))) =
      ZMod.castHom hn₂ (ZMod n₂) ((crtUnits hmn h).2 : ZMod n) := by
    rw [crtUnits_snd_val]
    simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  simp only [map_mul, hcastL₁, hcastR₁, hcastL₂, hcastR₂]
  rw [← crtUnits_fst_val hmn h, ← crtUnits_snd_val hmn h]
  have eq1 : ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁) t₁ *
      ZMod.castHom hm₁ (ZMod m₁) ((crtUnits hmn h).1 : ZMod m) *
      ((invModL hcop₁ : (ZMod m₁)ˣ) : ZMod m₁) ^ 3 =
      ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁) t₁ *
      ((invModL hcop₁ : (ZMod m₁)ˣ) : ZMod m₁) ^ 3 *
      ZMod.castHom hm₁ (ZMod m₁) ((crtUnits hmn h).1 : ZMod m) := by ring
  have eq2 : ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁) t₁ *
      ZMod.castHom hn₁ (ZMod n₁) ((crtUnits hmn h).2 : ZMod n) *
      ((invModR hcop₁ : (ZMod n₁)ˣ) : ZMod n₁) ^ 3 =
      ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁) t₁ *
      ((invModR hcop₁ : (ZMod n₁)ˣ) : ZMod n₁) ^ 3 *
      ZMod.castHom hn₁ (ZMod n₁) ((crtUnits hmn h).2 : ZMod n) := by ring
  have eq3 : ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂) t₂ *
      ZMod.castHom hm₂ (ZMod m₂) ((crtUnits hmn h).1 : ZMod m) *
      ((invModL hcop₂ : (ZMod m₂)ˣ) : ZMod m₂) ^ 3 =
      ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂) t₂ *
      ((invModL hcop₂ : (ZMod m₂)ˣ) : ZMod m₂) ^ 3 *
      ZMod.castHom hm₂ (ZMod m₂) ((crtUnits hmn h).1 : ZMod m) := by ring
  have eq4 : ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂) t₂ *
      ZMod.castHom hn₂ (ZMod n₂) ((crtUnits hmn h).2 : ZMod n) *
      ((invModR hcop₂ : (ZMod n₂)ˣ) : ZMod n₂) ^ 3 =
      ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂) t₂ *
      ((invModR hcop₂ : (ZMod n₂)ˣ) : ZMod n₂) ^ 3 *
      ZMod.castHom hn₂ (ZMod n₂) ((crtUnits hmn h).2 : ZMod n) := by ring
  rw [eq1, eq2, eq3, eq4]
  simp only [← mul_assoc]
  ring

private lemma Kl3_one (a : ZMod 1) : Kl3 a = 1 := by
  unfold Kl3 K3sum Ksum
  have hc : Fintype.card (ZMod 1)ˣ = 1 := by simp
  have : Unique (ZMod 1)ˣ := Fintype.card_eq_one_iff_nonempty_unique.mp hc |>.some
  simp [Subsingleton.elim _ (0 : ZMod 1)]


lemma norm_kl3CorrGen_prime {p q₁ q₂ : ℕ} [Fact p.Prime] [NeZero q₁] [NeZero q₂]
    (h₁ : q₁ ∣ p) (h₂ : q₂ ∣ p) (hq : q₁ = p ∨ q₂ = p)
    {C₀ : ℝ} (hC₀ : 3 ≤ C₀)
    (hBirch : ∀ (q : ℕ) [Fact q.Prime] (k t₁ t₂ : ZMod q), k ≠ 0 → IsUnit t₁ → IsUnit t₂ →
      ‖∑ h : (ZMod q)ˣ, eZMod (k * (h : ZMod q)) * Kl3 (t₁ * (h : ZMod q)) *
        conj (Kl3 (t₂ * (h : ZMod q)))‖ ≤ C₀ * Real.sqrt (q : ℝ))
    (hZero : ∀ (q : ℕ) [Fact q.Prime] (t₁ t₂ : ZMod q), IsUnit t₁ → IsUnit t₂ →
      ‖∑ h : (ZMod q)ˣ, Kl3 (t₁ * (h : ZMod q)) * conj (Kl3 (t₂ * (h : ZMod q)))‖ ≤
        2 * ((t₁ - t₂).val.gcd q : ℝ))
    (t₁ : ZMod q₁) (t₂ : ZMod q₂) (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) (k : ZMod p) :
    ‖kl3CorrGen h₁ h₂ t₁ t₂ k‖ ≤
      C₀ * Real.sqrt (p : ℝ) *
        (if hboth : q₁ = p ∧ q₂ = p then
          Real.sqrt ((((hboth.1 ▸ t₁ : ZMod p) - (hboth.2 ▸ t₂ : ZMod p)).val.gcd p : ℕ) : ℝ)
        else 1) := by
  have hp := (Fact.out : p.Prime)
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  rcases hp.eq_one_or_self_of_dvd q₁ h₁ with hq1 | hq1 <;>
  rcases hp.eq_one_or_self_of_dvd q₂ h₂ with hq2 | hq2
  · subst q₁; subst q₂
    exfalso; rcases hq with h | h <;> exact hp.ne_one h.symm
  · subst q₁; subst q₂
    simp only [hp.ne_one.symm, false_and, ↓reduceDIte, mul_one]
    unfold kl3CorrGen
    simp_rw [Kl3_one, mul_one, ZMod.castHom_self, RingHom.id_apply]
    obtain ⟨u₂, rfl⟩ := ht₂
    exact (norm_conj_kl3_fourier_prime_le k u₂).trans
      (mul_le_mul_of_nonneg_right hC₀ hsqrt_pos.le)
  · subst q₁; subst q₂
    simp only [hp.ne_one.symm, and_false, ↓reduceDIte, mul_one]
    unfold kl3CorrGen
    simp_rw [Kl3_one, map_one, mul_one, ZMod.castHom_self, RingHom.id_apply]
    obtain ⟨u₁, rfl⟩ := ht₁
    exact (norm_kl3_fourier_prime_le k u₁).trans
      (mul_le_mul_of_nonneg_right hC₀ hsqrt_pos.le)
  · subst q₁; subst q₂
    simp only [and_self, ↓reduceDIte]
    unfold kl3CorrGen
    simp_rw [ZMod.castHom_self, RingHom.id_apply]
    by_cases hk : k = 0
    · subst hk
      simp only [zero_mul, eZMod_zero, one_mul]
      have hz := hZero p t₁ t₂ ht₁ ht₂
      have hgcd_le : ((t₁ - t₂).val.gcd p : ℝ) ≤
          Real.sqrt (p : ℝ) * Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) := by
        have hg_pos : (0 : ℝ) ≤ ((t₁ - t₂).val.gcd p : ℕ) := Nat.cast_nonneg _
        have hg_le_p : (((t₁ - t₂).val.gcd p : ℕ) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast Nat.gcd_le_right _ hp.pos
        calc
          (((t₁ - t₂).val.gcd p : ℕ) : ℝ) =
              Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) *
              Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) := (Real.mul_self_sqrt hg_pos).symm
          _ ≤ Real.sqrt (p : ℝ) * Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg_le_p) (Real.sqrt_nonneg _)
      calc
        ‖_‖ ≤ 2 * (((t₁ - t₂).val.gcd p : ℕ) : ℝ) := hz
        _ ≤ 2 * (Real.sqrt (p : ℝ) * Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hgcd_le (by norm_num)
        _ ≤ C₀ * Real.sqrt (p : ℝ) * Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le) (Real.sqrt_nonneg _)
    · have hb := hBirch p k t₁ t₂ hk ht₁ ht₂
      have h1 : (1 : ℝ) ≤ Real.sqrt (((t₁ - t₂).val.gcd p : ℕ) : ℝ) := by
        apply Real.one_le_sqrt.mpr
        exact_mod_cast Nat.gcd_pos_of_pos_right (t₁ - t₂).val hp.pos
      exact hb.trans (le_mul_of_one_le_right (by positivity) h1)




theorem norm_kl3CorrComplete_of_prime
    {C₀ : ℝ} (hC₀ : 3 ≤ C₀)
    (hBirch : ∀ (q : ℕ) [Fact q.Prime] (k t₁ t₂ : ZMod q), k ≠ 0 → IsUnit t₁ → IsUnit t₂ →
      ‖∑ h : (ZMod q)ˣ, eZMod (k * (h : ZMod q)) * Kl3 (t₁ * (h : ZMod q)) *
        conj (Kl3 (t₂ * (h : ZMod q)))‖ ≤ C₀ * Real.sqrt (q : ℝ))
    (hZero : ∀ (q : ℕ) [Fact q.Prime] (t₁ t₂ : ZMod q), IsUnit t₁ → IsUnit t₂ →
      ‖∑ h : (ZMod q)ˣ, Kl3 (t₁ * (h : ZMod q)) * conj (Kl3 (t₂ * (h : ZMod q)))‖ ≤
        2 * ((t₁ - t₂).val.gcd q : ℝ))
    {s r₁ r₂ : ℕ} [NeZero s] [NeZero r₁] [NeZero r₂]
    [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)]
    (hs : Squarefree s) (hr₁ : Squarefree r₁) (hr₂ : Squarefree r₂)
    (hsr₁ : Nat.Coprime s r₁) (hsr₂ : Nat.Coprime s r₂)
    (a₁ a₂ k : ℤ) (ha₁ : Nat.Coprime a₁.natAbs (r₁ * s)) (ha₂ : Nat.Coprime a₂.natAbs (r₂ * s)) :
    let g := Nat.gcd r₁ r₂
    let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
    ‖kl3CorrComplete s r₁ r₂ a₁ a₂ k‖ ≤
      C₀ ^ (Nat.lcm r₁ r₂ * s).primeFactors.card *
      Real.sqrt ((Nat.lcm r₁ r₂ * s : ℕ) : ℝ) *
      Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by
  intro g Δ
  have hmain :
      ∀ (q : ℕ) [NeZero q] (hsq : Squarefree q),
      ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (hq₁ : q₁ ∣ q) (hq₂ : q₂ ∣ q),
      (∀ p ∈ q.primeFactors, p ∣ q₁ ∨ p ∣ q₂) →
      ∀ (t₁ : ZMod q₁) (t₂ : ZMod q₂), IsUnit t₁ → IsUnit t₂ →
      ∀ (k₀ : ZMod q) (D : ℤ),
      (∀ p (hp : p ∈ (Nat.gcd q₁ q₂).primeFactors),
        haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
        have hqp₁ : p ∣ q₁ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
        have hqp₂ : p ∣ q₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
        have hcop₁ : Nat.Coprime p (q₁ / p) := by
          have hsq₁ : Squarefree q₁ := hsq.squarefree_of_dvd hq₁
          exact Nat.coprime_of_dvd fun r hr hrp hrd =>
            not_isUnit_of_prime hr (hsq₁ r (by
              have : r * r ∣ p * (q₁ / p) := Nat.mul_dvd_mul hrp hrd
              rwa [Nat.mul_div_cancel' hqp₁] at this))
        have hcop₂ : Nat.Coprime p (q₂ / p) := by
          have hsq₂ : Squarefree q₂ := hsq.squarefree_of_dvd hq₂
          exact Nat.coprime_of_dvd fun r hr hrp hrd =>
            not_isUnit_of_prime hr (hsq₂ r (by
              have : r * r ∣ p * (q₂ / p) := Nat.mul_dvd_mul hrp hrd
              rwa [Nat.mul_div_cancel' hqp₂] at this))
        (ZMod.castHom hqp₁ (ZMod p) t₁ * ((invModL hcop₁ : (ZMod p)ˣ) : ZMod p) ^ 3 =
         ZMod.castHom hqp₂ (ZMod p) t₂ * ((invModL hcop₂ : (ZMod p)ˣ) : ZMod p) ^ 3) →
          (p : ℤ) ∣ D) →
      ‖kl3CorrGen hq₁ hq₂ t₁ t₂ k₀‖ ≤
        C₀ ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
          Real.sqrt ((Int.gcd D (Nat.gcd q₁ q₂) : ℕ) : ℝ) := by
    refine nat_sqfree_induction
      (P := fun q _ hsq =>
        ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (hq₁ : q₁ ∣ q) (hq₂ : q₂ ∣ q),
        (∀ p ∈ q.primeFactors, p ∣ q₁ ∨ p ∣ q₂) →
        ∀ (t₁ : ZMod q₁) (t₂ : ZMod q₂), IsUnit t₁ → IsUnit t₂ →
        ∀ (k₀ : ZMod q) (D : ℤ),
        (∀ p (hp : p ∈ (Nat.gcd q₁ q₂).primeFactors),
          haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
          have hqp₁ : p ∣ q₁ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
          have hqp₂ : p ∣ q₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
          have hcop₁ : Nat.Coprime p (q₁ / p) := by
            have hsq₁ : Squarefree q₁ := hsq.squarefree_of_dvd hq₁
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₁ r (by
                have : r * r ∣ p * (q₁ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₁] at this))
          have hcop₂ : Nat.Coprime p (q₂ / p) := by
            have hsq₂ : Squarefree q₂ := hsq.squarefree_of_dvd hq₂
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₂ r (by
                have : r * r ∣ p * (q₂ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₂] at this))
          (ZMod.castHom hqp₁ (ZMod p) t₁ * ((invModL hcop₁ : (ZMod p)ˣ) : ZMod p) ^ 3 =
           ZMod.castHom hqp₂ (ZMod p) t₂ * ((invModL hcop₂ : (ZMod p)ˣ) : ZMod p) ^ 3) →
            (p : ℤ) ∣ D) →
        ‖kl3CorrGen hq₁ hq₂ t₁ t₂ k₀‖ ≤
          C₀ ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
            Real.sqrt ((Int.gcd D (Nat.gcd q₁ q₂) : ℕ) : ℝ))
      ?_ ?_ ?_
    · intro q₁ q₂ _ _ hq₁ hq₂ _ t₁ t₂ _ _ k₀ D _
      have h1₁ : q₁ = 1 := Nat.eq_one_of_dvd_one hq₁
      have h1₂ : q₂ = 1 := Nat.eq_one_of_dvd_one hq₂
      subst h1₁ h1₂
      unfold kl3CorrGen
      have hc : Fintype.card (ZMod 1)ˣ = 1 := by simp
      have : Unique (ZMod 1)ˣ := Fintype.card_eq_one_iff_nonempty_unique.mp hc |>.some
      simp [Kl3_one]
    · intro p _ q₁ q₂ _ _ hq₁ hq₂ hcov t₁ t₂ ht₁ ht₂ k₀ D hD
      have hp : p.Prime := Fact.out
      have hmem : p ∈ p.primeFactors := by simp [hp.primeFactors]
      have hq : q₁ = p ∨ q₂ = p := by
        rcases hcov p hmem with h | h
        · exact Or.inl (Nat.dvd_antisymm hq₁ h)
        · exact Or.inr (Nat.dvd_antisymm hq₂ h)
      have hb := norm_kl3CorrGen_prime hq₁ hq₂ hq hC₀ hBirch hZero t₁ t₂ ht₁ ht₂ k₀
      rw [hp.primeFactors, card_singleton, pow_one]
      refine hb.trans ?_
      split_ifs with hboth
      · rcases hboth with ⟨hq1, hq2⟩
        subst q₁; subst q₂
        simp only [Nat.gcd_self]
        gcongr
        by_cases hteq : t₁ = t₂
        · have hpd : (p : ℤ) ∣ D := by
            apply hD p (by simpa [Nat.gcd_self] using hmem)
            have h1 : p / p = 1 := Nat.div_self hp.pos
            have hL1 : ∀ h : Nat.Coprime p (p / p),
                ((invModL h : (ZMod p)ˣ) : ZMod p) = 1 := by
              intro hc
              have hm := invModL_mul hc
              have hcast1 : ((p / p : ℕ) : ZMod p) = 1 := by rw [h1, Nat.cast_one]
              rw [hcast1, mul_one] at hm
              exact hm
            simp only [ZMod.castHom_self, RingHom.id_apply, hL1, one_pow, mul_one, hteq]
          have hpn : p ∣ D.natAbs := Int.natCast_dvd.mp hpd
          have hgd : Int.gcd D p = p := Nat.gcd_eq_right hpn
          rw [hgd]
          exact_mod_cast Nat.gcd_le_right _ hp.pos
        · have hne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hteq
          have hcop_sub : Nat.Coprime (t₁ - t₂).val p := by
            have := (ZMod.isUnit_iff_coprime (t₁ - t₂).val p).mp
              (by simpa [ZMod.natCast_zmod_val] using isUnit_iff_ne_zero.mpr hne)
            exact this
          rw [hcop_sub.gcd_eq_one]
          exact_mod_cast Nat.gcd_pos_of_pos_right D.natAbs hp.pos
      · have h1 : (1 : ℝ) ≤ Real.sqrt ((Int.gcd D (Nat.gcd q₁ q₂) : ℕ) : ℝ) := by
          apply Real.one_le_sqrt.mpr
          have hgp : 0 < Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left _ (NeZero.pos q₁)
          exact_mod_cast Nat.gcd_pos_of_pos_right D.natAbs hgp
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · intro m n _ _ hcop hsqm hsqn ihm ihn q₁ q₂ _ _ hq₁ hq₂ hcov t₁ t₂ ht₁ ht₂ k₀ D hD
      have hsq : Squarefree (m * n) := (Nat.squarefree_mul hcop).mpr ⟨hsqm, hsqn⟩
      let m₁ := Nat.gcd q₁ m
      let n₁ := Nat.gcd q₁ n
      let m₂ := Nat.gcd q₂ m
      let n₂ := Nat.gcd q₂ n
      have hq₁_eq : m₁ * n₁ = q₁ := by
        dsimp [m₁, n₁]
        rw [← hcop.gcd_mul, Nat.gcd_eq_left hq₁]
      have hq₂_eq : m₂ * n₂ = q₂ := by
        dsimp [m₂, n₂]
        rw [← hcop.gcd_mul, Nat.gcd_eq_left hq₂]
      have hm₁ : m₁ ∣ m := Nat.gcd_dvd_right q₁ m
      have hn₁ : n₁ ∣ n := Nat.gcd_dvd_right q₁ n
      have hm₂ : m₂ ∣ m := Nat.gcd_dvd_right q₂ m
      have hn₂ : n₂ ∣ n := Nat.gcd_dvd_right q₂ n
      have : NeZero m₁ := ⟨by intro h0; rw [h0, zero_mul] at hq₁_eq; exact NeZero.ne q₁ hq₁_eq.symm⟩
      have : NeZero n₁ := ⟨by intro h0; rw [h0, mul_zero] at hq₁_eq; exact NeZero.ne q₁ hq₁_eq.symm⟩
      have : NeZero m₂ := ⟨by intro h0; rw [h0, zero_mul] at hq₂_eq; exact NeZero.ne q₂ hq₂_eq.symm⟩
      have : NeZero n₂ := ⟨by intro h0; rw [h0, mul_zero] at hq₂_eq; exact NeZero.ne q₂ hq₂_eq.symm⟩
      have hcop₁ : Nat.Coprime m₁ n₁ := (hcop.coprime_dvd_left hm₁).coprime_dvd_right hn₁
      have hcop₂ : Nat.Coprime m₂ n₂ := (hcop.coprime_dvd_left hm₂).coprime_dvd_right hn₂
      clear_value m₁ n₁ m₂ n₂
      subst hq₁_eq hq₂_eq
      rw [kl3CorrGen_crt hcop hm₁ hn₁ hm₂ hn₂, norm_mul]
      have hcovm : ∀ p ∈ m.primeFactors, p ∣ m₁ ∨ p ∣ m₂ := by
        intro p hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hpmn : p ∈ (m * n).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hpm.trans (dvd_mul_right m n), NeZero.ne _⟩
        rcases hcov p hpmn with h | h
        · left
          have hpn : ¬ p ∣ n := fun hpn => hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          exact (hpp.dvd_mul.mp h).resolve_right (fun hn' => hpn (hn'.trans hn₁))
        · right
          have hpn : ¬ p ∣ n := fun hpn => hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          exact (hpp.dvd_mul.mp h).resolve_right (fun hn' => hpn (hn'.trans hn₂))
      have hcovn : ∀ p ∈ n.primeFactors, p ∣ n₁ ∨ p ∣ n₂ := by
        intro p hp
        have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hpmn : p ∈ (m * n).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hpn.trans (dvd_mul_left n m), NeZero.ne _⟩
        rcases hcov p hpmn with h | h
        · left
          have hpm : ¬ p ∣ m := fun hpm => hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          exact (hpp.dvd_mul.mp h).resolve_left (fun hm' => hpm (hm'.trans hm₁))
        · right
          have hpm : ¬ p ∣ m := fun hpm => hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          exact (hpp.dvd_mul.mp h).resolve_left (fun hm' => hpm (hm'.trans hm₂))

      have hDm : ∀ p (hp : p ∈ (Nat.gcd m₁ m₂).primeFactors),
          haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
          have hqp₁ : p ∣ m₁ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
          have hqp₂ : p ∣ m₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
          have hc₁ : Nat.Coprime p (m₁ / p) := by
            have hsq₁ : Squarefree m₁ := hsq.of_mul_left.squarefree_of_dvd hm₁
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₁ r (by
                have : r * r ∣ p * (m₁ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₁] at this))
          have hc₂ : Nat.Coprime p (m₂ / p) := by
            have hsq₂ : Squarefree m₂ := hsq.of_mul_left.squarefree_of_dvd hm₂
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₂ r (by
                have : r * r ∣ p * (m₂ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₂] at this))
          (ZMod.castHom hqp₁ (ZMod p)
              (ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁) t₁ *
                ((invModL hcop₁ : (ZMod m₁)ˣ) : ZMod m₁) ^ 3) *
              ((invModL hc₁ : (ZMod p)ˣ) : ZMod p) ^ 3 =
           ZMod.castHom hqp₂ (ZMod p)
              (ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂) t₂ *
                ((invModL hcop₂ : (ZMod m₂)ˣ) : ZMod m₂) ^ 3) *
              ((invModL hc₂ : (ZMod p)ˣ) : ZMod p) ^ 3) →
            (p : ℤ) ∣ D := by
        intro p hp hqp₁ hqp₂ hc₁ hc₂ heq
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have : Fact p.Prime := ⟨hpp⟩
        have hp_mem : p ∈ (Nat.gcd (m₁ * n₁) (m₂ * n₂)).primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_gcd (hqp₁.trans (dvd_mul_right m₁ n₁))
            (hqp₂.trans (dvd_mul_right m₂ n₂)), ?_⟩
          exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (NeZero.pos _))
        apply hD p hp_mem

        have hinv_comb : ∀ {a b : ℕ} (hpa : p ∣ a) (hab : Nat.Coprime a b)
            (hcp : Nat.Coprime p (a / p)) (hcpab : Nat.Coprime p (a * b / p)),
            ZMod.castHom hpa (ZMod p) ((invModL hab : (ZMod a)ˣ) : ZMod a) *
              ((invModL hcp : (ZMod p)ˣ) : ZMod p) =
            ((invModL hcpab : (ZMod p)ˣ) : ZMod p) := by
          intro a b hpa hab hcp hcpab
          have hdiv_eq : a * b / p = (a / p) * b := (Nat.div_mul_right_comm hpa b).symm
          have hmul_b : ZMod.castHom hpa (ZMod p) ((invModL hab : (ZMod a)ˣ) : ZMod a) *
              (b : ZMod p) = 1 := by
            have := congrArg (ZMod.castHom hpa (ZMod p)) (invModL_mul hab)
            simpa only [map_mul, map_natCast, map_one] using this
          have hmul_ap : ((invModL hcp : (ZMod p)ˣ) : ZMod p) * ((a / p : ℕ) : ZMod p) = 1 :=
            invModL_mul hcp
          have hmul_ab : ((invModL hcpab : (ZMod p)ˣ) : ZMod p) * ((a * b / p : ℕ) : ZMod p) = 1 :=
            invModL_mul hcpab
          have hprod : (ZMod.castHom hpa (ZMod p) ((invModL hab : (ZMod a)ˣ) : ZMod a) *
              ((invModL hcp : (ZMod p)ˣ) : ZMod p)) * ((a * b / p : ℕ) : ZMod p) = 1 := by
            rw [hdiv_eq, Nat.cast_mul]
            calc
              _ = (ZMod.castHom hpa (ZMod p) ((invModL hab : (ZMod a)ˣ) : ZMod a) * (b : ZMod p)) *
                  (((invModL hcp : (ZMod p)ˣ) : ZMod p) * ((a / p : ℕ) : ZMod p)) := by ring
              _ = 1 := by rw [hmul_b, hmul_ap, mul_one]
          have hnz : ((a * b / p : ℕ) : ZMod p) ≠ 0 := by
            intro hz
            rw [hz, mul_zero] at hmul_ab
            exact zero_ne_one hmul_ab
          exact mul_right_cancel₀ hnz (hprod.trans hmul_ab.symm)
        simp only [map_mul, map_pow, ← RingHom.comp_apply, ZMod.castHom_comp] at heq ⊢
        rw [mul_assoc, ← mul_pow, hinv_comb hqp₁ hcop₁ hc₁,
            mul_assoc, ← mul_pow, hinv_comb hqp₂ hcop₂ hc₂] at heq
        exact heq
      have hDn : ∀ p (hp : p ∈ (Nat.gcd n₁ n₂).primeFactors),
          haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
          have hqp₁ : p ∣ n₁ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
          have hqp₂ : p ∣ n₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
          have hc₁ : Nat.Coprime p (n₁ / p) := by
            have hsq₁ : Squarefree n₁ := hsq.of_mul_right.squarefree_of_dvd hn₁
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₁ r (by
                have : r * r ∣ p * (n₁ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₁] at this))
          have hc₂ : Nat.Coprime p (n₂ / p) := by
            have hsq₂ : Squarefree n₂ := hsq.of_mul_right.squarefree_of_dvd hn₂
            exact Nat.coprime_of_dvd fun r hr hrp hrd =>
              not_isUnit_of_prime hr (hsq₂ r (by
                have : r * r ∣ p * (n₂ / p) := Nat.mul_dvd_mul hrp hrd
                rwa [Nat.mul_div_cancel' hqp₂] at this))
          (ZMod.castHom hqp₁ (ZMod p)
              (ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁) t₁ *
                ((invModR hcop₁ : (ZMod n₁)ˣ) : ZMod n₁) ^ 3) *
              ((invModL hc₁ : (ZMod p)ˣ) : ZMod p) ^ 3 =
           ZMod.castHom hqp₂ (ZMod p)
              (ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂) t₂ *
                ((invModR hcop₂ : (ZMod n₂)ˣ) : ZMod n₂) ^ 3) *
              ((invModL hc₂ : (ZMod p)ˣ) : ZMod p) ^ 3) →
            (p : ℤ) ∣ D := by
        intro p hp hqp₁ hqp₂ hc₁ hc₂ heq
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have : Fact p.Prime := ⟨hpp⟩
        have hp_mem : p ∈ (Nat.gcd (m₁ * n₁) (m₂ * n₂)).primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_gcd (hqp₁.trans (dvd_mul_left n₁ m₁))
            (hqp₂.trans (dvd_mul_left n₂ m₂)), ?_⟩
          exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (NeZero.pos _))
        apply hD p hp_mem
        have hinv_comb : ∀ {a b : ℕ} (hpb : p ∣ b) (hab : Nat.Coprime a b)
            (hcp : Nat.Coprime p (b / p)) (hcpab : Nat.Coprime p (a * b / p)),
            ZMod.castHom hpb (ZMod p) ((invModR hab : (ZMod b)ˣ) : ZMod b) *
              ((invModL hcp : (ZMod p)ˣ) : ZMod p) =
            ((invModL hcpab : (ZMod p)ˣ) : ZMod p) := by
          intro a b hpb hab hcp hcpab
          have hdiv_eq : a * b / p = a * (b / p) := Nat.mul_div_assoc a hpb
          have hmul_a : ZMod.castHom hpb (ZMod p) ((invModR hab : (ZMod b)ˣ) : ZMod b) *
              (a : ZMod p) = 1 := by
            have := congrArg (ZMod.castHom hpb (ZMod p)) (invModR_mul hab)
            simpa only [map_mul, map_natCast, map_one] using this
          have hmul_bp : ((invModL hcp : (ZMod p)ˣ) : ZMod p) * ((b / p : ℕ) : ZMod p) = 1 :=
            invModL_mul hcp
          have hmul_ab : ((invModL hcpab : (ZMod p)ˣ) : ZMod p) * ((a * b / p : ℕ) : ZMod p) = 1 :=
            invModL_mul hcpab
          have hprod : (ZMod.castHom hpb (ZMod p) ((invModR hab : (ZMod b)ˣ) : ZMod b) *
              ((invModL hcp : (ZMod p)ˣ) : ZMod p)) * ((a * b / p : ℕ) : ZMod p) = 1 := by
            rw [hdiv_eq, Nat.cast_mul]
            calc
              _ = (ZMod.castHom hpb (ZMod p) ((invModR hab : (ZMod b)ˣ) : ZMod b) * (a : ZMod p)) *
                  (((invModL hcp : (ZMod p)ˣ) : ZMod p) * ((b / p : ℕ) : ZMod p)) := by ring
              _ = 1 := by rw [hmul_a, hmul_bp, mul_one]
          have hnz : ((a * b / p : ℕ) : ZMod p) ≠ 0 := by
            intro hz
            rw [hz, mul_zero] at hmul_ab
            exact zero_ne_one hmul_ab
          exact mul_right_cancel₀ hnz (hprod.trans hmul_ab.symm)
        simp only [map_mul, map_pow, ← RingHom.comp_apply, ZMod.castHom_comp] at heq ⊢
        rw [mul_assoc, ← mul_pow, hinv_comb hqp₁ hcop₁ hc₁,
            mul_assoc, ← mul_pow, hinv_comb hqp₂ hcop₂ hc₂] at heq
        exact heq
      have hbm := ihm m₁ m₂ hm₁ hm₂ hcovm
        (ZMod.castHom (dvd_mul_right m₁ n₁) (ZMod m₁) t₁ * ((invModL hcop₁ : (ZMod m₁)ˣ) : ZMod m₁) ^ 3)
        (ZMod.castHom (dvd_mul_right m₂ n₂) (ZMod m₂) t₂ * ((invModL hcop₂ : (ZMod m₂)ˣ) : ZMod m₂) ^ 3)
        ((ht₁.map _).mul ((invModL hcop₁).isUnit.pow 3))
        ((ht₂.map _).mul ((invModL hcop₂).isUnit.pow 3))
        (((invModL hcop : (ZMod m)ˣ) : ZMod m) * ZMod.castHom (dvd_mul_right m n) (ZMod m) k₀)
        D hDm
      have hbn := ihn n₁ n₂ hn₁ hn₂ hcovn
        (ZMod.castHom (dvd_mul_left n₁ m₁) (ZMod n₁) t₁ * ((invModR hcop₁ : (ZMod n₁)ˣ) : ZMod n₁) ^ 3)
        (ZMod.castHom (dvd_mul_left n₂ m₂) (ZMod n₂) t₂ * ((invModR hcop₂ : (ZMod n₂)ˣ) : ZMod n₂) ^ 3)
        ((ht₁.map _).mul ((invModR hcop₁).isUnit.pow 3))
        ((ht₂.map _).mul ((invModR hcop₂).isUnit.pow 3))
        (((invModR hcop : (ZMod n)ˣ) : ZMod n) * ZMod.castHom (dvd_mul_left n m) (ZMod n) k₀)
        D hDn
      have hgcd_mul : Nat.gcd (m₁ * n₁) (m₂ * n₂) = Nat.gcd m₁ m₂ * Nat.gcd n₁ n₂ := by
        have hm1n2 : Nat.Coprime m₁ n₂ := (hcop.coprime_dvd_left hm₁).coprime_dvd_right hn₂
        have hn1m2 : Nat.Coprime n₁ m₂ := (hcop.symm.coprime_dvd_left hn₁).coprime_dvd_right hm₂
        rw [hcop₂.gcd_mul (m₁ * n₁), Nat.gcd_comm (m₁ * n₁) m₂, hcop₁.gcd_mul m₂,
          Nat.gcd_comm (m₁ * n₁) n₂, hcop₁.gcd_mul n₂,
          hn1m2.symm.gcd_eq_one, hm1n2.symm.gcd_eq_one, mul_one, one_mul,
          Nat.gcd_comm m₂ m₁, Nat.gcd_comm n₂ n₁]
      have hcop_g : Nat.Coprime (Nat.gcd m₁ m₂) (Nat.gcd n₁ n₂) :=
        (hcop.coprime_dvd_left ((Nat.gcd_dvd_left m₁ m₂).trans hm₁)).coprime_dvd_right
          ((Nat.gcd_dvd_left n₁ n₂).trans hn₁)
      have hIntGcd : Int.gcd D (Nat.gcd (m₁ * n₁) (m₂ * n₂)) =
          Int.gcd D (Nat.gcd m₁ m₂) * Int.gcd D (Nat.gcd n₁ n₂) := by
        simp only [Int.gcd, Int.natAbs_natCast]
        rw [hgcd_mul, hcop_g.gcd_mul]
      refine (mul_le_mul hbm hbn (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [Nat.Coprime.primeFactors_mul hcop,
        card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), pow_add,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        hIntGcd, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      ring

  have hsq_lcm : Squarefree (Nat.lcm r₁ r₂) := by
    have hdiv : Nat.lcm r₁ r₂ ∣ r₁ * r₂ := by
      have := Nat.gcd_mul_lcm r₁ r₂
      exact ⟨Nat.gcd r₁ r₂, by linarith⟩

    have hmul : r₁ * (r₂ / g) = Nat.lcm r₁ r₂ := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ (NeZero.pos r₁)
      have h1 := Nat.gcd_mul_lcm r₁ r₂
      have h2 : g * (r₁ * (r₂ / g)) = g * Nat.lcm r₁ r₂ := by
        calc
          g * (r₁ * (r₂ / g)) = r₁ * (g * (r₂ / g)) := by ring
          _ = r₁ * r₂ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)]
          _ = g * Nat.lcm r₁ r₂ := h1.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    rw [← hmul]
    have hcop_r : Nat.Coprime r₁ (r₂ / g) := by
      refine Nat.coprime_of_dvd fun p hp hpr₁ hpr₂ => ?_
      have hpr₂' : p ∣ r₂ := hpr₂.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂))
      have hpg : p ∣ g := Nat.dvd_gcd hpr₁ hpr₂'
      have hp2 : p * p ∣ r₂ := by
        have := Nat.mul_dvd_mul hpg hpr₂
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)] at this
      exact not_isUnit_of_prime hp (hr₂ p hp2)
    exact (Nat.squarefree_mul hcop_r).mpr ⟨hr₁, hr₂.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂))⟩
  have hcop_slcm : Nat.Coprime s (Nat.lcm r₁ r₂) :=
    (hsr₁.mul_right hsr₂).coprime_dvd_right (by
      have := Nat.gcd_mul_lcm r₁ r₂; exact ⟨Nat.gcd r₁ r₂, by linarith⟩)
  have hsq_M : Squarefree (Nat.lcm r₁ r₂ * s) :=
    (Nat.squarefree_mul hcop_slcm.symm).mpr ⟨hsq_lcm, hs⟩
  have hcov : ∀ p ∈ (Nat.lcm r₁ r₂ * s).primeFactors, p ∣ r₁ * s ∨ p ∣ r₂ * s := by
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hpd := (Nat.mem_primeFactors.mp hp).2.1
    rcases hpp.dvd_mul.mp hpd with hl | hs'
    · have hl' : p ∣ r₁ * r₂ := hl.trans (by
        have := Nat.gcd_mul_lcm r₁ r₂; exact ⟨Nat.gcd r₁ r₂, by linarith⟩)
      rcases hpp.dvd_mul.mp hl' with h1 | h2
      · exact Or.inl (h1.trans (dvd_mul_right r₁ s))
      · exact Or.inr (h2.trans (dvd_mul_right r₂ s))
    · exact Or.inl (hs'.trans (dvd_mul_left s r₁))
  have hgcd_rs : Nat.gcd (r₁ * s) (r₂ * s) = s * g := by
    rw [Nat.gcd_mul_right, mul_comm]
  have hu₁ : IsUnit (a₁ : ZMod (r₁ * s)) := isUnit_intCast_of_coprime ha₁
  have hu₂ : IsUnit (a₂ : ZMod (r₂ * s)) := isUnit_intCast_of_coprime ha₂
  rw [kl3CorrComplete_eq_gen, ← Nat.cast_mul, ← hgcd_rs]
  apply hmain (Nat.lcm r₁ r₂ * s) hsq_M (r₁ * s) (r₂ * s)
    (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s)
    (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s)
    hcov (a₁ : ZMod (r₁ * s)) (a₂ : ZMod (r₂ * s)) hu₁ hu₂
    (k : ZMod (Nat.lcm r₁ r₂ * s)) Δ
  intro p hp hqp₁ hqp₂ hc₁ hc₂ heq
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have : Fact p.Prime := ⟨hpp⟩
  have hpsg : p ∣ s * g := hgcd_rs ▸ Nat.dvd_of_mem_primeFactors hp

  have hfactor₁ : r₁ * s / p = (r₁ / g) * (s * g / p) := by
    have h1 : r₁ * s = (r₁ / g) * (s * g) := by
      calc
        r₁ * s = (r₁ / g * g) * s := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left r₁ r₂)]
        _ = (r₁ / g) * (s * g) := by ring
    rw [h1, Nat.mul_div_assoc _ hpsg]
  have hfactor₂ : r₂ * s / p = (r₂ / g) * (s * g / p) := by
    have h2 : r₂ * s = (r₂ / g) * (s * g) := by
      calc
        r₂ * s = (r₂ / g * g) * s := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right r₁ r₂)]
        _ = (r₂ / g) * (s * g) := by ring
    rw [h2, Nat.mul_div_assoc _ hpsg]
  simp only [map_intCast] at heq

  have h1 := invModL_mul hc₁
  have h2 := invModL_mul hc₂
  have hmul : (a₁ : ZMod p) * ((r₂ * s / p : ℕ) : ZMod p) ^ 3 =
      (a₂ : ZMod p) * ((r₁ * s / p : ℕ) : ZMod p) ^ 3 := by
    have h3 := congrArg (fun z => z * ((r₁ * s / p : ℕ) : ZMod p) ^ 3 *
      ((r₂ * s / p : ℕ) : ZMod p) ^ 3) heq
    have hc1p : (((invModL hc₁ : (ZMod p)ˣ) : ZMod p) * ((r₁ * s / p : ℕ) : ZMod p)) ^ 3 = 1 := by
      rw [h1, one_pow]
    have hc2p : (((invModL hc₂ : (ZMod p)ˣ) : ZMod p) * ((r₂ * s / p : ℕ) : ZMod p)) ^ 3 = 1 := by
      rw [h2, one_pow]
    calc
      (a₁ : ZMod p) * ((r₂ * s / p : ℕ) : ZMod p) ^ 3
        = (a₁ : ZMod p) *
            (((invModL hc₁ : (ZMod p)ˣ) : ZMod p) * ((r₁ * s / p : ℕ) : ZMod p)) ^ 3 *
            ((r₂ * s / p : ℕ) : ZMod p) ^ 3 := by rw [hc1p, mul_one]
      _ = (a₁ : ZMod p) * ((invModL hc₁ : (ZMod p)ˣ) : ZMod p) ^ 3 *
            ((r₁ * s / p : ℕ) : ZMod p) ^ 3 * ((r₂ * s / p : ℕ) : ZMod p) ^ 3 := by ring
      _ = (a₂ : ZMod p) * ((invModL hc₂ : (ZMod p)ˣ) : ZMod p) ^ 3 *
            ((r₁ * s / p : ℕ) : ZMod p) ^ 3 * ((r₂ * s / p : ℕ) : ZMod p) ^ 3 := h3
      _ = (a₂ : ZMod p) *
            (((invModL hc₂ : (ZMod p)ˣ) : ZMod p) * ((r₂ * s / p : ℕ) : ZMod p)) ^ 3 *
            ((r₁ * s / p : ℕ) : ZMod p) ^ 3 := by ring
      _ = (a₂ : ZMod p) * ((r₁ * s / p : ℕ) : ZMod p) ^ 3 := by rw [hc2p, mul_one]
  rw [hfactor₁, hfactor₂, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow] at hmul
  have hsg_nz : ((s * g / p : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hpd : p ∣ s * g / p := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hp2 : p * p ∣ s * g := by
      have := Nat.mul_dvd_mul_left p hpd
      rwa [Nat.mul_div_cancel' hpsg] at this
    have hsq_sg : Squarefree (s * g) :=
      (Nat.squarefree_mul (hsr₁.coprime_dvd_right (Nat.gcd_dvd_left r₁ r₂))).mpr
        ⟨hs, hr₁.squarefree_of_dvd (Nat.gcd_dvd_left r₁ r₂)⟩
    exact not_isUnit_of_prime hpp (hsq_sg p hp2)
  have hcancel : (a₁ : ZMod p) * ((r₂ / g : ℕ) : ZMod p) ^ 3 =
      (a₂ : ZMod p) * ((r₁ / g : ℕ) : ZMod p) ^ 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hsg_nz)
    linear_combination hmul
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Δ, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact sub_eq_zero.mpr hcancel.symm

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor

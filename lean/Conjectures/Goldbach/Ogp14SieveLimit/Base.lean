import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3


/-
Project 14, main.tex (aeb26a667), lines 46–61 and the fixed-level
argument following (2.6). The rank-seven asymptotic is not used.

Unconditional part: fails_iff expresses failure for a single l by a
collision in a bounded list. Translations, including carries in the
coefficients modulo l, make all inhabited fibers equinumerous. The
construction through sieve_polynomials turns the complement of the exact
sieve into solvability of a fixed finite system over each prime field.
This includes all denominator branches and the discriminant check.
limit_of_fixed proves convergence to the infimum, without uniformity in m.

Stage two: root_density and finite_density are unconditional. The latter
uses the cyclic Chebotarev theorem and the Nullstellensatz. restricted_density
allows arbitrary field tests on these finite sets. The last theorem needs
only an algebraic bound on coordinates of division points, not AxReduction.
-/

open Filter Topology WeierstrassCurve Affine
open scoped Classical
noncomputable section
namespace FiniteLevel

section Group
variable {G : Type} [AddCommGroup G] {r l : ℕ} [NeZero l]

abbrev Coeff (r l : ℕ) := Fin r → ZMod l

def value (Q : Fin r → G) (t : Coeff r l × G) : G :=
  (∑ i, (t.1 i).val • Q i) + l • t.2

def onto (Q : Fin r → G) (l : ℕ) : Prop :=
  ∀ z : G, ∃ (a : Fin r → ℤ) (u : G), (∑ i, a i • Q i) + l • u = z

lemma carry (Q : Fin r → G) (a : Fin r → ℤ) (u : G) :
    ∃ v : G, (∑ i, ((a i : ZMod l).val) • Q i) + l • v = (∑ i, a i • Q i) + l • u := by
  have hd (i : Fin r) : (l : ℤ) ∣ a i - ((a i : ZMod l).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  choose b hb using hd
  refine ⟨(∑ i, b i • Q i) + u, ?_⟩
  rw [smul_add, ← add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ l, smul_smul,
    ← hb, ← add_smul, add_sub_cancel]

lemma onto_iff (Q : Fin r → G) : onto Q l ↔ Function.Surjective (value (l := l) Q) := by
  constructor
  · intro h z
    obtain ⟨a, u, rfl⟩ := h z
    obtain ⟨v, hv⟩ := carry (l := l) Q a u
    exact ⟨(fun i => a i, v), hv⟩
  · intro h z
    obtain ⟨⟨a,u⟩, rfl⟩ := h z
    exact ⟨fun i => (a i).val, u, by simp only [value, natCast_zsmul]⟩

lemma translate (Q : Fin r → G) (t : Coeff r l × G) :
    ∃ f : Coeff r l × G → Coeff r l × G, Function.Injective f ∧
      ∀ x, value Q (f x) = value Q x + value Q t := by
  have h (a : Coeff r l) : ∃ v : G,
      (∑ i, ((a + t.1) i).val • Q i) + l • v =
        (∑ i, (a i).val • Q i) + value Q t := by
    obtain ⟨v,hv⟩ := carry (l := l) Q (fun i => (a i).val + ((t.1 i).val : ℤ)) t.2
    refine ⟨v, ?_⟩
    simpa only [value, Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_smul, natCast_zsmul, Finset.sum_add_distrib, add_assoc] using hv
  choose v hv using h
  refine ⟨fun x => (x.1 + t.1, v x.1 + x.2), ?_, ?_⟩
  · rintro ⟨a,u⟩ ⟨b,w⟩ e
    simp only [Prod.mk.injEq, add_left_inj] at e
    obtain ⟨rfl,huw⟩ := e
    exact Prod.ext rfl (add_left_cancel huw)
  · rintro ⟨a,u⟩
    change (∑ i, ((a + t.1) i).val • Q i) + l • (v a + u) =
      ((∑ i, (a i).val • Q i) + l • u) + value Q t
    rw [smul_add, ← add_assoc, hv a, add_right_comm]

/-- Failure is witnessed by a bounded list of distinct solutions of one equation. -/
lemma fails_iff [Finite G] (Q : Fin r → G) :
    ¬ onto Q l ↔ ∃ t : Fin (l ^ r + 1) → Coeff r l × G,
      Function.Injective t ∧ ∀ i, value Q (t i) = 0 := by
  let := Fintype.ofFinite G
  let F := value (l := l) Q
  let K := fun y => {x // F x = y}
  have hcard : ∑ y : G, Fintype.card (K y) = Fintype.card G * l ^ r := by
    rw [← Fintype.card_sigma]
    simpa [Coeff, ZMod.card, mul_comm] using Fintype.card_congr (Equiv.sigmaFiberEquiv F)
  have move (y z : G) (h : ∃ t, F t = z - y) : Fintype.card (K y) ≤ Fintype.card (K z) := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨f,hf,hv⟩ := translate Q t
    have e (x : K y) : F (f x.val) = z := by
      exact (hv _).trans (show F x.val + F t = z by rw [x.property, ht, add_sub_cancel])
    exact Fintype.card_le_of_injective (fun x : K y => (⟨_, e x⟩ : K z))
      (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))
  rw [onto_iff]
  constructor
  · intro h
    change ¬ Function.Surjective F at h
    by_cases big : l ^ r < Fintype.card (K 0)
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (l ^ r + 1)) ≤ Fintype.card (K 0) by simpa using big)
      exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩
    · exfalso
      unfold Function.Surjective at h
      push Not at h
      obtain ⟨z,hz⟩ := h
      have less : ∑ y : G, Fintype.card (K y) < ∑ _y : G, l ^ r := by
        apply Finset.sum_lt_sum
        · intro y _
          by_cases hy : Nonempty (K y)
          · obtain ⟨⟨t,ht⟩⟩ := hy
            obtain ⟨f,hf,hv⟩ := translate Q t
            obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf 0
            have hzero : F 0 = 0 := by simp [F, value]
            have he : F x + y = 0 := by
              rw [← ht, ← hzero]
              exact (hv x).symm.trans (congrArg F hx)
            exact (move y 0 ⟨x, eq_sub_of_add_eq he⟩).trans (le_of_not_gt big)
          · let : IsEmpty (K y) := not_nonempty_iff.mp hy
            simp
        · let : IsEmpty (K z) := ⟨fun x => hz _ x.property⟩
          exact ⟨z, Finset.mem_univ _, by simp only [Fintype.card_eq_zero]; exact pow_pos (NeZero.pos l) r⟩
      simp [hcard] at less
  · rintro ⟨t,ht,he⟩ h
    have big : l ^ r < Fintype.card (K 0) := by
      have hc := Fintype.card_le_of_injective (fun i => (⟨t i,he i⟩ : K 0))
        (fun _ _ eq => ht (congrArg Subtype.val eq))
      simpa using hc
    have less : ∑ _y : G, l ^ r < ∑ y : G, Fintype.card (K y) := by
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ =>
        big.trans_le (move 0 y (h _))
    simp [hcard] at less
end Group

/- Uniform quantifier-free tests. The index i comprises both the prime and
   the input tuple. None of the constants or finite branching bounds depends
   on i. Division is totalized as in a field, including at zero. -/
section Language
variable {A : Type} {p : A → ℕ} [∀ i, Fact (Nat.Prime (p i))]
abbrev Scalar {A : Type} (p : A → ℕ) := ∀ i, ZMod (p i)

inductive Term (V : Scalar p → Prop) : Scalar p → Prop where
  | var {x} : V x → Term V x
  | int (n : ℤ) : Term V (fun _ => n)
  | nat (n : ℕ) : Term V (fun _ => n)
  | zero : Term V (fun _ => 0)
  | two : Term V (fun _ => 2)
  | three : Term V (fun _ => 3)
  | add {x y} : Term V x → Term V y → Term V (fun i => x i + y i)
  | neg {x} : Term V x → Term V (fun i => - x i)
  | sub {x y} : Term V x → Term V y → Term V (fun i => x i - y i)
  | mul {x y} : Term V x → Term V y → Term V (fun i => x i * y i)
  | div {x y} : Term V x → Term V y → Term V (fun i => x i / y i)
  | pow {x} (n : ℕ) : Term V x → Term V (fun i => x i ^ n)
  | branch {x y z w} [∀ i, Decidable (x i = y i)] : Term V x → Term V y → Term V z →
      Term V w → Term V (fun i => if x i = y i then z i else w i)

inductive Test (V : Scalar p → Prop) : (A → Prop) → Prop where
  | eq {x y} : Term V x → Term V y → Test V (fun i => x i = y i)
  | const (b : Prop) : Test V (fun _ => b)
  | neg {b} : Test V b → Test V (fun i => ¬ b i)
  | and {b c} : Test V b → Test V c → Test V (fun i => b i ∧ c i)
  | or {b c} : Test V b → Test V c → Test V (fun i => b i ∨ c i)
  | all {J : Type} [Finite J] {b : J → A → Prop} :
      (∀ j, Test V (b j)) → Test V (fun i => ∀ j, b j i)
  | ex {J : Type} [Finite J] {b : J → A → Prop} :
      (∀ j, Test V (b j)) → Test V (fun i => ∃ j, b j i)

variable {V : Scalar p → Prop}
lemma Test.congr {b c : A → Prop} (h : Test V b) (e : ∀ i, b i ↔ c i) : Test V c :=
  (funext fun i => propext (e i)) ▸ h

lemma Test.cond {b : A → Prop} [∀ i, Decidable (b i)] (h : Test V b)
    {x y : Scalar p} (hx : Term V x) (hy : Term V y) :
    Term V (fun i => if b i then x i else y i) := by
  suffices aux : ∀ b, Test V b → ∀ x y : Scalar p, Term V x → Term V y →
      ∃ z, Term V z ∧ ∀ i, (b i → z i = x i) ∧ (¬ b i → z i = y i) by
    obtain ⟨z,hz,e⟩ := aux b h x y hx hy
    convert hz using 1
    funext i
    split
    · exact ((e i).1 ‹_›).symm
    · exact ((e i).2 ‹_›).symm
  intro c hc
  induction hc with
  | eq hx hy =>
    intro z w hz hw
    refine ⟨_, .branch hx hy hz hw, fun i => ⟨fun e => ite_eq_left e, fun e => ite_eq_right e⟩⟩
  | const d =>
    intro z w hz hw
    by_cases h : d
    · exact ⟨z,hz,by simp [h]⟩
    · exact ⟨w,hw,by simp [h]⟩
  | neg _ ih =>
    intro z w hz hw
    obtain ⟨t,ht,e⟩ := ih w z hw hz
    exact ⟨t,ht,fun i => ⟨(e i).2, fun a => (e i).1 (not_not.mp a)⟩⟩
  | and _ _ ih jh =>
    intro z w hz hw
    obtain ⟨u,hu,e⟩ := jh z w hz hw
    obtain ⟨v,hv,f⟩ := ih u w hu hw
    exact ⟨v,hv,fun i => by specialize e i; specialize f i; dsimp; grind⟩
  | or _ _ ih jh =>
    intro z w hz hw
    obtain ⟨u,hu,e⟩ := jh z w hz hw
    obtain ⟨v,hv,f⟩ := ih z u hz hu
    exact ⟨v,hv,fun i => by specialize e i; specialize f i; dsimp; grind⟩
  | @all J _ d _ ih =>
    intro z w hz hw
    let := Fintype.ofFinite J
    suffices aux : ∀ s : Finset J, ∃ t, Term V t ∧ ∀ i,
        ((∀ j ∈ s, d j i) → t i = z i) ∧ (¬ (∀ j ∈ s, d j i) → t i = w i) by
      simpa using aux Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨z,hz,by simp⟩
    | @insert j s _ hs =>
      obtain ⟨u,hu,e⟩ := hs
      obtain ⟨v,hv,f⟩ := ih j u w hu hw
      refine ⟨v,hv,fun i => ?_⟩
      simp only [Finset.forall_mem_insert]
      specialize e i; specialize f i; grind
  | @ex J _ d _ ih =>
    intro z w hz hw
    let := Fintype.ofFinite J
    suffices aux : ∀ s : Finset J, ∃ t, Term V t ∧ ∀ i,
        ((∃ j ∈ s, d j i) → t i = z i) ∧ (¬ (∃ j ∈ s, d j i) → t i = w i) by
      simpa using aux Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨w,hw,by simp⟩
    | @insert j s _ hs =>
      obtain ⟨u,hu,e⟩ := hs
      obtain ⟨v,hv,f⟩ := ih j z u hz hu
      refine ⟨v,hv,fun i => ?_⟩
      simp only [Finset.exists_mem_insert]
      specialize e i; specialize f i; grind
end Language

abbrev red (W : WeierstrassCurve ℤ) (p : ℕ) := (W.map (Int.castRingHom (ZMod p))).toAffine
abbrev Pt (W : WeierstrassCurve ℤ) (p : ℕ) := (red W p).Point
abbrev Curve (W : WeierstrassCurve ℤ) := (W.map (Int.castRingHom ℚ)).toAffine

def px {F : Type} [Field F] {R : Affine F} : R.Point → F
  | .zero => 0
  | .some x _ _ => x

def py {F : Type} [Field F] {R : Affine F} : R.Point → F
  | .zero => 0
  | .some _ y _ => y

def mkPt {F : Type} [Field F] (R : Affine F) (x y : F) : R.Point :=
  if h : R.Nonsingular x y then .some x y h else 0

lemma point_eq {F : Type} [Field F] {R : Affine F} (P Q : R.Point) :
    P = Q ↔ ((P = 0 ↔ Q = 0) ∧ px P = px Q ∧ py P = py Q) := by
  cases P <;> cases Q <;> simp [px, py, Point.zero_def]

lemma add_formula {F : Type} [Field F] [DecidableEq F] {R : Affine F} (P Q : R.Point) :
    P + Q = if P = 0 then Q else if Q = 0 then P else
      if px P = px Q ∧ py P = R.negY (px Q) (py Q) then 0 else
      let s := R.slope (px P) (px Q) (py P) (py Q)
      mkPt R (R.addX (px P) (px Q) s) (R.addY (px P) (px Q) (py P) s) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    cases Q with
    | zero => simp [← Point.zero_def, Point.some_ne_zero]
    | some a b g =>
      simp only [Point.some_ne_zero, ite_false]
      by_cases e : x = a ∧ y = R.negY a b
      · erw [ite_eq_left e]; exact Point.add_of_Y_eq e.1 e.2
      · erw [ite_eq_right e, Point.add_some e]
        unfold mkPt
        erw [dite_eq_left (nonsingular_add h g e)]
        rfl

section Uniform
variable {A : Type} {p : A → ℕ} [∀ i, Fact (Nat.Prime (p i))]
  {V : Scalar p → Prop} {W : WeierstrassCurve ℤ}

structure Good (V : Scalar p → Prop) (P : ∀ i, Pt W (p i)) : Prop where
  z : Test V (fun i => P i = 0)
  x : Term V (fun i => px (P i))
  y : Term V (fun i => py (P i))

lemma Good.zero : Good (W := W) V (fun _ => 0) :=
  ⟨(Test.const True).congr (fun _ => by simp), .zero, .zero⟩

lemma Test.iff {b c : A → Prop} (hb : Test V b) (hc : Test V c) :
    Test V (fun i => b i ↔ c i) :=
  ((hb.and hc).or (hb.neg.and hc.neg)).congr fun _ => by tauto

lemma Good.eq {P Q : ∀ i, Pt W (p i)} (h : Good V P) (k : Good V Q) :
    Test V (fun i => P i = Q i) :=
  ((h.z.iff k.z).and ((Test.eq h.x k.x).and (.eq h.y k.y))).congr fun _ => (point_eq ..).symm

lemma Good.cond {P Q : ∀ i, Pt W (p i)} {b : A → Prop} [∀ i, Decidable (b i)]
    (hb : Test V b) (h : Good V P) (k : Good V Q) :
    Good V (fun i => if b i then P i else Q i) := by
  constructor
  · apply ((hb.and h.z).or (hb.neg.and k.z)).congr
    intro i; split <;> simp_all
  · simpa only [apply_ite px] using hb.cond h.x k.x
  · simpa only [apply_ite py] using hb.cond h.y k.y

lemma nonsing {x y : Scalar p} (hx : Term V x) (hy : Term V y) :
    Test V (fun i => (red W (p i)).Nonsingular (x i) (y i)) := by
  simp only [nonsingular_iff, equation_iff]
  have h1 : Term V (fun i => (red W (p i)).a₁) := .int W.a₁
  have h2 : Term V (fun i => (red W (p i)).a₂) := .int W.a₂
  have h3 : Term V (fun i => (red W (p i)).a₃) := .int W.a₃
  have h4 : Term V (fun i => (red W (p i)).a₄) := .int W.a₄
  have h6 : Term V (fun i => (red W (p i)).a₆) := .int W.a₆
  exact .and (.eq (((hy.pow 2).add ((h1.mul hx).mul hy)).add (h3.mul hy))
    ((((hx.pow 3).add (h2.mul (hx.pow 2))).add (h4.mul hx)).add h6))
    (.or (.neg (.eq (h1.mul hy) (((Term.three.mul (hx.pow 2)).add
      ((Term.two.mul h2).mul hx)).add h4))) (.neg (.eq hy ((hy.neg.sub (h1.mul hx)).sub h3))))

lemma goodMk {x y : Scalar p} (hx : Term V x) (hy : Term V y) :
    Good (W := W) V (fun i => mkPt (red W (p i)) (x i) (y i)) := by
  have h := nonsing (W := W) hx hy
  constructor
  · apply h.neg.congr
    intro i
    unfold mkPt; split <;> simp_all [Point.some_ne_zero]
  · convert h.cond hx .zero using 1
    funext i; unfold mkPt; split <;> simp_all [px]
  · convert h.cond hy .zero using 1
    funext i; unfold mkPt; split <;> simp_all [py]

lemma Good.add {P Q : ∀ i, Pt W (p i)} (h : Good V P) (k : Good V Q) :
    Good V (fun i => P i + Q i) := by
  have h1 : Term V (fun i => (red W (p i)).a₁) := .int W.a₁
  have h2 : Term V (fun i => (red W (p i)).a₂) := .int W.a₂
  have h3 : Term V (fun i => (red W (p i)).a₃) := .int W.a₃
  have h4 : Term V (fun i => (red W (p i)).a₄) := .int W.a₄
  have hn {U : ∀ i, Pt W (p i)} (u : Good V U) :
      Term V (fun i => (red W (p i)).negY (px (U i)) (py (U i))) :=
    (u.y.neg.sub (h1.mul u.x)).sub h3
  have hs : Term V (fun i => (red W (p i)).slope (px (P i)) (px (Q i)) (py (P i)) (py (Q i))) := by
    unfold Affine.slope
    exact .branch h.x k.x (.branch h.y (hn k) .zero
      (((((Term.three.mul (h.x.pow 2)).add ((Term.two.mul h2).mul h.x)).add h4).sub
        (h1.mul h.y)).div (h.y.sub (hn h)))) ((h.y.sub k.y).div (h.x.sub k.x))
  have ax := ((((hs.pow 2).add (h1.mul hs)).sub h2).sub h.x).sub k.x
  have ay := ((((hs.mul (ax.sub h.x)).add h.y).neg).sub (h1.mul ax)).sub h3
  simp_rw [add_formula]
  exact Good.cond h.z k (Good.cond k.z h (Good.cond
    ((Test.eq h.x k.x).and (.eq h.y (hn k))) Good.zero (goodMk ax ay)))

lemma Good.smul {P : ∀ i, Pt W (p i)} (h : Good V P) (n : ℕ) :
    Good V (fun i => n • P i) := by
  induction n with
  | zero => simpa using (Good.zero (V := V) (W := W))
  | succ n ih => simpa only [succ_nsmul] using ih.add h

lemma goodSum {J : Type} [Fintype J] {P : J → ∀ i, Pt W (p i)} (h : ∀ j, Good V (P j)) :
    Good V (fun i => ∑ j, P j i) := by
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Good.zero (V := V) (W := W))
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih
end Uniform

section Reduction
variable {W : WeierstrassCurve ℤ} {r : ℕ}

def reduces (P : (Curve W).Point) {p : ℕ} [Fact p.Prime] (Q : Pt W p) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ (x y : ℚ) (h : (Curve W).Nonsingular x y),
    P = Point.some x y h ∧
    ((p ∣ x.den ∧ Q = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
      ∃ h' : (red W p).Nonsingular (x : ZMod p) (y : ZMod p), Q = Point.some _ _ h'))

def pass (P : Fin r → (Curve W).Point) (m p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red W p).Δ ≠ 0 ∧ ∃ Q : Fin r → Pt W p,
      (∀ i, reduces (P i) (Q i)) ∧ ∀ l : ℕ, l.Prime → l ≤ m → onto Q l

def canonical (p : ℕ) [Fact p.Prime] : (Curve W).Point → Pt W p
  | .zero => 0
  | .some x y _ => if p ∣ x.den then 0 else mkPt (red W p) x y

def valid (p : ℕ) [Fact p.Prime] : (Curve W).Point → Prop
  | .zero => True
  | .some x y _ => p ∣ x.den ∨ (¬ p ∣ y.den ∧ (red W p).Nonsingular (x : ZMod p) (y : ZMod p))

lemma reduces_iff {p : ℕ} [Fact p.Prime] (P : (Curve W).Point) (Q : Pt W p) :
    reduces P Q ↔ valid p P ∧ Q = canonical p P := by
  cases P with
  | zero => simp [reduces, valid, canonical, Point.zero_def]
  | some x y h =>
    constructor
    · rintro (⟨e,_⟩ | ⟨a,b,g,e,u⟩)
      · exact (Point.some_ne_zero _ e).elim
      obtain ⟨rfl,rfl⟩ := Point.some.inj e
      rcases u with ⟨d,rfl⟩ | ⟨d,dy,hy,rfl⟩
      · exact ⟨Or.inl d, by simp [canonical,d]⟩
      · exact ⟨Or.inr ⟨dy,hy⟩, by simp [canonical,d,mkPt,hy]⟩
    · rintro ⟨hv,rfl⟩
      refine Or.inr ⟨x,y,h,rfl,?_⟩
      by_cases d : p ∣ x.den
      · exact Or.inl ⟨d, by simp [canonical,d]⟩
      · obtain ⟨dy,hy⟩ := Or.resolve_left hv d
        exact Or.inr ⟨d,dy,hy, by simp [canonical,d,mkPt,hy]⟩

lemma pass_iff (P : Fin r → (Curve W).Point) (m p : ℕ) [hp : Fact p.Prime] :
    pass P m p ↔ (red W p).Δ ≠ 0 ∧ (∀ j, valid p (P j)) ∧
      ∀ l : ℕ, l.Prime → l ≤ m → onto (fun j => canonical p (P j)) l := by
  constructor
  · rintro ⟨_, hd, Q, hQ, all⟩
    have e : Q = fun j => canonical p (P j) := funext fun j => ((reduces_iff ..).mp (hQ j)).2
    exact ⟨hd,fun j => ((reduces_iff ..).mp (hQ j)).1, e ▸ all⟩
  · rintro ⟨hd,hv,all⟩
    exact ⟨hp.out,hd,_,fun j => (reduces_iff ..).mpr ⟨hv j,rfl⟩, all⟩

variable {A : Type} {p : A → ℕ} [∀ i, Fact (Nat.Prime (p i))] {V : Scalar p → Prop}

lemma termRat (x : ℚ) : Term V (fun i => (x : ZMod (p i))) := by
  simp only [Rat.cast_def]; exact .div (.int _) (.nat _)

lemma testDvd (n : ℕ) : Test V (fun i => p i ∣ n) :=
  (Test.eq (Term.nat n) .zero).congr fun _ => ZMod.natCast_eq_zero_iff ..

lemma testValid (P : (Curve W).Point) : Test V (fun i => valid (p i) P) := by
  cases P with
  | zero => exact .const True
  | some x y _ =>
    exact (testDvd x.den).or ((testDvd y.den).neg.and (nonsing (W := W) (termRat x) (termRat y)))

lemma goodCan (P : (Curve W).Point) : Good V (fun i => canonical (p i) P) := by
  cases P with
  | zero => exact Good.zero
  | some x y _ =>
    exact Good.cond (testDvd x.den) Good.zero (goodMk (termRat x) (termRat y))

lemma testDelta : Test V (fun i => (red W (p i)).Δ = 0) := by
  simp only [red, WeierstrassCurve.toAffine, WeierstrassCurve.map_Δ]
  exact .eq (.int W.Δ) .zero
end Reduction

/- The failure test needs only three coordinates per point. The first
   distinguishes the point at infinity, even when (0,0) is on the curve. -/
section Witness
abbrev Input (J : Type) := Σ p : Nat.Primes, J → ZMod p.val
abbrev primeOf {J : Type} (i : Input J) : ℕ := i.1.val
instance inputFact {J : Type} (i : Input J) : Fact (primeOf i).Prime := ⟨i.1.property⟩

def coord (J : Type) (x : Scalar (@primeOf J)) : Prop := ∃ j : J, x = fun i => i.2 j

abbrev Small (m : ℕ) := {l : Fin (m+1) // l.val.Prime}
abbrev ell {m : ℕ} (s : Small m) := s.val.val
abbrev Row (r : ℕ) {m : ℕ} (s : Small m) := Fin (ell s ^ r + 1)
abbrev Slots (r m : ℕ) := (Σ s : Small m, Row r s) × Fin 3
instance ellNZ {m : ℕ} (s : Small m) : NeZero (ell s) := ⟨s.property.ne_zero⟩

def decode (W : WeierstrassCurve ℤ) {p : ℕ} [Fact p.Prime] (v : Fin 3 → ZMod p) : Pt W p :=
  if v 0 = 0 then 0 else mkPt (red W p) (v 1) (v 2)

lemma decode_onto (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    Function.Surjective (decode (p := p) W) := by
  rintro (_ | ⟨x,y,h⟩)
  · exact ⟨fun _ => 0, by simp [decode, Point.zero_def]⟩
  · exact ⟨![1,x,y], by simp [decode, mkPt,h]⟩

def readPt (W : WeierstrassCurve ℤ) {r m : ℕ} (s : Small m) (j : Row r s)
    (i : Input (Slots r m)) : Pt W (primeOf i) :=
  decode W (fun k => i.2 (⟨s,j⟩, k))

lemma readGood (W : WeierstrassCurve ℤ) {r m : ℕ} (s : Small m) (j : Row r s) :
    Good (coord (Slots r m)) (readPt W s j) := by
  have t (k : Fin 3) : Term (coord (Slots r m)) (fun i => i.2 (⟨s,j⟩, k)) :=
    .var ⟨_,rfl⟩
  exact Good.cond (Test.eq (t 0) .zero) Good.zero (goodMk (t 1) (t 2))

lemma read_onto (W : WeierstrassCurve ℤ) {r m : ℕ} (s : Small m) (p : Nat.Primes)
    (U : Row r s → Pt W p.val) :
    ∃ x : Slots r m → ZMod p.val, ∀ j, readPt W s j ⟨p,x⟩ = U j := by
  let : Fact p.val.Prime := ⟨p.property⟩
  choose v hv using fun j => decode_onto W p.val (U j)
  have hi : Function.Injective (fun j : Row r s => (⟨s,j⟩ : Σ t : Small m, Row r t)) := by
    intro j k h; simpa using h
  let f := fun j : Row r s => (⟨s,j⟩ : Σ t : Small m, Row r t)
  refine ⟨fun a => Function.extend f v (fun _ => 0) a.1 a.2, fun j => ?_⟩
  change decode W (Function.extend f v (fun _ => 0) (f j)) = U j
  rw [hi.extend_apply, hv]

variable {W : WeierstrassCurve ℤ} {r m : ℕ}

def witness (P : Fin r → (Curve W).Point) (s : Small m) (a : Row r s → Coeff r (ell s))
    (i : Input (Slots r m)) : Prop :=
  Function.Injective (fun j => (a j, readPt W s j i)) ∧
    ∀ j, value (fun k => canonical (primeOf i) (P k)) (a j,readPt W s j i) = 0

lemma testWitness (P : Fin r → (Curve W).Point) (s : Small m) (a : Row r s → Coeff r (ell s)) :
    Test (coord (Slots r m)) (witness P s a) := by
  apply Test.and
  · apply Test.all; intro j
    apply Test.all; intro k
    apply ((Test.const (a j = a k)).and ((readGood W s j).eq (readGood W s k))).neg.or
      (Test.const (j = k)) |>.congr
    intro i; simp only [Prod.mk.injEq]; tauto
  · apply Test.all; intro j
    have h (k : Fin r) := (goodCan (V := coord (Slots r m)) (P k)).smul (a j k).val
    exact ((goodSum h).add ((readGood W s j).smul (ell s))).z

def bad (P : Fin r → (Curve W).Point) (m : ℕ) (i : Input (Slots r m)) : Prop :=
  (red W (primeOf i)).Δ = 0 ∨ ¬ (∀ j, valid (primeOf i) (P j)) ∨
    ∃ s : Small m, ∃ a, witness P s a i

lemma testBad (P : Fin r → (Curve W).Point) (m : ℕ) : Test (coord (Slots r m)) (bad P m) :=
  .or testDelta (.or (.neg (.all fun j => testValid (P j)))
    (.ex fun s => .ex fun a => testWitness P s a))

lemma ptFinite (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] : Finite (Pt W p) :=
  Finite.of_surjective _ (decode_onto W p)

lemma bad_iff (P : Fin r → (Curve W).Point) (m : ℕ) (p : Nat.Primes) :
    (∃ x, bad P m ⟨p,x⟩) ↔ ¬ pass P m p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Finite (Pt W p.val) := ptFinite W p.val
  rw [pass_iff]
  constructor
  · rintro ⟨x,hd | hv | ⟨s,a,hi,he⟩⟩ ⟨d,v,h⟩
    · exact d hd
    · exact hv v
    · exact (fails_iff (l := ell s) _).mpr ⟨_,hi,he⟩ (h _ s.property (Nat.le_of_lt_succ s.val.isLt))
  · intro h
    by_cases d : (red W p.val).Δ = 0
    · exact ⟨0, Or.inl d⟩
    by_cases v : ∀ j, valid p.val (P j)
    · have hf : ¬ ∀ l : ℕ, l.Prime → l ≤ m → onto (fun j => canonical p.val (P j)) l :=
        fun u => h ⟨d,v,u⟩
      push Not at hf
      obtain ⟨l,hl,hm,hn⟩ := hf
      let s : Small m := ⟨⟨l,Nat.lt_succ_of_le hm⟩,hl⟩
      let : NeZero l := ⟨hl.ne_zero⟩
      obtain ⟨t,ht,he⟩ := (fails_iff (l := ell s) _).mp hn
      obtain ⟨x,hx⟩ := read_onto W s p (fun j => (t j).2)
      refine ⟨x, Or.inr (Or.inr ⟨s,fun j => (t j).1, ?_⟩)⟩
      unfold witness
      simp only [hx, Prod.mk.eta]
      exact ⟨ht,he⟩
    · exact ⟨0, Or.inr (Or.inl v)⟩
end Witness

open Finset

def primesTo (X : ℕ) := (Icc 2 X).filter Nat.Prime

def ratio (T : ℕ → Prop) (X : ℕ) : ℝ :=
  (((primesTo X).filter T).card : ℝ) / (primesTo X).card

def HasDensity (T : ℕ → Prop) : Prop := ∃ d : ℝ, Tendsto (ratio T) atTop (𝓝 d)

lemma complement {T U : ℕ → Prop} (e : ∀ p : Nat.Primes, U p.val ↔ ¬ T p.val)
    (h : HasDensity U) : HasDensity T := by
  obtain ⟨d,hd⟩ := h
  refine ⟨1-d, (tendsto_const_nhds.sub hd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hpos : 0 < (primesTo X).card := card_pos.mpr
    ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hX⟩, Nat.prime_two⟩⟩
  have eq : (primesTo X).filter U = (primesTo X).filter (fun p => ¬ T p) := by
    apply filter_congr
    exact fun p hp => e ⟨p,(mem_filter.mp hp).2⟩
  have count := card_filter_add_card_filter_not (s := primesTo X) T
  change 1 - ratio U X = ratio T X
  unfold ratio
  rw [eq, sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, count, div_self]
  exact_mod_cast hpos.ne'

lemma ratio_mem (T : ℕ → Prop) (X : ℕ) : ratio T X ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ratio
  constructor
  · positivity
  · by_cases h : (primesTo X).card = 0
    · simp [h]
    · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h), one_mul]
      exact_mod_cast card_filter_le _ _

lemma limit_of_fixed (T : ℕ → ℕ → Prop)
    (decr : ∀ m n, m ≤ n → ∀ p, T n p → T m p) (fixed : ∀ m, HasDensity (T m)) :
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Tendsto (ratio (T m)) atTop (𝓝 (d m))) ∧
      Tendsto d atTop (𝓝 D) ∧ 0 ≤ D ∧ D ≤ 1 := by
  unfold HasDensity at fixed
  choose d hd using fixed
  have hm (m) : d m ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hd m) (Eventually.of_forall (ratio_mem _))
  have anti : Antitone d := by
    intro m n mn
    apply le_of_tendsto_of_tendsto (hd n) (hd m)
    refine Eventually.of_forall (fun X => div_le_div_of_nonneg_right ?_ (by positivity))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, decr m n mn _ ht⟩
  have lower : BddBelow (Set.range d) := ⟨0,by rintro _ ⟨m,rfl⟩; exact (hm m).1⟩
  have lim := tendsto_atTop_ciInf anti lower
  exact ⟨d,_,hd,lim,isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall hm)⟩

/-- A prime property obtained by existential projection of a single uniform test. -/
def projection {J : Type} (b : Input J → Prop) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, ∃ x, b ⟨⟨p,hp⟩,x⟩

def ExistentialDensity : Prop := ∀ (J : Type) [Finite J] (b : Input J → Prop),
    Test (coord J) b → HasDensity (projection b)

lemma fixed_density (density : ExistentialDensity) {W : WeierstrassCurve ℤ} {r : ℕ}
    (P : Fin r → (Curve W).Point) (m : ℕ) : HasDensity (pass P m) := by
  apply complement _ (density _ _ (testBad P m))
  intro p
  rw [← bad_iff]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨p.property,h⟩⟩

lemma nested {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)
    (m n : ℕ) (mn : m ≤ n) (p : ℕ) : pass P n p → pass P m p := by
  rintro ⟨hp,hd,Q,hQ,h⟩
  exact ⟨hp,hd,Q,hQ,fun l hl hm => h l hl (hm.trans mn)⟩

/- Compile the field tests into ordinary polynomial equations over ℤ.
   A wire is named by the function it computes, so sharing wires needs
   no renaming. Only finitely many names occur in any given system. -/
section Compile
open MvPolynomial
variable {J : Type}
abbrev Wire (J : Type) := Scalar (@primeOf J)
abbrev Assignment (i : Input J) := Wire J → ZMod (primeOf i)
abbrev Poly (J : Type) := MvPolynomial (Wire J) ℤ

def Models (s : Finset (Poly J)) (i : Input J) (v : Assignment i) : Prop :=
  ∀ q ∈ s, aeval v q = 0

def Agrees (i : Input J) (v : Assignment i) : Prop := ∀ x, coord J x → v x = x i

def Forces (P : ∀ i : Input J, Assignment i → Prop) : Prop :=
  ∃ s : Finset (Poly J), (∀ i, Models s i (fun x => x i)) ∧
    ∀ i v, Agrees i v → Models s i v → P i v

def Computes (x : Wire J) : Prop := Forces (fun i v => v x = x i)

lemma Forces.imp {P Q : ∀ i : Input J, Assignment i → Prop} (h : Forces P)
    (f : ∀ i v, P i v → Q i v) : Forces Q := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,fun i v e h' => f i v (h i v e h')⟩

lemma Forces.and {P Q : ∀ i : Input J, Assignment i → Prop} (hp : Forces P) (hq : Forces Q) :
    Forces (fun i v => P i v ∧ Q i v) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,k⟩ := hq
  refine ⟨s ∪ t,fun i q hq => ?_,fun i v e hv => ?_⟩
  · exact (mem_union.mp hq).elim (hs i q) (ht i q)
  · exact ⟨h i v e (fun q hq => hv q (mem_union_left _ hq)),
      k i v e (fun q hq => hv q (mem_union_right _ hq))⟩

lemma equation (q : Poly J) (h : ∀ i : Input J, aeval (fun x : Wire J => x i) q = 0) :
    Forces (fun _ v => aeval v q = 0) := by
  refine ⟨{q},?_,fun _ _ _ hv => hv q (mem_singleton_self _)⟩
  intro i a ha; rw [mem_singleton.mp ha]; exact h i

lemma gate (x : Wire J) (q : Poly J) (h : ∀ i : Input J, aeval (fun y : Wire J => y i) q = x i) :
    Forces (fun _ v => v x = aeval v q) := by
  apply (equation (X x - q) (fun i => by simp [h])).imp
  intro i v hv
  simpa [sub_eq_zero] using hv

lemma compute_div {x y : Wire J} (hx : Computes x) (hy : Computes y) :
    Computes (fun i => x i / y i) := by
  let z : Wire J := fun i => x i / y i
  let w : Wire J := fun i => (y i)⁻¹
  have g := equation (J := J) (X y * (X x - X y * X z)) (fun i => by
    by_cases e : y i = 0
    · simp [e]
    · simp [z,mul_div_cancel₀ _ e])
  have k := equation (J := J) ((1 - X y * X w) * X z) (fun i => by
    by_cases e : y i = 0 <;> simp [e,w,z])
  apply (Forces.and (Forces.and hx hy) (g.and k)).imp
  rintro i v ⟨⟨ex,ey⟩,hg,hk⟩
  simp only [map_mul, map_sub, map_one, aeval_X, ex, ey] at hg hk
  by_cases e : y i = 0
  · simpa [e,show (fun i => x i / y i : Wire J) = z from rfl] using hk
  · exact (eq_div_iff e).mpr (by rw [mul_comm]; exact (sub_eq_zero.mp
      ((mul_eq_zero.mp hg).resolve_left e)).symm)

lemma compute_branch {x y z w : Wire J} [∀ i, Decidable (x i = y i)]
    (hx : Computes x) (hy : Computes y) (hz : Computes z) (hw : Computes w) :
    Computes (fun i => if x i = y i then z i else w i) := by
  let t : Wire J := fun i => if x i = y i then z i else w i
  let u : Wire J := fun i => (x i - y i)⁻¹
  have g := equation (J := J) ((X x - X y) * (X t - X w)) (fun i => by
    by_cases e : x i = y i <;> simp [e,t])
  have k := equation (J := J) ((1 - (X x - X y) * X u) * (X t - X z)) (fun i => by
    by_cases e : x i = y i
    · simp [e,t]
    · simp [u, sub_ne_zero.mpr e])
  apply (Forces.and (Forces.and hx hy) (Forces.and (Forces.and hz hw) (g.and k))).imp
  rintro i v ⟨⟨ex,ey⟩,⟨ez,ew⟩,hg,hk⟩
  simp only [map_mul, map_sub, map_one, aeval_X, ex, ey, ez, ew] at hg hk
  change v t = if x i = y i then z i else w i
  split
  next e => simpa [e, sub_eq_zero] using hk
  next e => exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr e))

lemma computes_term {x : Wire J} (h : Term (coord J) x) : Computes x := by
  induction h with
  | var h => exact ⟨∅, by simp [Models], fun _ _ e _ => e _ h⟩
  | int n => simpa [Computes] using gate (J := J) (fun _ => n) (C n) (by simp)
  | nat n => simpa [Computes] using gate (J := J) (fun _ => n) (n : Poly J) (by simp)
  | zero => simpa [Computes] using gate (J := J) (fun _ => 0) 0 (by simp)
  | two => simpa [Computes] using gate (J := J) (fun _ => 2) 2 (by simp)
  | three => simpa [Computes] using gate (J := J) (fun _ => 3) 3 (by simp)
  | @neg x _ ih =>
    apply (Forces.and ih (gate (fun i => - x i) (-X x) (by simp))).imp
    rintro i v ⟨h,e⟩; simpa [h] using e
  | @pow x n _ ih =>
    apply (Forces.and ih (gate (fun i => x i ^ n) (X x ^ n) (by simp))).imp
    rintro i v ⟨h,e⟩; simpa [h] using e
  | @add x y _ _ a b =>
    apply (Forces.and (Forces.and a b) (gate (fun i => x i + y i) (X x + X y) (by simp))).imp
    rintro i v ⟨⟨h,k⟩,e⟩; simpa [h,k] using e
  | @sub x y _ _ a b =>
    apply (Forces.and (Forces.and a b) (gate (fun i => x i - y i) (X x - X y) (by simp))).imp
    rintro i v ⟨⟨h,k⟩,e⟩; simpa [h,k] using e
  | @mul x y _ _ a b =>
    apply (Forces.and (Forces.and a b) (gate (fun i => x i * y i) (X x * X y) (by simp))).imp
    rintro i v ⟨⟨h,k⟩,e⟩; simpa [h,k] using e
  | div _ _ a b => exact compute_div a b
  | branch _ _ _ _ a b c d => exact compute_branch a b c d
end Compile

section Systems
open MvPolynomial

def Soluble {I : Type} (S : Finset (MvPolynomial I ℤ)) (p : ℕ) : Prop :=
  ∃ v : I → ZMod p, ∀ q ∈ S, aeval v q = 0

/-- The only arithmetic input in the reduction: the spectrum of a fixed
    finite system of integral polynomial equations has relative natural
    density among the rational primes. -/
def PrimeFieldPointDensity : Prop :=
  ∀ (I : Type) [Finite I] (S : Finset (MvPolynomial I ℤ)), HasDensity (Soluble S)

lemma finite_variables {I : Type} (S : Finset (MvPolynomial I ℤ)) :
    ∃ (J : Type) (_ : Finite J) (T : Finset (MvPolynomial J ℤ)), Soluble S = Soluble T := by
  let U : Finset I := S.biUnion vars
  let f : U → I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have aux (q : S) : ∃ g : MvPolynomial U ℤ, rename f g = q.val := by
    apply exists_rename_eq_of_vars_subset_range _ _ hf
    intro i hi
    exact ⟨⟨i, mem_biUnion.mpr ⟨q.val, q.property,hi⟩⟩,rfl⟩
  choose g hg using aux
  refine ⟨U,inferInstance,Finset.univ.image g,?_⟩
  funext p
  apply propext
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v ∘ f,?_⟩
    intro q hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hq
    rw [← aeval_rename,hg]; exact hv _ a.property
  · rintro ⟨v,hv⟩
    let w := Function.extend f v (fun _ => 0)
    have e : w ∘ f = v := funext fun a => hf.extend_apply v (fun _ => 0) a
    refine ⟨w,fun q hq => ?_⟩
    have h := hg ⟨q,hq⟩
    change rename f _ = q at h
    rw [← h, aeval_rename, e]
    exact hv _ (mem_image_of_mem _ (mem_univ _))

lemma compile_test {J : Type} {b : Input J → Prop} (hb : Test (coord J) b) :
    ∃ S : Finset (Poly J), ∀ p : Nat.Primes, projection b p.val ↔ Soluble S p.val := by
  let t : Wire J := fun i => if b i then 0 else (1 : ℕ)
  have ht : Term (coord J) t := hb.cond .zero (.nat 1)
  obtain ⟨s,good,force⟩ := computes_term ht
  refine ⟨insert (X t) s, fun p => ?_⟩
  constructor
  · rintro ⟨hp,x,hx⟩
    let i : Input J := ⟨p,x⟩
    have hi : b i := hx
    refine ⟨fun y => y i,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | h
    · rw [aeval_X]; exact ite_eq_left hi
    · exact good i q h
  · rintro ⟨v,hv⟩
    let i : Input J := ⟨p, fun j => v (fun a => a.2 j)⟩
    have agree : Agrees i v := by
      rintro x ⟨j,rfl⟩; rfl
    have val := force i v agree (fun q hq => hv q (mem_insert_of_mem hq))
    have zero : v t = 0 := by simpa using hv (X t) (mem_insert_self ..)
    have hi : b i := by
      by_contra he
      have h : t i = 0 := val.symm.trans zero
      apply p.property.not_dvd_one
      apply (ZMod.natCast_eq_zero_iff 1 p.val).mp
      unfold t at h
      rw [ite_eq_right he] at h
      exact h
    exact ⟨p.property,i.2,hi⟩

lemma density_of_systems (h : PrimeFieldPointDensity) : ExistentialDensity := by
  intro J _ b hb
  obtain ⟨S,e⟩ := compile_test hb
  obtain ⟨K,hK,T,he⟩ := finite_variables S
  have hd : HasDensity (Soluble S) := he.symm ▸ h K T
  obtain ⟨d,hd⟩ := hd
  refine ⟨d,hd.congr' (Eventually.of_forall fun X => ?_)⟩
  have eq : (primesTo X).filter (Soluble S) = (primesTo X).filter (projection b) := by
    apply filter_congr
    exact fun p hp => (e ⟨p,(mem_filter.mp hp).2⟩).symm
  unfold ratio
  rw [eq]
end Systems

/- A second route to the arithmetic input. A Boolean combination of root
   tests is a finite decision tree. Only densities of single root tests
   are needed: a union of two is the root test for the product. -/
section Arithmetic

def Root (f : Polynomial ℤ) (p : ℕ) : Prop := ∃ x : ZMod p, Polynomial.aeval x f = 0

inductive RootTree : (ℕ → Prop) → Prop where
  | yes : RootTree (fun _ => True)
  | no : RootTree (fun _ => False)
  | branch (f : Polynomial ℤ) {b c : ℕ → Prop} : RootTree b → RootTree c →
      RootTree (fun p => if Root f p then b p else c p)

def AxReduction : Prop := ∀ (I : Type) [Finite I] (S : Finset (MvPolynomial I ℤ)),
  ∃ b, RootTree b ∧ ∀ p : Nat.Primes, Soluble S p.val ↔ b p.val

def RootDensity : Prop := ∀ f : Polynomial ℤ, HasDensity (Root f)

lemma prime_congr {B C : ℕ → Prop} (e : ∀ p : Nat.Primes, B p.val ↔ C p.val)
    (h : HasDensity B) : HasDensity C := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,hd.congr' (Eventually.of_forall fun X => ?_)⟩
  have eq : (primesTo X).filter B = (primesTo X).filter C := by
    apply filter_congr
    exact fun p hp => e ⟨p,(mem_filter.mp hp).2⟩
  unfold ratio; rw [eq]

lemma root_mul (f g : Polynomial ℤ) (p : Nat.Primes) :
    Root (f*g) p.val ↔ Root f p.val ∨ Root g p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  unfold Root
  simp only [map_mul, mul_eq_zero, exists_or]

lemma ratio_four (A B C D : ℕ → Prop)
    (he : ∀ p : Nat.Primes, ((if A p.val then 1 else 0) : ℝ) =
      (if B p.val then 1 else 0) - (if C p.val then 1 else 0) + (if D p.val then 1 else 0))
    (hb : HasDensity B) (hc : HasDensity C) (hd : HasDensity D) : HasDensity A := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  refine ⟨b-c+d, ((hb.sub hc).add hd).congr' (Eventually.of_forall fun X => ?_)⟩
  have count (T : ℕ → Prop) : (((primesTo X).filter T).card : ℝ) =
      ∑ p ∈ primesTo X, if T p then (1 : ℝ) else 0 := by
    rw [← sum_filter]; simp
  change ratio B X - ratio C X + ratio D X = ratio A X
  unfold ratio
  rw [← sub_div, ← add_div, count A, count B, count C, count D, ← sum_sub_distrib,
      ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p hp => (he ⟨p,(mem_filter.mp hp).2⟩).symm

lemma tree_density_aux (h : RootDensity) {B : ℕ → Prop} (t : RootTree B) :
    ∀ g : Polynomial ℤ, HasDensity (fun p => B p ∨ Root g p) := by
  induction t with
  | yes =>
    intro g
    apply prime_congr _ (h 0)
    intro p; simp [Root]
  | no =>
    intro g
    apply prime_congr _ (h g)
    intro p; simp
  | @branch f b c _ _ ih jh =>
    intro g
    apply ratio_four _ _ _ _ _ (ih g) (ih (f*g)) (jh (f*g))
    intro p
    by_cases e : Root f p.val
    · simp [root_mul,e]
    · by_cases a : b p.val <;> by_cases d : Root g p.val <;> simp [root_mul,e,a,d]

lemma tree_density (h : RootDensity) {B : ℕ → Prop} (t : RootTree B) : HasDensity B := by
  apply prime_congr _ (tree_density_aux h t 1)
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  simp [Root]

lemma systems_of_ax_and_roots (ax : AxReduction) (h : RootDensity) : PrimeFieldPointDensity := by
  intro I _ S
  obtain ⟨b,t,e⟩ := ax I S
  exact prime_congr (fun p => (e p).symm) (tree_density h t)

/-- Unconditional, with no discarded primes: the complement of each
    bounded sieve has an integral polynomial presentation independent of p. -/
theorem sieve_polynomials {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)
    (m : ℕ) : ∃ (I : Type) (_ : Finite I) (S : Finset (MvPolynomial I ℤ)),
      ∀ p : Nat.Primes, ¬ pass P m p.val ↔ Soluble S p.val := by
  obtain ⟨S,hS⟩ := compile_test (testBad P m)
  obtain ⟨I,hI,T,e⟩ := finite_variables S
  refine ⟨I,hI,T,fun p => ?_⟩
  rw [← e, ← hS p, ← bad_iff]
  exact ⟨fun h => ⟨p.property,h⟩,fun ⟨_,h⟩ => h⟩
end Arithmetic

end FiniteLevel
open FiniteLevel

/-- Conditional reduction. No hypothesis on rank or the j-invariant is used. -/
theorem Conjectures.Goldbach.Ogp14SieveLimit_of_primeFieldPointDensity (density : FiniteLevel.PrimeFieldPointDensity) : (by
  classical
  exact
    ∀ W : WeierstrassCurve ℤ,
    let E := W.map (Int.castRingHom ℚ)
    let _generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let E := W.map (Int.castRingHom ℚ)
    let passes := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (m p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ l : ℕ, Nat.Prime l → l ≤ m → ∀ z : R.toAffine.Point,
          ∃ (a : Fin k → ℤ) (u : R.toAffine.Point), (∑ i, a i • Q i) + l • u = z
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 1 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1) := by
  classical
  intro W E _ E2 passes _ _ r P _ _
  obtain ⟨d,D,h,hd,b⟩ := limit_of_fixed (FiniteLevel.pass (W := W) P) (nested P)
    (fixed_density (density_of_systems density) P)
  refine ⟨d,D,fun m => (h m).congr' ?_,hd,b⟩
  refine Eventually.of_forall (fun X => ?_)
  unfold ratio primesTo
  have he : ((Finset.Icc 2 X).filter Nat.Prime).filter (FiniteLevel.pass (W := W) P m) =
      ((Finset.Icc 2 X).filter Nat.Prime).filter (passes P m) := by
    ext p
    simp only [Finset.mem_filter]
    rfl
  rw [he]

end


/- Specialization at almost every prime and permutation of geometric points. -/
open Filter Topology IsLocalRing OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace FiniteLevel

abbrev EmbP (p : Nat.Primes) := qbar →+* Qpbar p.val
abbrev ResP (p : Nat.Primes) := res (Qpbar p.val)

lemma almost_integral (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : EmbP p, ‖ι x‖ ≤ 1 := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨a, ha, hi⟩ := hx.exists_integral_multiple
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Subtype.val_injective (p := Nat.Prime)).tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop a.natAbs)] with p hp ι
  have hn : ¬ p.val ∣ a.natAbs := Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hp
  have hu : ‖(a : Qpbar p.val)‖ = 1 := by
    have e := Local.isUnit_iff_norm.mp ((Local.isUnit_natCast p.val (Qpbar p.val) _).mpr hn)
    change ‖(integers (Qpbar p.val)).subtype (a.natAbs : integers (Qpbar p.val))‖ = 1 at e
    rw [map_natCast (integers (Qpbar p.val)).subtype] at e
    rwa [norm_natAbs] at e
  have hi' : IsIntegral ℤ (ι (a • x)) := hi.map_of_comp_eq (RingHom.id ℤ) ι (Subsingleton.elim _ _)
  have he := (isIntegral_zp_iff p.val (Qpbar p.val)
    (Algebra.IsAlgebraic.isAlgebraic (ι (a • x)))).mp hi'.tower_top
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, hu, one_mul] at he

variable {p : Nat.Primes}

def smallLift (ι : EmbP p) (x : qbar) : integers (Qpbar p.val) :=
  if h : ‖ι x‖ ≤ 1 then ⟨ι x, mem_integers.mpr h⟩ else 0

def rho (ι : EmbP p) (x : qbar) : ResP p := residue _ (smallLift ι x)

lemma lift_eq (ι : EmbP p) {x : qbar} (h : ‖ι x‖ ≤ 1) :
    (smallLift ι x : Qpbar p.val) = ι x := by simp [smallLift,h]

lemma lift_unique (ι : EmbP p) {x : qbar} {z : integers (Qpbar p.val)}
    (h : (z : Qpbar p.val) = ι x) : smallLift ι x = z := by
  have he := mem_integers.mp z.property
  rw [h] at he
  exact Subtype.ext ((lift_eq ι he).trans h.symm)

lemma rho_int (ι : EmbP p) (a : ℤ) : rho ι (a : qbar) = a := by
  unfold rho
  have h : smallLift ι (a : qbar) = (a : integers (Qpbar p.val)) := lift_unique ι (by simp)
  rw [h,map_intCast]

lemma rho_add (x y : qbar) : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ ι : EmbP p, rho ι (x+y) = rho ι x + rho ι y := by
  filter_upwards [almost_integral x, almost_integral y] with p hx hy ι
  unfold rho
  rw [← map_add]
  exact congrArg _ (lift_unique ι (by simp [lift_eq ι (hx ι),lift_eq ι (hy ι)]))

lemma rho_mul (x y : qbar) : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ ι : EmbP p, rho ι (x*y) = rho ι x * rho ι y := by
  filter_upwards [almost_integral x, almost_integral y] with p hx hy ι
  unfold rho
  rw [← map_mul]
  exact congrArg _ (lift_unique ι (by simp [lift_eq ι (hx ι),lift_eq ι (hy ι)]))

@[simp] lemma rho_zero (ι : EmbP p) : rho ι 0 = 0 := by simpa using rho_int ι 0
@[simp] lemma rho_one (ι : EmbP p) : rho ι 1 = 1 := by simpa using rho_int ι 1

lemma rho_inj (x y : qbar) : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ ι : EmbP p, rho ι x = rho ι y → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ _ => h
  filter_upwards [rho_mul (x-y) (x-y)⁻¹, rho_add (x-y) y] with p hm ha ι he
  have hb := ha ι
  rw [sub_add_cancel,he] at hb
  have hz : rho ι (x-y) = 0 := by exact add_right_cancel (hb.symm.trans (zero_add _).symm)
  have ht := hm ι
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr h),rho_one,hz,zero_mul] at ht
  exact (one_ne_zero ht).elim

lemma rho_frob (ι : EmbP p) (g : GQp p.val) (hg : IsGeoFrob g p.val)
    (x : qbar) (hx : ‖ι x‖ ≤ 1) : rho ι (resQ ι g x) ^ p.val = rho ι x := by
  have hy : ‖ι (resQ ι g x)‖ ≤ 1 := by rwa [resQ_apply,norm_gqp_apply]
  unfold rho
  rw [← map_pow, residue_eq_iff_norm]
  change ‖(smallLift ι (resQ ι g x) : Qpbar p.val) ^ p.val - (smallLift ι x : Qpbar p.val)‖ < 1
  rw [lift_eq ι hy, lift_eq ι hx,resQ_apply]
  exact hg _ hx

open MvPolynomial
variable {I : Type}

abbrev geom (S : Finset (MvPolynomial I ℤ)) :=
  {x : I → qbar // ∀ f ∈ S, aeval x f = 0}

def GeoTest (S : Finset (MvPolynomial I ℤ)) (σ : GQ) :=
  ∃ x : geom S, ∀ i, σ (x.val i) = x.val i

lemma aeval_int_map {A B : Type} [CommRing A] [CommRing B] (h : A →+* B)
    (x : I → A) (f : MvPolynomial I ℤ) :
    h (aeval x f) = aeval (fun i => h (x i)) f := by
  rw [map_aeval,aeval_eq_eval₂Hom,show h.comp (algebraMap ℤ A) = algebraMap ℤ B from Subsingleton.elim _ _]

def actPt {S : Finset (MvPolynomial I ℤ)} (σ : GQ) (x : geom S) : geom S :=
  ⟨fun i => σ (x.val i), by
    intro f hf
    exact (aeval_int_map σ.toRingEquiv.toRingHom x.val f).symm.trans (by rw [x.property f hf,map_zero])⟩

def permPt (S : Finset (MvPolynomial I ℤ)) : GQ →* Equiv.Perm (geom S) where
  toFun σ := {
    toFun := actPt σ
    invFun := actPt σ⁻¹
    left_inv x := Subtype.ext (funext fun i => σ.symm_apply_apply (x.val i))
    right_inv x := Subtype.ext (funext fun i => σ.apply_symm_apply (x.val i)) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma permPt_lc [Finite I] (S : Finset (MvPolynomial I ℤ)) [Finite (geom S)] :
    IsLocallyConstant (permPt S) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ x : geom S, ∀ i, τ (x.val i) = σ (x.val i) :=
    eventually_all.mpr fun x => eventually_all.mpr fun i =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) σ
  exact h.mono fun _ he => Equiv.ext fun x => Subtype.ext (funext (he x))

lemma geo_conj_aux {S : Finset (MvPolynomial I ℤ)} (σ τ : GQ) (h : GeoTest S σ) :
    GeoTest S (τ * σ * τ⁻¹) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨actPt τ x, fun i => ?_⟩
  change τ (σ (τ.symm (τ (x.val i)))) = τ (x.val i)
  rw [τ.symm_apply_apply,hx]

lemma geo_pow_aux {S : Finset (MvPolynomial I ℤ)} (σ τ : GQ) (n : ℕ)
    (e : permPt S σ = permPt S τ ^ n) (h : GeoTest S τ) : GeoTest S σ := by
  obtain ⟨x,hx⟩ := h
  have h' : permPt S τ x = x := Subtype.ext (funext hx)
  have hn : permPt S σ x = x := by
    rw [e]
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,Equiv.Perm.mul_apply,h',ih]
  exact ⟨x,congrFun (congrArg Subtype.val hn)⟩

section Specialization
variable (S : Finset (MvPolynomial I ℤ))

abbrev special (p : Nat.Primes) := {v : I → ResP p // ∀ f ∈ S, aeval v f = 0}
abbrev Families := ∀ p : Nat.Primes, EmbP p → special S p → ResP p

def negligible : Ideal (Families S) :=
  { carrier := {w | ∀ᶠ p : Nat.Primes in cofinite, ∀ ι v, w p ι v = 0}
  , zero_mem' := by simp only [Set.mem_ofPred_eq]; exact Eventually.of_forall fun _ _ _ => rfl
  , add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      filter_upwards [ha,hb] with p h k ι v
      change a p ι v + b p ι v = 0
      rw [h,k,add_zero]
  , smul_mem' := by
      intro a b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      filter_upwards [hb] with p h ι v
      change a p ι v * b p ι v = 0
      rw [h,mul_zero] }

lemma mem_negli (w : Families S) : w ∈ negligible S ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι v, w p ι v = 0 := Iff.rfl

def constFam (x : qbar) : Families S := fun _ ι _ => rho ι x

def specialize : qbar →+* (Families S ⧸ negligible S) where
  toFun x := Ideal.Quotient.mk (negligible S) (constFam S x)
  map_zero' := by
    rw [Ideal.Quotient.eq_zero_iff_mem,mem_negli]
    exact Eventually.of_forall fun _ ι _ => rho_zero ι
  map_one' := by
    rw [Ideal.Quotient.mk_eq_one_iff_sub_mem,mem_negli]
    exact Eventually.of_forall fun _ ι _ => sub_eq_zero.mpr (rho_one ι)
  map_add' x y := by
    rw [← map_add,Ideal.Quotient.mk_eq_mk_iff_sub_mem,mem_negli]
    exact (rho_add x y).mono fun _ h ι _ => sub_eq_zero.mpr (h ι)
  map_mul' x y := by
    rw [← map_mul,Ideal.Quotient.mk_eq_mk_iff_sub_mem,mem_negli]
    exact (rho_mul x y).mono fun _ h ι _ => sub_eq_zero.mpr (h ι)

def variableFam (i : I) : Families S := fun _ _ v => v.val i

lemma family_vanish (f : MvPolynomial I ℤ) (hf : f ∈ S) :
    aeval (variableFam S) f = 0 := by
  funext p ι v
  let φ : Families S →+* ResP p :=
    { toFun := fun w => w p ι v
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  change φ (aeval (variableFam S) f) = 0
  exact (aeval_int_map φ (variableFam S) f).trans (v.property f hf)

lemma prod_nil [Finite I] [Fintype (geom S)] (i : geom S → I)
    {A : Type} [CommRing A] (φ : qbar →+* A) (y : I → A)
    (hy : ∀ f ∈ S, aeval y f = 0) :
    ∃ n : ℕ, (∏ x : geom S, (y (i x) - φ (x.val (i x)))) ^ n = 0 := by
  let : Algebra qbar A := φ.toAlgebra
  let K := RingHom.ker (aeval (R := qbar) y).toRingHom
  have hK (z : I → qbar) (hz : z ∈ zeroLocus qbar K) : ∀ f ∈ S, aeval z f = 0 := by
    intro f hf
    rw [← aeval_map_algebraMap qbar]
    apply mem_zeroLocus_iff.mp hz
    change aeval y (MvPolynomial.map (algebraMap ℤ qbar) f) = 0
    rw [aeval_map_algebraMap]
    exact hy f hf
  let F : MvPolynomial I qbar := ∏ x : geom S, (X (i x) - C (x.val (i x)))
  have hF : F ∈ K.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := qbar),mem_vanishingIdeal_iff]
    intro z hz
    let x : geom S := ⟨z,hK z hz⟩
    unfold F
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub,aeval_X,aeval_C]
    exact sub_self _
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hF
  change aeval y (F ^ n) = 0 at hn
  unfold F at hn
  simp only [map_pow,map_prod,map_sub,aeval_X,aeval_C] at hn
  exact ⟨n,hn⟩

lemma almost_prod [Finite I] [Fintype (geom S)] (i : geom S → I) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : special S p),
      ∃ x : geom S, v.val (i x) = rho ι (x.val (i x)) := by
  let J := negligible S
  let π := Ideal.Quotient.mk J
  let y := fun j => π (variableFam S j)
  have hy (f) (hf : f ∈ S) : aeval y f = 0 :=
    (aeval_int_map π (variableFam S) f).symm.trans ((congrArg π (family_vanish S f hf)).trans (map_zero π))
  obtain ⟨n,hn⟩ := prod_nil S i (specialize S) y hy
  let w := ∏ x : geom S, (variableFam S (i x) - constFam S (x.val (i x)))
  have hw : w ^ n ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    unfold w
    simp only [map_pow,map_prod,map_sub]
    exact hn
  replace hw := (mem_negli S _).mp hw
  filter_upwards [hw] with p h ι v
  have hz : w p ι v = 0 := eq_zero_of_pow_eq_zero (show w p ι v ^ n = 0 from h ι v)
  unfold w at hz
  simp only [Finset.prod_apply,Pi.sub_apply,variableFam,constFam,Finset.prod_eq_zero_iff,
    Finset.mem_univ,true_and,sub_eq_zero] at hz
  exact hz

lemma almost_lift [Finite I] [Finite (geom S)] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : special S p),
      ∃ x : geom S, ∀ i, v.val i = rho ι (x.val i) := by
  let := Fintype.ofFinite (geom S)
  have h := eventually_all.mpr (almost_prod S)
  filter_upwards [h] with p hp ι v
  by_contra! hn
  choose i hi using hn
  obtain ⟨x,hx⟩ := hp i ι v
  exact hi x hx

end Specialization

lemma rho_eval (x : I → qbar) (f : MvPolynomial I ℤ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : EmbP p,
      rho ι (aeval x f) = aeval (fun i => rho ι (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact Eventually.of_forall fun p ι => by
      rw [aeval_C,aeval_C]
      exact rho_int ι a
  | add f g hf hg =>
    filter_upwards [hf,hg,rho_add (aeval x f) (aeval x g)] with p h k t ι
    rw [map_add,map_add,t,h,k]
  | mul_X f i hf =>
    filter_upwards [hf,rho_mul (aeval x f) (x i)] with p h t ι
    rw [map_mul,map_mul,aeval_X,aeval_X,t,h]

lemma geom_frob [Finite I] (S : Finset (MvPolynomial I ℤ)) [Finite (geom S)] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (g : GQp p.val), IsGeoFrob g p.val →
      ((∃ z : I → ZMod p.val, ∀ f ∈ S, aeval z f = 0) ↔ GeoTest S (resQ ι g)) := by
  have hi : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x : geom S) i,
      ∀ ι : EmbP p, ‖ι (x.val i)‖ ≤ 1 :=
    eventually_all.mpr fun x => eventually_all.mpr fun i => almost_integral _
  have hj : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x y : geom S) i, ∀ ι : EmbP p,
      rho ι (x.val i) = rho ι (y.val i) → x.val i = y.val i :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun i => rho_inj _ _
  have he : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x : geom S) (f : S), ∀ ι : EmbP p,
      rho ι (aeval x.val f.val) = aeval (fun i => rho ι (x.val i)) f.val :=
    eventually_all.mpr fun x => eventually_all.mpr fun f => rho_eval _ _
  filter_upwards [almost_lift S,hi,hj,he] with p hl hI hJ hE ι g hg
  let := ZMod.algebra (ResP p) p.val
  let j := algebraMap (ZMod p.val) (ResP p)
  constructor
  · rintro ⟨z,hz⟩
    let v : special S p := ⟨fun i => j (z i),fun f hf =>
      (aeval_int_map j z f).symm.trans (by rw [hz f hf,map_zero])⟩
    obtain ⟨x,hx⟩ := hl ι v
    refine ⟨x, fun i => hJ (actPt (resQ ι g) x) x i ι ?_⟩
    change rho ι (resQ ι g (x.val i)) = rho ι (x.val i)
    apply frobenius_inj (ResP p) p.val
    change rho ι (resQ ι g (x.val i)) ^ p.val = rho ι (x.val i) ^ p.val
    rw [rho_frob ι g hg _ (hI x i ι),← hx i]
    change j (z i) = j (z i) ^ p.val
    rw [← map_pow,ZMod.pow_card]
  · rintro ⟨x,hx⟩
    have hm (i) : ∃ z, j z = rho ι (x.val i) := by
      change rho ι (x.val i) ∈ j.fieldRange
      unfold j
      rw [← Subfield.bot_eq_of_zmod_algebra, Subfield.mem_bot_iff_pow_eq_self _ p.val]
      have h := rho_frob ι g hg _ (hI x i ι)
      rwa [hx] at h
    choose z hz using hm
    refine ⟨z,fun f hf => j.injective ?_⟩
    rw [aeval_int_map j z f,map_zero,show (fun i => j (z i)) = (fun i => rho ι (x.val i)) from funext hz]
    have e := hE x ⟨f,hf⟩ ι
    change rho ι (aeval x.val f) = _ at e
    rw [x.property f hf,rho_zero] at e
    exact e.symm

end FiniteLevel

end

open Filter Topology IsLocalRing OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace FiniteLevel
open MvPolynomial
variable {I : Type}

open Arith.Prime.PIT

lemma count_agree (T : ℕ → Prop) (n : ℕ) :
    {p : Nat.Primes | p.val ≤ n ∧ T p.val}.ncard = ((primesTo n).filter T).card := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ e => Subtype.ext e
  rw [← Set.ncard_image_of_injective _ hi,
    ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Set.mem_image,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,primesTo,Finset.mem_Icc]
  constructor
  · rintro ⟨p,⟨h,t⟩,rfl⟩
    exact ⟨⟨⟨p.property.two_le,h⟩,p.property⟩,t⟩
  · rintro ⟨⟨⟨_,h⟩,hp⟩,t⟩
    exact ⟨⟨a,hp⟩,⟨h,t⟩,rfl⟩

lemma finite_density [Finite I] (S : Finset (MvPolynomial I ℤ)) [Finite (geom S)] :
    HasDensity (Soluble S) := by
  have h := CyclicChebotarev.of_hypotheses Thesis.assemblyStepLTheory _ (permPt S)
    (permPt_lc S) (GeoTest S) (by
      intro σ τ
      refine ⟨fun e => ?_,geo_conj_aux σ τ⟩
      simpa [mul_assoc] using geo_conj_aux _ τ⁻¹ e)
    (fun σ τ m n h k => ⟨geo_pow_aux τ σ n k,geo_pow_aux σ τ m h⟩)
    (fun p => Soluble S p.val) (geom_frob S)
  refine ⟨_,h.congr' (Eventually.of_forall fun n => ?_)⟩
  have hd : {p : Nat.Primes | p.val ≤ n}.ncard = (primesTo n).card := by
    simpa using count_agree (fun _ => True) n
  rw [count_agree (Soluble S),hd]
  rfl

lemma univariate_finite (f : Polynomial ℤ) (hf : f ≠ 0) :
    Finite (geom {f.toMvPolynomial ()}) := by
  let A := (f.aroots qbar).toFinset
  let u : geom {f.toMvPolynomial ()} → A := fun x =>
    ⟨x.val (),Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hf,by
      simpa only [aeval_toMvPolynomial] using x.property _ (Finset.mem_singleton_self _)⟩)⟩
  apply Finite.of_injective u
  intro x y h
  exact Subtype.ext (funext fun i => by cases i; exact congrArg Subtype.val h)

/-- Univariate root spectra have relative natural density, including the zero polynomial. -/
theorem root_density : RootDensity := by
  intro f
  by_cases hf : f = 0
  · subst f
    apply prime_congr _ (finite_density (∅ : Finset (MvPolynomial Empty ℤ)))
    intro p
    exact iff_of_true ⟨fun _ => 0,by simp⟩ ⟨0,by simp⟩
  have := univariate_finite f hf
  apply prime_congr _ (finite_density {f.toMvPolynomial ()})
  intro p
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v (),by simpa only [aeval_toMvPolynomial] using hv _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => x,by simp [hx]⟩

end FiniteLevel

end


/- Transport the test through reduction, uniformly on finite geometric fibers. -/
open Filter Topology OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace FiniteLevel
open MvPolynomial
variable {I : Type} {p : Nat.Primes}

def inclP (p : Nat.Primes) : ZMod p.val →+* ResP p := ZMod.castHom (dvd_refl _) _

def Matches (x : I → qbar) (ι : EmbP p) (v : I → ZMod p.val) :=
  ∀ i, inclP p (v i) = rho ι (x i)

def Tracks (x : I → qbar) (t : Wire I) (a : qbar) :=
  ∀ σ : GQ, ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : I → ZMod p.val),
    Matches (fun i => σ (x i)) ι v → inclP p (t ⟨p,v⟩) = rho ι (σ a)

section Operations
variable {x : I → qbar} {t u v w : Wire I} {a b c d : qbar}

lemma track_int (n : ℤ) : Tracks x (fun _ => n) n := by
  intro σ
  exact Eventually.of_forall fun p ι z _ => by
    change inclP p (n : ZMod p.val) = _
    rw [map_intCast,map_intCast,rho_int]

lemma Tracks.mul (ht : Tracks x t a) (hu : Tracks x u b) :
    Tracks x (fun i => t i * u i) (a*b) := by
  intro σ
  filter_upwards [ht σ,hu σ,rho_mul (σ a) (σ b)] with p h k e ι z hz
  change inclP p (t ⟨p,z⟩ * u ⟨p,z⟩) = _
  rw [map_mul,map_mul,h ι z hz,k ι z hz,e]

lemma Tracks.add (ht : Tracks x t a) (hu : Tracks x u b) :
    Tracks x (fun i => t i + u i) (a+b) := by
  intro σ
  filter_upwards [ht σ,hu σ,rho_add (σ a) (σ b)] with p h k e ι z hz
  change inclP p (t ⟨p,z⟩ + u ⟨p,z⟩) = _
  rw [map_add,map_add,h ι z hz,k ι z hz,e]

lemma Tracks.neg (ht : Tracks x t a) : Tracks x (fun i => -t i) (-a) := by
  simpa using (track_int (x := x) (-1)).mul ht

lemma Tracks.inv (ht : Tracks x t a) : Tracks x (fun i => (t i)⁻¹) a⁻¹ := by
  intro σ
  filter_upwards [ht σ,rho_mul (σ a) (σ a⁻¹)] with p h e ι z hz
  change inclP p (t ⟨p,z⟩)⁻¹ = _
  rw [map_inv₀,h ι z hz]
  by_cases ha : a = 0
  · simp [ha]
  apply inv_eq_of_mul_eq_one_right
  rw [← e,← map_mul,mul_inv_cancel₀ ha,map_one,rho_one]

lemma Tracks.pow (ht : Tracks x t a) (n : ℕ) : Tracks x (fun i => (t i)^n) (a^n) := by
  induction n with
  | zero => simpa using track_int (x := x) 1
  | succ n ih => simpa only [pow_succ] using ih.mul ht

lemma Tracks.eq (ht : Tracks x t a) (hu : Tracks x u b) (σ : GQ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (z : I → ZMod p.val),
      Matches (fun i => σ (x i)) ι z → (t ⟨p,z⟩ = u ⟨p,z⟩ ↔ a = b) := by
  filter_upwards [ht σ,hu σ,rho_inj (σ a) (σ b)] with p h k e ι z hz
  rw [← (inclP p).injective.eq_iff,h ι z hz,k ι z hz]
  exact ⟨fun l => σ.injective (e ι l),fun l => by rw [l]⟩

lemma Tracks.branch [∀ i, Decidable (t i = u i)] (ht : Tracks x t a) (hu : Tracks x u b)
    (hv : Tracks x v c) (hw : Tracks x w d) :
    Tracks x (fun i => if t i = u i then v i else w i) (if a = b then c else d) := by
  intro σ
  filter_upwards [ht.eq hu σ,hv σ,hw σ] with p e h k ι z hz
  by_cases he : a = b
  · rw [ite_eq_left ((e ι z hz).mpr he),ite_eq_left he]; exact h ι z hz
  · rw [ite_eq_right (mt (e ι z hz).mp he),ite_eq_right he]; exact k ι z hz

lemma tracks_term (x : I → qbar) (ht : Term (coord I) t) : ∃ a, Tracks x t a := by
  induction ht with
  | var h =>
    obtain ⟨j,rfl⟩ := h
    exact ⟨x j,fun _ => Eventually.of_forall fun _ _ _ h => h j⟩
  | int n => exact ⟨_,track_int n⟩
  | nat n => exact ⟨n,by simpa using track_int (x := x) n⟩
  | zero => exact ⟨0,by simpa using track_int (x := x) 0⟩
  | two => exact ⟨2,by simpa using track_int (x := x) 2⟩
  | three => exact ⟨3,by simpa using track_int (x := x) 3⟩
  | neg _ h => obtain ⟨_,h⟩ := h; exact ⟨_,h.neg⟩
  | pow n _ h => obtain ⟨_,h⟩ := h; exact ⟨_,h.pow n⟩
  | add _ _ h k => obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact ⟨_,h.add k⟩
  | sub _ _ h k => obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; simp only [sub_eq_add_neg]; exact ⟨_,h.add k.neg⟩
  | mul _ _ h k => obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact ⟨_,h.mul k⟩
  | div _ _ h k => obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; simp only [div_eq_mul_inv]; exact ⟨_,h.mul k.inv⟩
  | branch _ _ _ _ h k g l =>
    obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; obtain ⟨_,g⟩ := g; obtain ⟨_,l⟩ := l
    exact ⟨_,h.branch k g l⟩
end Operations

def Chosen (b : Input I → Prop) (x : I → qbar) : Prop :=
  ∀ σ : GQ, ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : I → ZMod p.val),
    Matches (fun i => σ (x i)) ι v → b ⟨p,v⟩

lemma test_almost {b : Input I → Prop} (h : Test (coord I) b) (x : I → qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : I → ZMod p.val),
      Matches x ι v → (b ⟨p,v⟩ ↔ Chosen b x) := by
  obtain ⟨a,ha⟩ := tracks_term x (h.cond .zero (.nat 1))
  have he (σ : GQ) : ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (v : I → ZMod p.val),
      Matches (fun i => σ (x i)) ι v → (b ⟨p,v⟩ ↔ a = 0) := by
    have hz : Tracks x (fun _ => 0) 0 := by simpa using track_int (x := x) 0
    filter_upwards [ha.eq hz σ] with p e ι v hv
    rw [← e ι v hv]
    split <;> simp_all only [Nat.cast_one, one_ne_zero, iff_self]
  by_cases hc : Chosen b x
  · filter_upwards [hc 1] with p g ι v hv
    exact iff_of_true (g ι v hv) hc
  filter_upwards [he 1] with p e ι v hv
  exact ⟨fun hb σ => (he σ).mono fun _ g _ _ m => (g _ _ m).mpr ((e ι v hv).mp hb),
    fun z => (hc z).elim⟩

section RestrictedDensity
variable {b : Input I → Prop} {S : Finset (MvPolynomial I ℤ)}

def selected (b : Input I → Prop) (S : Finset (MvPolynomial I ℤ)) (σ : GQ) : Prop :=
  ∃ x : geom S, Chosen b x.val ∧ ∀ i, σ (x.val i) = x.val i

lemma selected_conj (σ τ : GQ) (h : selected b S σ) : selected b S (τ * σ * τ⁻¹) := by
  obtain ⟨x,hb,hx⟩ := h
  refine ⟨actPt τ x,fun g => hb (g * τ),fun i => ?_⟩
  change τ (σ (τ.symm (τ (x.val i)))) = τ (x.val i)
  rw [τ.symm_apply_apply,hx]

lemma selected_pow {S : Finset (MvPolynomial I ℤ)} (σ τ : GQ) (n : ℕ)
    (e : permPt S σ = permPt S τ ^ n) (h : selected b S τ) : selected b S σ := by
  obtain ⟨x,hb,hx⟩ := h
  have h' : permPt S τ x = x := Subtype.ext (funext hx)
  have hn : permPt S σ x = x := by
    rw [e]
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,Equiv.Perm.mul_apply,h',ih]
  exact ⟨x,hb,congrFun (congrArg Subtype.val hn)⟩

def restricted (S : Finset (MvPolynomial I ℤ)) (b : Input I → Prop) (n : ℕ) :=
  ∃ h : n.Prime, ∃ z : I → ZMod n, (∀ f ∈ S, aeval z f = 0) ∧ b ⟨⟨n,h⟩,z⟩

lemma restricted_frob [Finite I] (hb : Test (coord I) b) (S : Finset (MvPolynomial I ℤ)) [Finite (geom S)] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : EmbP p) (g : GQp p.val), IsGeoFrob g p.val →
      (restricted S b p.val ↔ selected b S (resQ ι g)) := by
  have hi : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x : geom S) i,
      ∀ ι : EmbP p, ‖ι (x.val i)‖ ≤ 1 :=
    eventually_all.mpr fun x => eventually_all.mpr fun i => almost_integral _
  have hj : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x y : geom S) i, ∀ ι : EmbP p,
      rho ι (x.val i) = rho ι (y.val i) → x.val i = y.val i :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun i => rho_inj _ _
  have he : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x : geom S) (f : S), ∀ ι : EmbP p,
      rho ι (aeval x.val f.val) = aeval (fun i => rho ι (x.val i)) f.val :=
    eventually_all.mpr fun x => eventually_all.mpr fun f => rho_eval _ _
  have ht := eventually_all.mpr fun x : geom S => test_almost hb x.val
  filter_upwards [almost_lift S,hi,hj,he,ht] with p hl hI hJ hE hT ι g hg
  let := ZMod.algebra (ResP p) p.val
  let j := algebraMap (ZMod p.val) (ResP p)
  constructor
  · rintro ⟨_,z,hz,hb0⟩
    let v : special S p := ⟨fun i => j (z i),fun f hf =>
      (aeval_int_map j z f).symm.trans (by rw [hz f hf,map_zero])⟩
    obtain ⟨x,hx⟩ := hl ι v
    refine ⟨x,(hT x ι z hx).mp hb0, fun i => hJ (actPt (resQ ι g) x) x i ι ?_⟩
    change rho ι (resQ ι g (x.val i)) = rho ι (x.val i)
    apply frobenius_inj (ResP p) p.val
    change rho ι (resQ ι g (x.val i)) ^ p.val = rho ι (x.val i) ^ p.val
    rw [rho_frob ι g hg _ (hI x i ι),← hx i]
    change j (z i) = j (z i) ^ p.val
    rw [← map_pow,ZMod.pow_card]
  · rintro ⟨x,hb0,hx⟩
    have hm (i) : ∃ z, j z = rho ι (x.val i) := by
      change rho ι (x.val i) ∈ j.fieldRange
      unfold j
      rw [← Subfield.bot_eq_of_zmod_algebra, Subfield.mem_bot_iff_pow_eq_self _ p.val]
      have h := rho_frob ι g hg _ (hI x i ι)
      rwa [hx] at h
    choose z hz using hm
    refine ⟨p.property,z,fun f hf => j.injective ?_,(hT x ι z hz).mpr hb0⟩
    rw [aeval_int_map j z f,map_zero,show (fun i => j (z i)) = (fun i => rho ι (x.val i)) from funext hz]
    have e := hE x ⟨f,hf⟩ ι
    change rho ι (aeval x.val f) = _ at e
    rw [x.property f hf,rho_zero] at e
    exact e.symm

open Arith.Prime.PIT

lemma restricted_density [Finite I] (hb : Test (coord I) b) (S : Finset (MvPolynomial I ℤ)) [Finite (geom S)] :
    HasDensity (restricted S b) := by
  have h := CyclicChebotarev.of_hypotheses Thesis.assemblyStepLTheory _ (permPt S)
    (permPt_lc S) (selected b S) (by
      intro σ τ
      refine ⟨fun e => ?_,selected_conj σ τ⟩
      simpa [mul_assoc] using selected_conj _ τ⁻¹ e)
    (fun σ τ m n h k => ⟨selected_pow τ σ n k,selected_pow σ τ m h⟩)
    (fun p => restricted S b p.val) (restricted_frob hb S)
  refine ⟨_,h.congr' (Eventually.of_forall fun n => ?_)⟩
  have hd : {p : Nat.Primes | p.val ≤ n}.ncard = (primesTo n).card := by
    simpa using count_agree (fun _ => True) n
  rw [count_agree (restricted S b),hd]
  rfl

end RestrictedDensity

end FiniteLevel

end

open Filter Topology OAI.NumberTheory.Transcendence WeierstrassCurve Affine
open scoped Classical
noncomputable section
namespace FiniteLevel
open MvPolynomial Finset

section Boxes
variable {J : Type} [Fintype J]

def box (J : Type) [Fintype J] (f : Polynomial ℤ) : Finset (MvPolynomial J ℤ) :=
  univ.image fun i => f.toMvPolynomial i

lemma box_iff {A : Type} [CommRing A] (v : J → A) (f : Polynomial ℤ) :
    (∀ g ∈ box J f, aeval v g = 0) ↔ ∀ i, Polynomial.aeval (v i) f = 0 := by
  simp [box]

lemma box_finite (f : Polynomial ℤ) (hf : f ≠ 0) : Finite (geom (box J f)) := by
  let A := (f.aroots qbar).toFinset
  let u : geom (box J f) → (J → A) := fun x i =>
    ⟨x.val i,Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hf,
      (box_iff _ _).mp x.property i⟩)⟩
  apply Finite.of_injective u
  intro x y h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
end Boxes

variable {W : WeierstrassCurve ℤ} {r m : ℕ}

def FiberBound (P : Fin r → (Curve W).Point) (m : ℕ) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ ∀ (p : Nat.Primes),
    Polynomial.aeval (0 : ZMod p.val) f = 0 ∧ Polynomial.aeval (1 : ZMod p.val) f = 0 ∧
      ∀ (s : Small m) (a : Coeff r (ell s)) (U : Pt W p.val),
        value (fun k => canonical p.val (P k)) (a,U) = 0 →
        Polynomial.aeval (px U) f = 0 ∧ Polynomial.aeval (py U) f = 0

lemma read_box (s : Small m) (p : Nat.Primes) (U : Row r s → Pt W p.val)
    (f : Polynomial ℤ) (h0 : Polynomial.aeval (0 : ZMod p.val) f = 0)
    (h1 : Polynomial.aeval (1 : ZMod p.val) f = 0)
    (hu : ∀ j, Polynomial.aeval (px (U j)) f = 0 ∧ Polynomial.aeval (py (U j)) f = 0) :
    ∃ x : Slots r m → ZMod p.val, (∀ i, Polynomial.aeval (x i) f = 0) ∧
      ∀ j, readPt W s j ⟨p,x⟩ = U j := by
  let A := {z : ZMod p.val // Polynomial.aeval z f = 0}
  let o : A := ⟨0,h0⟩
  have aux (Q : Pt W p.val) (h : Polynomial.aeval (px Q) f = 0 ∧ Polynomial.aeval (py Q) f = 0) :
      ∃ v : Fin 3 → A, decode W (fun k => (v k).val) = Q := by
    cases Q with
    | zero => exact ⟨fun _ => o, by simp [o,decode,Point.zero_def]⟩
    | some x y e =>
      refine ⟨![⟨1,h1⟩,⟨x,h.1⟩,⟨y,h.2⟩],?_⟩
      simp [decode,mkPt,e]
  choose v hv using fun j => aux (U j) (hu j)
  let g := fun j : Row r s => (⟨s,j⟩ : Σ t : Small m, Row r t)
  have hi : Function.Injective g := by intro j k h; simpa [g] using h
  let w := Function.extend g v (fun _ _ => o)
  refine ⟨fun a => (w a.1 a.2).val,fun a => (w a.1 a.2).property,fun j => ?_⟩
  change decode W (fun k => (w (g j) k).val) = U j
  unfold w
  rw [hi.extend_apply,hv]

lemma fixed_of_bound (P : Fin r → (Curve W).Point) (h : FiberBound P m) :
    HasDensity (pass P m) := by
  obtain ⟨f,hf,h⟩ := h
  have : Finite (geom (box (Slots r m) f)) := box_finite f hf
  apply complement _ (restricted_density (testBad P m) (box (Slots r m) f))
  intro p
  rw [← bad_iff]
  constructor
  · rintro ⟨_,x,_,hx⟩
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  obtain ⟨h0,h1,hp⟩ := h p
  refine ⟨p.property,?_⟩
  rcases hx with hd | hv | ⟨s,a,hi,he⟩
  · exact ⟨0,(box_iff _ _).mpr fun _ => h0,Or.inl hd⟩
  · exact ⟨0,(box_iff _ _).mpr fun _ => h0,Or.inr (Or.inl hv)⟩
  let U := fun j => readPt W s j ⟨p,x⟩
  obtain ⟨y,hy,ey⟩ := read_box s p U f h0 h1 (fun j => hp s (a j) _ (he j))
  refine ⟨y,(box_iff _ _).mpr hy,Or.inr (Or.inr ⟨s,a,?_⟩)⟩
  have hu : (fun j => readPt W s j ⟨p,y⟩) = U := funext ey
  let validRows := fun V : Row r s → Pt W p.val =>
    Function.Injective (fun j => (a j, V j)) ∧
    ∀ j, value (fun k => canonical p.val (P k)) (a j,V j) = 0
  exact (congrArg validRows hu).mpr ⟨hi,he⟩

end FiniteLevel

end

open Filter Topology WeierstrassCurve Affine
open scoped Classical
noncomputable section
namespace FiniteLevel
open Finset
variable {W : WeierstrassCurve ℤ} {r : ℕ}

/-- Only a single division equation at a time is needed. The polynomial can
    depend on the curve, tuple, fixed prime and coefficient vector, but not
    on the reduction prime. No degree bound or asymptotic estimate is needed. -/
def DivisionFiber (P : Fin r → (Curve W).Point) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (a : Coeff r l), ∃ f : Polynomial ℤ, f ≠ 0 ∧
    ∀ (p : Nat.Primes) (U : Pt W p.val),
      value (fun k => canonical p.val (P k)) (a,U) = 0 →
        Polynomial.aeval (px U) f = 0 ∧ Polynomial.aeval (py U) f = 0

lemma box_of_fibers (P : Fin r → (Curve W).Point) (h : DivisionFiber P) (m : ℕ) :
    FiberBound P m := by
  let J := Σ s : Small m, Coeff r (ell s)
  have aux (j : J) : ∃ f : Polynomial ℤ, f ≠ 0 ∧
      ∀ (p : Nat.Primes) (U : Pt W p.val),
        value (fun k => canonical p.val (P k)) (j.2,U) = 0 →
          Polynomial.aeval (px U) f = 0 ∧ Polynomial.aeval (py U) f = 0 := by
    have : Fact (ell j.1).Prime := ⟨j.1.property⟩
    exact h _ j.2
  choose f hn hf using aux
  let F := Polynomial.X * (Polynomial.X - 1) * ∏ j : J, f j
  refine ⟨F,?_,fun p => ⟨?_,?_,?_⟩⟩
  · exact mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (by
      intro e
      have he := congrArg (Polynomial.eval (0 : ℤ)) e
      simp at he)) (prod_ne_zero_iff.mpr fun j _ => hn j)
  · simp [F]
  · simp [F]
  · intro s a U hu
    let j : J := ⟨s,a⟩
    have hz (z : ZMod p.val) (e : Polynomial.aeval z (f j) = 0) :
        Polynomial.aeval z F = 0 := by
      unfold F
      rw [map_mul,map_prod,Finset.prod_eq_zero (mem_univ j) e,mul_zero]
    exact ⟨hz _ (hf j p U hu).1,hz _ (hf j p U hu).2⟩

lemma fixed_of_division_fibers (P : Fin r → (Curve W).Point) (h : DivisionFiber P)
    (m : ℕ) : HasDensity (pass P m) := fixed_of_bound P (box_of_fibers P h m)

end FiniteLevel
open FiniteLevel

theorem Conjectures.Goldbach.Ogp14SieveLimit_of_division_fibers
    (fibers : ∀ (W : WeierstrassCurve ℤ) [_inst : (W.map (Int.castRingHom ℚ)).IsElliptic]
      (r : ℕ) (P : Fin r → (Curve W).Point), 1 ≤ r →
      (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) → DivisionFiber P) : (by
  classical
  exact
    ∀ W : WeierstrassCurve ℤ,
    let E := W.map (Int.castRingHom ℚ)
    let _generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let E := W.map (Int.castRingHom ℚ)
    let passes := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (m p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ l : ℕ, Nat.Prime l → l ≤ m → ∀ z : R.toAffine.Point,
          ∃ (a : Fin k → ℤ) (u : R.toAffine.Point), (∑ i, a i • Q i) + l • u = z
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 1 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1) := by
  classical
  intro W E _ E2 passes inst _ r P hr hind
  obtain ⟨d,D,h,hd,b⟩ := limit_of_fixed (FiniteLevel.pass (W := W) P) (nested P)
    (fixed_of_division_fibers P (fibers W r P hr hind))
  refine ⟨d,D,fun m => (h m).congr' ?_,hd,b⟩
  refine Eventually.of_forall (fun X => ?_)
  unfold ratio primesTo
  have he : ((Finset.Icc 2 X).filter Nat.Prime).filter (FiniteLevel.pass (W := W) P m) =
      ((Finset.Icc 2 X).filter Nat.Prime).filter (passes P m) := by
    ext p
    simp only [Finset.mem_filter]
    rfl
  rw [he]

end

open Filter Topology WeierstrassCurve Affine
open scoped Classical
noncomputable section
namespace FiniteLevel
variable {W : WeierstrassCurve ℤ} {r : ℕ}

/-- Exceptional primes may depend on all fixed data, including the coefficient
    vector. Different annihilators are allowed for the two coordinates. -/
def AlmostDivision (P : Fin r → (Curve W).Point) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (a : Coeff r l),
    ∃ f g : Polynomial ℤ, f ≠ 0 ∧ g ≠ 0 ∧
    ∀ᶠ p : Nat.Primes in cofinite, ∀ U : Pt W p.val,
      value (fun k => canonical p.val (P k)) (a,U) = 0 →
        Polynomial.aeval (px U) f = 0 ∧ Polynomial.aeval (py U) g = 0

lemma clear_exceptions {T : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, T p) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p : Nat.Primes, T p ∨ (n : ZMod p.val) = 0 := by
  have ht : {p | ¬ T p}.Finite := eventually_cofinite.mp h
  let s := ht.toFinset
  refine ⟨∏ p ∈ s, p.val, Finset.prod_ne_zero_iff.mpr (fun p _ => p.property.ne_zero), ?_⟩
  intro p
  by_cases hp : T p
  · exact Or.inl hp
  right
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (show p ∈ s from ht.mem_toFinset.mpr hp) (ZMod.natCast_self _)

lemma division_of_almost (P : Fin r → (Curve W).Point) (h : AlmostDivision P) :
    DivisionFiber P := by
  intro l _ a
  obtain ⟨f,g,hf,hg,e⟩ := h l a
  obtain ⟨n,hn,k⟩ := clear_exceptions e
  refine ⟨(n : Polynomial ℤ) * (f*g),mul_ne_zero (Nat.cast_ne_zero.mpr hn) (mul_ne_zero hf hg),?_⟩
  intro p U hu
  rcases k p with h | h
  · obtain ⟨hx,hy⟩ := h U hu
    simp only [map_mul,hx,hy,zero_mul,mul_zero,and_self]
  · simp only [map_mul,map_natCast,h,zero_mul,and_self]

/-- A fixed-level sieve follows from qualitative algebraic control of the
    division fibers outside a finite set. No dependence on X is permitted. -/
theorem sieve_of_almost (P : Fin r → (Curve W).Point) (h : AlmostDivision P) :
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Tendsto (ratio (pass P m)) atTop (𝓝 (d m))) ∧
      Tendsto d atTop (𝓝 D) ∧ 0 ≤ D ∧ D ≤ 1 :=
  limit_of_fixed (pass P) (nested P) (fixed_of_division_fibers P (division_of_almost P h))

theorem systems_of_ax (h : AxReduction) : PrimeFieldPointDensity :=
  systems_of_ax_and_roots h root_density

end FiniteLevel
end

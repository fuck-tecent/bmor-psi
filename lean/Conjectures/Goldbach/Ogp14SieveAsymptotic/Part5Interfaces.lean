import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part3Sieve
import Conjectures.Goldbach.Anon14LineZero
import Conjectures.Goldbach.Anon14LineOne
import Conjectures.Goldbach.Anon14LineTwo
import Conjectures.Goldbach.Anon14Translation

open scoped Classical
noncomputable section
namespace ArtinLines

abbrev V (l : ℕ) := Fin 2 → ZMod l

def pair {l : ℕ} (x : V l) : ZMod l × ZMod l := (x 0, x 1)

variable (r l : ℕ) [Fact l.Prime] (g : V l ≃+ V l) (v : Fin r → V l)

def cols : Finset (ZMod l × ZMod l) :=
  Finset.univ.image (fun x => pair (g x - x)) ∪ Finset.univ.image (fun i => pair (v i))

def deficient : Prop :=
  ∀ a ∈ cols r l g v, ∀ b ∈ cols r l g v, a.1 * b.2 = a.2 * b.1

def lines : ℕ :=
  ((Finset.univ : Finset (ZMod l)).filter
    (fun a => ∀ w ∈ cols r l g v, w.2 = a * w.1)).card +
  (if ∀ w ∈ cols r l g v, w.1 = 0 then 1 else 0)

lemma cols_all (P : ZMod l × ZMod l → Prop) :
    (∀ w ∈ cols r l g v, P w) ↔
      (∀ x, P (pair (g x - x))) ∧ (∀ i, P (pair (v i))) := by
  simp only [cols, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ,
    forall_true_left]

lemma pair_zero (x : V l) : pair x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro rfl
    rfl

lemma cols_zero : (∀ w ∈ cols r l g v, w = 0) ↔ g = AddEquiv.refl (V l) ∧ v = 0 := by
  rw [cols_all r l g v (fun w => w = 0)]
  simp only [pair_zero, sub_eq_zero]
  constructor
  · exact fun ⟨hg,hv⟩ => ⟨AddEquiv.ext hg, funext hv⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem line_count : lines r l g v =
    (if deficient r l g v then 1 else 0) + (if g = AddEquiv.refl (V l) ∧ v = 0 then l else 0) := by
  by_cases h : g = AddEquiv.refl (V l) ∧ v = 0
  · have hz := (cols_zero r l g v).mpr h
    have hd : deficient r l g v := by
      intro a ha b hb
      rw [hz a ha, hz b hb]
      rfl
    rw [ite_eq_left hd, ite_eq_left h, Nat.add_comm]
    exact Conjectures.Goldbach.Anon14LineZero l _ hz
  rw [ite_eq_right h, Nat.add_zero]
  by_cases hd : deficient r l g v
  · rw [ite_eq_left hd]
    have hn := mt (cols_zero r l g v).mp h
    push Not at hn
    exact Conjectures.Goldbach.Anon14LineOne l _ hn hd
  rw [ite_eq_right hd]
  unfold deficient at hd
  push Not at hd
  exact Conjectures.Goldbach.Anon14LineTwo l _ hd

variable (x : Fin r → V l)

def shift : Fin r → V l := fun i => v i + (g (x i) - x i)

lemma shift_test (P : ZMod l × ZMod l → Prop) (D : Submodule (ZMod l) (V l))
    (hP : ∀ y, P (pair y) ↔ y ∈ D) :
    (∀ w ∈ cols r l g (shift r l g v x), P w) ↔ (∀ w ∈ cols r l g v, P w) := by
  rw [cols_all r l g _ P, cols_all r l g v P]
  simp only [hP]
  apply and_congr_right
  intro hg
  exact forall_congr' fun i => Conjectures.Goldbach.Anon14Translation l D
    (g.toAddMonoidHom.toZModLinearMap l) hg (v i) (x i)

def slope (a : ZMod l) : Submodule (ZMod l) (V l) := by
  refine { carrier := {y | y 1 = a * y 0}, add_mem' := ?_,
           zero_mem' := (by simp), smul_mem' := ?_ }
  · intro x y hx hy
    change x 1 = a * x 0 at hx
    change y 1 = a * y 0 at hy
    simp [hx, hy, mul_add]
  · intro c y hy
    change y 1 = a * y 0 at hy
    simp [hy, mul_left_comm]

def vertical : Submodule (ZMod l) (V l) := by
  refine { carrier := {y | y 0 = 0}, add_mem' := ?_,
           zero_mem' := (rfl), smul_mem' := ?_ }
  · intro x y hx hy
    change x 0 = 0 at hx
    change y 0 = 0 at hy
    simp [hx,hy]
  · intro c y hy
    change y 0 = 0 at hy
    simp [hy]

theorem lines_shift : lines r l g (shift r l g v x) = lines r l g v := by
  have hv := shift_test r l g v x (fun w => w.1 = 0) (vertical l) (fun _ => Iff.rfl)
  unfold lines
  simp only [hv]
  apply congrArg (fun n => n + (if ∀ w ∈ cols r l g v, w.1 = 0 then 1 else 0))
  apply congrArg Finset.card
  exact Finset.filter_congr fun a _ =>
    shift_test r l g v x (fun w => w.2 = a * w.1) (slope l a) (fun _ => Iff.rfl)

theorem deficient_shift :
    deficient r l g (shift r l g v x) ↔ deficient r l g v := by
  have hid : (g = AddEquiv.refl (V l) ∧ shift r l g v x = 0) ↔
      (g = AddEquiv.refl (V l) ∧ v = 0) := by
    apply and_congr_right
    intro h
    subst g
    simp [shift, funext_iff]
  have h := lines_shift r l g v x
  simp only [line_count, hid] at h
  have h' := Nat.add_right_cancel h
  split_ifs at h' <;> simp_all

end ArtinLines
end

-- Common division and permutation data for the four independent branches.
open FiniteLevel ArtinLines WeierstrassCurve
open OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace Artin

abbrev Rational (W : WeierstrassCurve ℤ) := W.map (Int.castRingHom ℚ)
abbrev Geo (W : WeierstrassCurve ℤ) := (W.baseChange qbar).toAffine.Point

def liftQ (W : WeierstrassCurve ℤ) : (Curve W).Point →+ Geo W :=
  Affine.Point.map (W' := W) (Algebra.ofId ℚ qbar)

def act (W : WeierstrassCurve ℤ) (σ : GQ) : Geo W →+ Geo W :=
  Affine.Point.map (W' := W) σ.toAlgHom

def Free {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point) :=
  ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0

def NonCM (W : WeierstrassCurve ℤ) [(Rational W).IsElliptic] :=
  (Rational W).j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ)

structure Layer (r : ℕ) (l : Nat.Primes) where
  g : GQ → (V l.val ≃+ V l.val)
  v : GQ → Fin r → V l.val
  lin : ∀ σ τ x, g (σ * τ) x = g σ (g τ x)
  cocycle : ∀ σ τ i, v (σ * τ) i = v σ i + g σ (v τ i)
  lc : IsLocallyConstant (fun σ => (g σ, v σ))

variable {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)

structure Division (l : Nat.Primes) extends Layer r l where
  t : V l.val →+ Geo W
  inj : Function.Injective t
  torsion : ∀ x, (∃ a, t a = x) ↔ l.val • x = 0
  Q : Fin r → Geo W
  divides : ∀ i, l.val • Q i = liftQ W (P i)
  onTorsion : ∀ σ x, act W σ (t x) = t (g σ x)
  onLifts : ∀ σ i, act W σ (Q i) - Q i = t (v σ i)

abbrev Family := ∀ l : Nat.Primes, Division P l

def Layer.trivialAt {l : Nat.Primes} (L : Layer r l) (σ : GQ) :=
  L.g σ = AddEquiv.refl _ ∧ L.v σ = 0

def Layer.fails {l : Nat.Primes} (L : Layer r l) (σ : GQ) : Prop :=
  letI : Fact l.val.Prime := ⟨l.property⟩
  deficient r l.val (L.g σ) (L.v σ)

def UnramifiedAt (p : Nat.Primes) (test : GQ → Prop) : Prop :=
  ∀ (ι : EmbP p) (s : GQp p.val), s ∈ inertia p.val → test (resQ ι s)

def Compatible (D : Family P) (B : Finset ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ∉ B → pass P 0 p.val ∧
    ∀ l : Nat.Primes, p ≠ l →
      UnramifiedAt p (D l).toLayer.trivialAt ∧
      (¬ Cutoff.ok P l.val p.val ↔ (D l).toLayer.fails (Prime.PIT.Cyclic.F p))

end Artin
end

open OAI.NumberTheory.Transcendence Arith
open FiniteLevel ArtinLines Cutoff IdealCount
open scoped Classical
noncomputable section
namespace Artin

structure Space where
  X : Type
  [fin : Finite X]
  ρ : GQ →* Equiv.Perm X
  lc : IsLocallyConstant ρ

instance (S : Space) : Finite S.X := S.fin

def Space.size (S : Space) : ℝ := Nat.card S.X
def Space.fixed (S : Space) (σ : GQ) : ℝ :=
  Nat.card {x : S.X // S.ρ σ x = x}

def Space.orbitSize (S : Space) (x : S.X) : ℝ :=
  Nat.card (Set.range fun σ => S.ρ σ x)

def budget (A : Finset ℕ) := ∏ p ∈ A, (2*(p:ℝ)+1)

structure Expansion (T : ℕ → Prop) (r : ℕ) (B A : Finset ℕ) where
  n : ℕ
  s : Fin n → Space
  c : Fin n → ℝ
  trace : ∀ p : Nat.Primes, p.val ∉ B ∪ A →
    bit T p.val = ∑ i, c i * (s i).fixed (Prime.PIT.Cyclic.F p)
  mass : (∑ i, |c i| * (s i).size) ≤ budget A
  degree : ∀ i, Nat.card (s i).ρ.range ≤ modN A ^ (2*r+4)
  unram : ∀ i (p : Nat.Primes), p.val ∉ B ∪ A →
    UnramifiedAt p (fun σ => (s i).ρ σ = 1)

end Artin
end

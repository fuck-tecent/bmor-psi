import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part016QisoLE
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.SemiBase
section

/-!
# Semicosimplicial combinatorics

* Generators `δ i` and relations for `SemiSimplexCategory`: `Semi.ofFaces`.
* `Semi.front`, `Semi.back`, `Semi.alt`, Leibniz identity `Semi.alt_aw`.
-/

section
noncomputable section

open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b c m n p q : ℕ}

/-- Inclusion into simplex category, with definitional objects. -/
def incl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : ⦋m⦌ ⟶ ⦋n⦌ := toSimplexCategory.map f

@[simp] lemma incl_id : incl (𝟙 ⦋n⦌ₛ) = 𝟙 _ := toSimplexCategory.map_id _
@[simp] lemma incl_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    incl (f ≫ g) = incl f ≫ incl g := toSimplexCategory.map_comp f g

lemma incl_injective : Function.Injective (@incl m n) := toSimplexCategory.map_injective
instance (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Mono (incl f) :=
  (inferInstance : Mono (toSimplexCategory.map f))

@[simp] lemma len_mk (n : ℕ) : ⦋n⦌ₛ.len = n := rfl

lemma le_of_hom (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : m ≤ n := SimplexCategory.le_of_mono (incl f)
lemma end_eq (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ :=
  incl_injective (by rw [incl_id, SimplexCategory.eq_id_of_mono (incl f)])

def ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  @homOfMono _ _ f hf

@[simp] lemma incl_ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] :
    incl (ofMono f) = f := @toSimplexCategory_map_homOfMono _ _ f hf

/-- The coface omitting i. -/
def δ (i : Fin (n+2)) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  ofMono (SimplexCategory.δ i)

@[simp] lemma incl_δ (i : Fin (n+2)) : incl (δ i) = SimplexCategory.δ i :=
  incl_ofMono _

@[simp] lemma homEquiv_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    homEquiv (δ i) j = i.succAbove j := by
  exact ConcreteCategory.congr_hom (incl_δ i) j

lemma δ_comp_δ {i j : Fin (n+2)} (h : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  incl_injective (by simp [SimplexCategory.δ_comp_δ h])

lemma factor_of_miss (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (i : Fin (n+2))
    (h : ∀ x, homEquiv f x ≠ i) :
    ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (incl f) i h
  have : Mono (g ≫ SimplexCategory.δ i) := hg ▸ inferInstanceAs (Mono (incl f))
  have := mono_of_mono g (SimplexCategory.δ i)
  exact ⟨ofMono g, incl_injective (by simp [hg])⟩

lemma factor_δ (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ i, ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  have hn : ¬Function.Surjective (homEquiv f) := by
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp at this
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i, factor_of_miss f i (fun x e => hi ⟨x,e⟩)⟩

/-- Induction on the target simplex. -/
lemma hom_induction {m : ℕ} {P : ∀ {n}, (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → Prop}
    (hid : P (𝟙 _))
    (step : ∀ {n} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) i, P f → P (f ≫ δ i))
    (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : P f := by
  have h := le_of_hom f
  induction n, h using Nat.le_induction with
  | base => rw [end_eq f]; exact hid
  | succ n h ih =>
    obtain ⟨i,g,rfl⟩ := factor_δ f (by omega)
    exact step _ _ (ih g)

lemma diamond {i j : Fin (n+2)} (h : i ≤ j) {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ}
    (e : f ≫ δ j.succ = g ≫ δ i.castSucc) :
    ∃ k, f = k ≫ δ i ∧ g = k ≫ δ j := by
  have hm (x) : homEquiv f x ≠ i := by
    intro he
    have eq := congrArg (fun a => homEquiv a x) e
    simp [he, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)] at eq
  obtain ⟨k,rfl⟩ := factor_of_miss f i hm
  rw [Category.assoc, δ_comp_δ h, ← Category.assoc, cancel_mono] at e
  exact ⟨k,rfl,e.symm⟩

lemma δ_injective : Function.Injective (@δ n) :=
  fun _ _ e => SimplexCategory.δ_injective (by simpa using congrArg incl e)

/-! ## Constructing semicosimplicial objects -/

variable {C : Type*} [Category* C]

namespace Build

variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))

def eval : {n : ℕ} → (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → (X m ⟶ X n)
  | 0, f => eqToHom (congrArg X (Nat.eq_zero_of_le_zero (le_of_hom f)))
  | n+1, f =>
    if h : m = n+1 then eqToHom (congrArg X h)
    else
      let e := factor_δ f ((le_of_hom f).lt_of_ne h)
      eval e.choose_spec.choose ≫ d e.choose

lemma eval_id : eval X d (𝟙 ⦋m⦌ₛ) = 𝟙 _ := by cases m <;> simp [eval]

lemma eval_factor (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ g i, f = g ≫ δ i ∧ eval X d f = eval X d g ≫ d i := by
  rw [eval, dite_eq_right h.ne]
  exact ⟨_, _, (factor_δ f h).choose_spec.choose_spec, rfl⟩

variable (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j →
    d i ≫ d j.succ = d j ≫ d i.castSucc)
include rel

lemma eval_step (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (i : Fin (n+2)) :
    eval X d (f ≫ δ i) = eval X d f ≫ d i := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero (le_of_hom f)
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) (by decide)
    rw [h]
    rw [end_eq f, end_eq g] at e ⊢
    simp only [Category.id_comp] at e
    rw [δ_injective e]
  | succ n ih =>
    have cmp {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ} {i j : Fin (n+3)}
        (h : j < i) (e : f ≫ δ i = g ≫ δ j) :
        eval X d f ≫ d i = eval X d g ≫ d j := by
      cases i using Fin.cases
      · exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
      case succ i =>
        cases j using Fin.lastCases
        · exact False.elim (not_lt_of_ge (Fin.le_last _) h)
        case cast j =>
          have hij := Fin.castSucc_lt_succ_iff.mp h
          obtain ⟨k,rfl,rfl⟩ := diamond hij e
          rw [ih, ih, Category.assoc, Category.assoc, rel hij]
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) ((le_of_hom f).trans_lt (Nat.lt_succ_self _))
    rw [h]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact cmp hij e.symm
    · rw [(cancel_mono _).mp e]
    · exact (cmp hij e).symm

lemma eval_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    eval X d (f ≫ g) = eval X d f ≫ eval X d g := by
  induction g using hom_induction with
  | hid => simp [eval_id]
  | step g i ih => rw [← Category.assoc, eval_step X d rel, eval_step X d rel, ih, Category.assoc]

end Build

section
variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))
  (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc)

/-- Make a semicosimplicial object from cofaces and the coface relations. -/
def ofFaces
    (hr : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc) :
    SemiSimplexCategory ⥤ C where
  obj a := X a.len
  map f := Build.eval X d f
  map_id _ := Build.eval_id ..
  map_comp f g := Build.eval_comp X d hr f g

@[simp] lemma ofFaces_obj (n : ℕ) : (ofFaces X d rel).obj ⦋n⦌ₛ = X n := rfl

@[simp] lemma ofFaces_map_δ (i : Fin (n+2)) : (ofFaces X d rel).map (δ i) = d i := by
  change Build.eval X d (δ i) = d i
  simpa [Build.eval_id] using Build.eval_step X d rel (𝟙 _) i

end

section
variable {X Y : SemiSimplexCategory ⥤ C}

def mkNatTrans (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ)
    (nat : ∀ {n} i, X.map (δ i) ≫ app (n+1) = app n ≫ Y.map (δ i)) :
    X ⟶ Y where
  app a := app a.len
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    change X.map f ≫ app n = app m ≫ Y.map f
    induction f using hom_induction with
    | hid => simp
    | step f i ih => rw [X.map_comp, Category.assoc, nat, ← Category.assoc, ih, Y.map_comp,
                         Category.assoc]

@[simp] lemma mkNatTrans_app (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ) (nat) (n : ℕ) :
    (mkNatTrans app nat).app ⦋n⦌ₛ = app n := rfl

end

/-! ## Vertices, fronts, backs -/

def vertex (i : Fin (n+1)) : ⦋0⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun _ => i) (fun {x y} h =>
    False.elim (h.ne (@Subsingleton.elim (Fin 1) _ x y))))

@[simp] lemma homEquiv_vertex (i : Fin (n+1)) (j) : homEquiv (vertex i) j = i := by
  rw [vertex, Equiv.apply_symm_apply]; rfl

lemma vertex_comp (i : Fin (m+1)) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    vertex i ≫ f = vertex (homEquiv f i) := by ext; simp

def front (h : a+b=n) : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun i => ⟨i, by simp; omega⟩) (fun _ _ h => h))

def back (h : a+b=n) : ⦋b⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun i => ⟨a+i.val, by simp; omega⟩)
    (fun _ _ h => Nat.add_lt_add_left h _))

@[simp] lemma val_front (h : a+b=n) (i : Fin (a+1)) :
    (homEquiv (front h) i).val = i := by rw [front, Equiv.apply_symm_apply]; rfl
@[simp] lemma val_back (h : a+b=n) (i : Fin (b+1)) :
    (homEquiv (back h) i).val = a + i.val := by rw [back, Equiv.apply_symm_apply]; rfl

@[simp] lemma front_id : front (Nat.add_zero n) = 𝟙 _ := end_eq _
@[simp] lemma back_id : back (Nat.zero_add n) = 𝟙 _ := end_eq _

lemma front_zero : front (Nat.zero_add n) = vertex 0 := by ext i; simp
lemma back_zero : back (Nat.add_zero n) = vertex (Fin.last _) := by ext i; simp

lemma front_front (h : a+b=p) (k : p+c=n) (l : b+c=q) :
    front h ≫ front k = front (by omega : a+q=n) := by ext; simp

lemma back_back (h : b+c=q) (k : a+q=n) (l : a+b=p) :
    back h ≫ back k = back (by omega : p+c=n) := by ext; simp [← l, Nat.add_assoc]

lemma back_front (h : a+b=p) (k : p+c=n) (l : b+c=q) :
    back h ≫ front k = front l ≫ back (by omega : a+q=n) := by ext; simp

lemma edge_exists {i j : Fin (n+1)} (h : i < j) :
    ∃ e : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ, δ 1 ≫ e = vertex i ∧ δ 0 ≫ e = vertex j := by
  let v : Fin 2 → Fin (n+1) := fun k => if k = 0 then i else j
  have hv : StrictMono v := by
    intro x y hxy
    have : x = 0 := by omega
    have : y = 1 := by omega
    subst x y
    simpa [v]
  refine ⟨homEquiv.symm (.ofStrictMono v hv), ?_, ?_⟩ <;>
    ext x <;> simp [v]
  rw [@Subsingleton.elim (Fin 1) _ x 0]; rfl

/-! ## Alternating sums -/

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def alt (f : Fin n → A) : A := ∑ i, sign i.val • f i

lemma alt_eq (f : Fin n → A) : alt f = ∑ i, (-1 : ℤ)^i.val • f i := by
  simp [alt, sign_natCast]

lemma alt_congr {f g : Fin n → A} (h : ∀ i, f i = g i) : alt f = alt g :=
  congrArg alt (funext h)

@[simp] lemma map_alt {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (g : F) (f : Fin n → A) : g (alt f) = alt fun i => g (f i) := by simp [alt]

@[simp] lemma alt_apply (f : Fin n → A →+ B) (x : A) :
    (alt f : A →+ B) x = alt (fun i => f i x) := map_alt (AddMonoidHom.eval x) f

@[simp] lemma alt_nil (f : Fin 0 → A) : alt f = 0 := by simp [alt]

lemma alt_succ (f : Fin (n+1) → A) :
    alt f = f 0 - alt (fun i => f i.succ) := by
  rw [alt, Fin.sum_univ_succ]
  simp [alt, sub_eq_add_neg]

lemma alt_last (f : Fin (n+1) → A) :
    alt f = alt (fun i => f i.castSucc) + sign n • f (Fin.last _) := by
  rw [alt, Fin.sum_univ_castSucc]
  simp [alt]

@[simp] lemma alt_zero : alt (fun _ : Fin n => (0 : A)) = 0 := by simp [alt]

lemma alt_add (f g : Fin n → A) :
    alt (fun i => f i + g i) = alt f + alt g := by simp [alt, smul_add, Finset.sum_add_distrib]

lemma alt_sub (f g : Fin n → A) :
    alt (fun i => f i - g i) = alt f - alt g := by simp [alt, smul_sub, Finset.sum_sub_distrib]

lemma alt_smul {R : Type*} [DistribSMul R A] (r : R) (f : Fin n → A) :
    alt (fun i => r • f i) = r • alt f :=
  (map_alt ({toFun := fun x => r • x, map_zero' := smul_zero _, map_add' := smul_add _}
     : A →+ A) f).symm

lemma alt_concat (h : a+b=n) (f : Fin n → A) :
    alt f = alt (fun i : Fin a => f ⟨i, by omega⟩) +
      sign a • alt (fun i : Fin b => f ⟨a+i.val, by omega⟩) := by
  subst n
  rw [alt, Fin.sum_univ_add]
  rw [← alt_smul]
  simp [alt, sign_add, mul_smul, smul_comm (sign _) (sign a)]
  rfl

-- Same induction as Betti.altSum_altSum (Geo/Betti/Basic);
-- reproduced with our sign, avoiding topology dependencies here.
lemma alt_alt (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f j.succ i = f i.castSucc j) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alt_succ]
    have e : (fun i : Fin (n + 1) => alt (f i.succ)) =
        fun i => f 0 i - alt (fun j => f i.succ j.succ) := by
      funext i
      rw [alt_succ, h 0 i (Fin.zero_le i)]
      rfl
    rw [e, alt_sub, ih (fun i j => f i.succ j.succ), sub_zero, sub_self]
    intro i j hij
    exact h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

private lemma val_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    (homEquiv (δ i) j).val = if j.val < i.val then j.val else j.val + 1 := by
  rw [homEquiv_δ]
  unfold Fin.succAbove
  split <;> simp
  · assumption
  · exact le_of_not_gt (by assumption)

lemma aw_left (h : a+b=n) (ha : a+1+b=n+1) (i : Fin (a+1)) :
    front h ≫ δ ⟨i, by omega⟩ = δ i.castSucc ≫ front ha ∧
    back h ≫ δ ⟨i, by omega⟩ = back ha := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ]
  split <;> omega

lemma aw_right (h : a+b=n) (hb : a+(b+1)=n+1) (i : Fin (b+1)) :
    front h ≫ δ ⟨a+1+i.val, by omega⟩ = front hb ∧
    back h ≫ δ ⟨a+1+i.val, by omega⟩ = δ i.succ ≫ back hb := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ]
  · omega
  · split_ifs <;> omega

lemma aw_cut (ha : a+1+b=n) (hb : a+(b+1)=n) :
    δ (Fin.last _) ≫ front ha = front hb ∧
    δ 0 ≫ back hb = back ha := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ] <;> omega

/-- Combinatorial Alexander–Whitney Leibniz identity.
Split faces at the cut; the two extra terms cancel. -/
lemma alt_aw (h : a+b=n) (ha : a+1+b=n+1) (hb : a+(b+1)=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n+1⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n+1⦌ₛ) → A) :
    alt (fun i => φ (front h ≫ δ i) (back h ≫ δ i)) =
      alt (fun i => φ (δ i ≫ front ha) (back ha)) +
      sign a • alt (fun i => φ (front hb) (δ i ≫ back hb)) := by
  rw [alt_last (fun i => φ (δ i ≫ front ha) (back ha)),
    alt_succ (fun i => φ (front hb) (δ i ≫ back hb)),
    alt_concat (by omega : a+1 + (b+1) = n+2)]
  simp [aw_left h ha, aw_right h hb, aw_cut ha hb, smul_sub]
  abel

end OAI.NumberTheory.Transcendence.Cx.Semi

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Semi
section

/-!
# Semicosimplicial complexes and totalization

`Cx.Semi (X : ℕ → Cx)` consists of the cofaces and relations.
Same data as standard functors from `SemiSimplexCategory`:
* `F.toFunctor`, `Semi.ofFunctor`, inverse on the nose.
* This indexed presentation keeps term types syntactically clean
  (e.g. `simp` on towers of products, fibers, and maps).
* `F.map` on all arrows is characterized by `map_δ`, `map_id`,
  `map_comp` (not definitional, use these lemmas).
* `Semi.Hom` and `Semi.Product` are natural chain maps and natural
  pairings (compatibility only required on faces).
* `F.tot` abbreviates `F.tower.tot`: product total with differential
  alternating sum of cofaces plus signed vertical differential.
  For quasi-isomorphisms and vanishing see TowerExact.
* For products on total complexes see AW.
-/

section
noncomputable section

open CategoryTheory Simplicial

universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

structure Semi (X : ℕ → Cx) where
  face {n} (i : Fin (n+2)) : (OAI.NumberTheory.Transcendence.Cx.Hom (X n) (X (n+1)))
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z : ℕ → Cx.{w}}
  {X' : ℕ → Cx.{u'}} {Y' : ℕ → Cx.{v'}} {Z' : ℕ → Cx.{w'}}
  {F : Semi X} {G : Semi Y} {J : Semi Z}
  {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
  {m n p : ℕ} {i : ℤ}
  {R S : Type*} [Ring R] [Ring S]

section
variable (F)

def map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X m) (X n)) := Build.eval X F.face α

@[simp] lemma map_id : F.map (𝟙 ⦋n⦌ₛ) = Hom.id _ := Build.eval_id ..

lemma map_comp (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (β : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    F.map (α ≫ β) = (F.map β).comp (F.map α) :=
  Build.eval_comp X F.face F.face_face α β

@[simp] lemma map_δ (i : Fin (n+2)) : F.map (δ i) = F.face i :=
  ofFaces_map_δ X F.face F.face_face i

def toFunctor : SemiSimplexCategory ⥤ Cx where
  obj a := X a.len
  map α := F.map α
  map_id _ := F.map_id
  map_comp α β := F.map_comp α β

@[simp] lemma toFunctor_obj : F.toFunctor.obj ⦋n⦌ₛ = X n := rfl
@[simp] lemma toFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : F.toFunctor.map α = F.map α := rfl

end

section
variable (P : SemiSimplexCategory ⥤ Cx)

def ofFunctor : Semi (fun n => P.obj ⦋n⦌ₛ) where
  face i := P.map (δ i)
  face_face h := by rw [← comp_eq, ← comp_eq, ← P.map_comp, ← P.map_comp, δ_comp_δ h]

@[simp] lemma ofFunctor_face (i : Fin (n+2)) : (ofFunctor P).face i = P.map (δ i) := rfl

@[simp] lemma ofFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (ofFunctor P).map α = P.map α := by
  induction α using hom_induction with
  | hid => rw [map_id, P.map_id]; rfl
  | step α i ih => rw [map_comp, ih, map_δ, ofFunctor_face, P.map_comp]; rfl

@[simp] lemma to_ofFunctor : (ofFunctor P).toFunctor = P :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by rintro ⟨⟩ ⟨⟩ _; simp; rfl)

end

@[simp] lemma of_toFunctor (F : Semi X) : ofFunctor F.toFunctor = F := by
  have eq : ∀ {A B : Semi X}, (∀ n i, A.face (n := n) i = B.face i) → A = B := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    have e : @a = @b := funext fun n => funext (h n)
    cases e; rfl
  apply eq; intros
  simp

class IsLinear (F : Semi X) (R : Type*) [Ring R] [∀ n, (X n).Scalar R] : Prop where
  linear {n : ℕ} (i : Fin (n+2)) : (F.face i).Linear R

section
variable (F) [∀ n, (X n).Scalar R] [F.IsLinear R]

@[simp] lemma linear_face (i : Fin (n+2)) : (F.face i).Linear R := IsLinear.linear i

@[simp] lemma linear_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (F.map α).Linear R := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => rw [map_comp, map_δ]; exact (F.linear_face i).comp ih

@[simp] lemma face_f_smul (a : Fin (n+2)) (r : R) (x : (X n).E i) :
    (F.face a).f _ (r • x) = r • (F.face a).f _ x := linear_face ..

@[simp] lemma map_f_smul (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (r : R) (x : (X m).E i) :
    (F.map α).f _ (r • x) = r • (F.map α).f _ x := linear_map ..

instance : ScalarF R F.toFunctor where
  scalar a := (inferInstance : (X a.len).Scalar R)
  linear α := F.linear_map α

end

instance (P : SemiSimplexCategory ⥤ Cx) [ScalarF R P] : (ofFunctor P).IsLinear R where
  linear _ := Cx.linear_map _ _

local instance fieldbpi194p0 : OAI.piProjectionType (@scalarInt) := @scalarInt in
lemma linear_int (F : Semi X) : F.IsLinear ℤ where
  linear _ := Hom.linear_int _

/-! ## Tower -/

section
variable {A : Cx} {B : Cx}

@[simp] lemma alt_f (f : Fin n → ((OAI.NumberTheory.Transcendence.Cx.Hom (A) (B)))) (i : ℤ) :
    (alt f).f i = alt (fun k => (f k).f i) :=
  map_alt ({toFun := fun g => g.f i, map_zero' := rfl, map_add' := fun _ _ => rfl} :
    ((OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) →+ (A.E i →+ B.E i)) f

@[simp] lemma alt_H (f : Fin n → ((OAI.NumberTheory.Transcendence.Cx.Hom (A) (B)))) (i : ℤ) :
    (alt f).H i = alt (fun k => (f k).H i) := by
  simpa only [Hom.HAdd_apply] using map_alt (Hom.HAdd A B i) f

end

lemma face_face_f (F : Semi X) {a b : Fin (n+2)} (h : a ≤ b) (x : (X n).E i) :
    (F.face b.succ).f i ((F.face a).f i x) =
      (F.face a.castSucc).f i ((F.face b).f i x) :=
  Hom.congr_f (F.face_face h) x

/-- Tower with horizontal differential alternating sum of cofaces. -/
def tower (F : Semi X) : Tower X where
  d _ := alt F.face
  d_d _ := by
    apply Cx.Hom.ext; intro i x
    rw [Hom.comp_f, alt_f, AddMonoidHom.comp_apply, alt_apply]
    simp
    apply alt_alt
    exact fun _ _ h => F.face_face_f h x

lemma tower_d (F : Semi X) (n : ℕ) : F.tower.d n = alt F.face := rfl

lemma tower_d_zero (F : Semi X) : F.tower.d 0 = F.face 0 - F.face 1 := by
  simp [tower_d, alt_succ]

instance [∀ n, (X n).Scalar R] [F.IsLinear R] : F.tower.IsLinear R where
  linear _ := by intro i r x; simp [tower_d, alt_smul]

abbrev tot (F : Semi X) : Cx := F.tower.tot

/-! ## Morphisms -/

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X n) (Y n))
  comm {n : ℕ} (i : Fin (n+2)) : (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

@[simp] lemma comm_f (f : F.Hom G) (a : Fin (p+2)) (x : (X p).E i) :
    (G.face a).f i ((f.app p).f i x) = (f.app (p+1)).f i ((F.face a).f i x) :=
  Cx.Hom.congr_f (f.comm a) x

@[simp] lemma comm_H (f : F.Hom G) (a : Fin (p+2)) (x : (X p).H i) :
    (G.face a).H i ((f.app p).H i x) = (f.app (p+1)).H i ((F.face a).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm a) x

lemma app_injective : Function.Injective (app : Hom F G → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {α β : Hom F G} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (F : Semi X) : Hom F F where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom G J) (α : Hom F G) : Hom F J where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id F).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom G J) (α : Hom F G) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom F G) : (id G).comp α = α := rfl
@[simp] lemma comp_id (α : Hom F G) : α.comp (id F) = α := rfl
lemma comp_assoc {A : ℕ → Cx} {W : Semi A} (γ : Hom J W) (β : Hom G J) (α : Hom F G) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (Hom F G) := ⟨⟨0, by simp⟩⟩
instance : Add (Hom F G) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : Neg (Hom F G) :=
  ⟨fun α => ⟨-α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : Sub (Hom F G) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : SMul ℕ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : SMul ℤ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩

instance : AddCommGroup (Hom F G) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (p : ℕ) : (0 : Hom F G).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom F G) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom F G) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom F G) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl

def Linear (f : F.Hom G) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] : Prop :=
  ∀ p, (f.app p).Linear R

def Semilinear (f : F.Hom G) (σ : R →+* S) [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] : Prop :=
  ∀ p, (f.app p).Semilinear σ

lemma naturality (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (G.map α).comp (f.app m) = (f.app n).comp (F.map α) := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => rw [map_comp, map_comp, map_δ, map_δ, Cx.Hom.comp_assoc, ih,
                         ← Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc]

@[simp] lemma naturality_f (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (x : (X m).E i) :
    (G.map α).f i ((f.app m).f i x) = (f.app n).f i ((F.map α).f i x) :=
  Cx.Hom.congr_f (f.naturality α) x

def toNatX (f : F.Hom G) : NatX F.toFunctor G.toFunctor where
  app a := f.app a.len
  naturality α := f.naturality α

@[simp] lemma toNatX_app (f : F.Hom G) (n : ℕ) : f.toNatX.app ⦋n⦌ₛ = f.app n := rfl

section
variable {P : SemiSimplexCategory ⥤ Cx} {Q : SemiSimplexCategory ⥤ Cx}

def ofNatX (f : NatX P Q) : (ofFunctor P).Hom (ofFunctor Q) where
  app n := f.app ⦋n⦌ₛ
  comm i := f.naturality (δ i)

@[simp] lemma ofNatX_app (f : NatX P Q) (n : ℕ) : (ofNatX f).app n = f.app ⦋n⦌ₛ := rfl

end

def tower (f : F.Hom G) : F.tower.Hom G.tower where
  app := f.app
  comm _ := by apply Cx.Hom.ext; intro i x; simp [tower_d]

@[simp] lemma tower_app (f : F.Hom G) (n : ℕ) : f.tower.app n = f.app n := rfl

@[simp] lemma tower_id : (id F).tower = Tower.Hom.id _ := rfl
@[simp] lemma tower_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tower = g.tower.comp f.tower := rfl
@[simp] lemma tower_zero : (0 : F.Hom G).tower = 0 := rfl
@[simp] lemma tower_add (f g : F.Hom G) : (f+g).tower = f.tower + g.tower := rfl

abbrev tot (f : F.Hom G) : (OAI.NumberTheory.Transcendence.Cx.Hom (F.tot) (G.tot)) := f.tower.tot

@[simp] lemma eval_tot (f : F.Hom G) (p : ℕ) (x : F.tot.E i) :
    Tower.eval p (f.tot.f _ x) = (f.app p).f _ (Tower.eval p x) := rfl

@[simp] lemma tot_id : (id F).tot = Cx.Hom.id _ := rfl
@[simp] lemma tot_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tot = g.tot.comp f.tot := rfl
@[simp] lemma tot_zero : (0 : F.Hom G).tot = 0 := rfl
@[simp] lemma tot_add (f g : F.Hom G) : (f+g).tot = f.tot + g.tot := rfl

lemma Linear.tot [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] [F.IsLinear R] [G.IsLinear R]
    {f : F.Hom G} (h : f.Linear R) : f.tot.Linear R :=
  Tower.Hom.Linear.tot h

lemma Semilinear.tot [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] [F.IsLinear R] [G.IsLinear S]
    {σ : R →+* S} {f : F.Hom G} (h : f.Semilinear σ) : f.tot.Semilinear σ :=
  Tower.Hom.Semilinear.tot h

lemma qiso_tot (f : F.Hom G) (h : ∀ n, (f.app n).Qiso) : f.tot.Qiso :=
  f.tower.qiso_tot h

end Hom

/-- Totalization functor on the standard functor category. -/
def totalization : (SemiSimplexCategory ⥤ Cx) ⥤ Cx where
  obj P := (ofFunctor P).tot
  map f := (Hom.ofNatX (NatX.ofNatTrans f)).tot
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Augmentations -/

def constant (A : Cx) : Semi (fun _ => A) where
  face _ := Cx.Hom.id _
  face_face _ := rfl

variable {A : Cx} {B : Cx}

@[simp] lemma constant_face (a : Fin (n+2)) : (constant A).face a = Cx.Hom.id _ := rfl

@[simp] lemma constant_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (constant A).map α = Cx.Hom.id _ := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => simp [map_comp, ih]

instance [A.Scalar R] : (constant A).IsLinear R where
  linear _ := Cx.Hom.linear_id

def IsAug (F : Semi X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma isAug_iff (F : Semi X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))) :
    F.IsAug a ↔ (F.tower.d 0).comp a = 0 := by
  rw [IsAug, tower_d_zero, ← sub_eq_zero]; rfl

variable {a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))}

lemma IsAug.w (ha : F.IsAug a) : (F.tower.d 0).comp a = 0 := (isAug_iff F a).mp ha

abbrev aug (F : Semi X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))) (ha : F.IsAug a) : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (F.tot)) := F.tower.aug a ha.w

/-- Vertex-independence, for any element equalizing the cofaces. -/
lemma vertex_f_eq (F : Semi X) (p q : Fin (n+1)) {x : (X 0).E i}
    (h : (F.face 0).f i x = (F.face 1).f i x) :
    (F.map (vertex p)).f i x = (F.map (vertex q)).f i x := by
  have e (p q : Fin (n+1)) (hle : p < q) :
      (F.map (vertex p)).f i x = (F.map (vertex q)).f i x := by
    obtain ⟨_, hp, hq⟩ := edge_exists hle
    rw [← hp, ← hq]
    simp [map_comp, h]
  rcases lt_trichotomy p q with h|rfl|h
  · exact e p q h
  · rfl
  · exact (e q p h).symm

lemma IsAug.vertex_eq (ha : F.IsAug a) (p q : Fin (n+1)) :
    (F.map (vertex p)).comp a = (F.map (vertex q)).comp a :=
  Cx.Hom.ext fun _ x => F.vertex_f_eq p q (Cx.Hom.congr_f ha x)

def lift (F : Semi X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))) (ha : F.IsAug a) : (constant A).Hom F where
  app _ := (F.map (vertex 0)).comp a
  comm i := by
    rw [← map_δ, ← Cx.Hom.comp_assoc, ← map_comp, vertex_comp, constant_face, Cx.Hom.comp_id]
    exact ha.vertex_eq ..

lemma lift_app (ha : F.IsAug a) (p : Fin (n+1)) :
    (F.lift a ha).app n = (F.map (vertex p)).comp a := ha.vertex_eq ..

@[simp] lemma lift_app_zero (ha : F.IsAug a) : (F.lift a ha).app 0 = a := by
  rw [lift_app ha 0, end_eq (vertex 0), map_id, Cx.Hom.id_comp]

lemma Hom.isAug (f : (constant A).Hom F) : F.IsAug (f.app 0) := by
  rw [IsAug, f.comm, f.comm]; rfl

@[simp] lemma lift_app_id (f : (constant A).Hom F) : F.lift (f.app 0) f.isAug = f :=
  Hom.ext fun _ => by rw [lift_app _ 0, f.naturality, constant_map, Cx.Hom.comp_id]

lemma Hom.isAug_comp (f : F.Hom G) (ha : F.IsAug a) :
    G.IsAug ((f.app 0).comp a) := by
  rw [IsAug, ← Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc, ha,
      ← Cx.Hom.comp_assoc, ← f.comm, Cx.Hom.comp_assoc]

lemma map_aug (f : F.Hom G) {b : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (Y 0))} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) (h : b.comp g = (f.app 0).comp a) :
    (G.aug b hb).comp g = f.tot.comp (F.aug a ha) :=
  Tower.map_aug a ha.w b hb.w f.tower g h

/-- An extra codegeneracy. -/
structure Extra (F : Semi X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X 0))) where
  r : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (A))
  s (n : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X (n+1)) (X n))
  retract : r.comp a = Cx.Hom.id _
  s_zero (n : ℕ) : (s n).comp (F.face 0) = Cx.Hom.id _
  s_one : (s 0).comp (F.face 1) = a.comp r
  s_succ {n : ℕ} (i : Fin (n+2)) : (s (n+1)).comp (F.face i.succ) = (F.face i).comp (s n)

lemma alt_comp {C : Cx} (f : Fin n → ((OAI.NumberTheory.Transcendence.Cx.Hom (B) (A)))) (g : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (B))) :
    (alt f : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (A))).comp g = alt (fun i => (f i).comp g) := by apply Cx.Hom.ext; intro i x; simp

lemma comp_alt {C : Cx} (g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (A))) (f : Fin n → ((OAI.NumberTheory.Transcendence.Cx.Hom (C) (B)))) :
    g.comp (alt f) = alt (fun i => g.comp (f i)) := by apply Cx.Hom.ext; intro i x; simp

def Extra.splitting (s : F.Extra a) : F.tower.Splitting a where
  r := s.r
  s := s.s
  retract := s.retract
  zero := by rw [tower_d, comp_alt]; simp [alt_succ, s.s_zero]; exact s.s_one
  succ n := by
    rw [tower_d, tower_d, comp_alt, alt_comp, alt_succ, s.s_zero]
    simp [s.s_succ]

lemma Extra.qiso_aug (s : F.Extra a) (ha : F.IsAug a) : (F.aug a ha).Qiso :=
  s.splitting.qiso_aug ha.w

lemma constant_isAug (A : Cx) : (constant A).IsAug (Cx.Hom.id A) := rfl

def constantExtra (A : Cx) : (constant A).Extra (Cx.Hom.id A) where
  r := Cx.Hom.id A
  s _ := Cx.Hom.id A
  retract := rfl
  s_zero _ := rfl
  s_one := rfl
  s_succ _ := rfl

abbrev constantAug (A : Cx) : (OAI.NumberTheory.Transcendence.Cx.Hom (A) ((constant A).tot)) := (constant A).aug _ (constant_isAug A)

@[simp] lemma qiso_constantAug (A : Cx) : (constantAug A).Qiso :=
  (constantExtra A).qiso_aug _

@[simp] lemma qiso_constant_π (A : Cx) : (constant A).tower.π.Qiso :=
  (qiso_constantAug A).cancel_right (by
    unfold constantAug aug
    rw [Tower.π_aug]; simp)

/-! ## Products -/

structure Product (F : Semi X) (G : Semi Y) (J : Semi Z) where
  app (n : ℕ) : Pairing (X n) (Y n) (Z n)
  comm {n : ℕ} (i : Fin (n+2)) :
    (app n).Maps (app (n+1)) (F.face i) (G.face i) (J.face i)

namespace Product

lemma naturality (P : Product F G J) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (P.app m).Maps (P.app n) (F.map α) (G.map α) (J.map α) := by
  induction α using hom_induction with
  | hid => rw [map_id, map_id, map_id]; intro; intros; rfl
  | step α i ih => rw [map_comp, map_comp, map_comp, map_δ, map_δ, map_δ]
                   exact (P.comm i).comp ih

def toPairingF (P : Product F G J) : PairingF F.toFunctor G.toFunctor J.toFunctor where
  app a := P.app a.len
  naturality α := P.naturality α

@[simp] lemma toPairingF_app (P : Product F G J) (n : ℕ) :
    P.toPairingF.app ⦋n⦌ₛ = P.app n := rfl

section
variable {L : SemiSimplexCategory ⥤ Cx} {M : SemiSimplexCategory ⥤ Cx}
  {N : SemiSimplexCategory ⥤ Cx}

def ofPairingF (P : PairingF L M N) : Product (ofFunctor L) (ofFunctor M) (ofFunctor N) where
  app n := P.app ⦋n⦌ₛ
  comm i := P.naturality (δ i)

@[simp] lemma ofPairingF_app (P : PairingF L M N) (n : ℕ) :
    (ofPairingF P).app n = P.app ⦋n⦌ₛ := rfl

end

def pre (P : Product F G J) (f : F'.Hom F) (g : G'.Hom G) : Product F' G' J where
  app n := (P.app n).pre (f.app n) (g.app n)
  comm k := by
    intro i j l h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, P.comm]
    simp

def post (P : Product F G J) (j : J.Hom J') : Product F G J' where
  app n := (P.app n).post (j.app n)
  comm k := by
    intro i _ l h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, j.comm_f, P.comm]

def flip (P : Product F G J) : Product G F J where
  app n := (P.app n).flip
  comm i := (P.comm i).flip

@[simp] lemma pre_app (P : Product F G J) (f : F'.Hom F) (g : G'.Hom G) (n : ℕ) :
    (P.pre f g).app n = (P.app n).pre (f.app n) (g.app n) := rfl
@[simp] lemma post_app (P : Product F G J) (j : J.Hom J') (n : ℕ) :
    (P.post j).app n = (P.app n).post (j.app n) := rfl
@[simp] lemma flip_app (P : Product F G J) (n : ℕ) : P.flip.app n = (P.app n).flip := rfl
@[simp] lemma flip_flip (P : Product F G J) : P.flip.flip = P := by
  have eq : ∀ {A B : Product F G J}, A.app = B.app → A = B := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl
  apply eq; funext n; simp

def Bilinear (P : Product F G J) (R : Type*) [Ring R]
    [∀ n, (X n).Scalar R] [∀ n, (Y n).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ n, (P.app n).Bilinear R

def Maps (P : Product F G J) (Q : Product F' G' J')
    (f : F.Hom F') (g : G.Hom G') (j : J.Hom J') : Prop :=
  ∀ n, (P.app n).Maps (Q.app n) (f.app n) (g.app n) (j.app n)

def Assoc (P : Product F G J) (Q : Product J F' J')
    (R : Product G F' G') (S : Product F G' J') : Prop :=
  ∀ n, (P.app n).Assoc (Q.app n) (R.app n) (S.app n)

end Product
end Semi
end OAI.NumberTheory.Transcendence.Cx

end
end
end

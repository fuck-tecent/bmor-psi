import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Finite

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Artin Artin.Actions ArtinLines
open OAI.NumberTheory.Transcendence Arith
open scoped Classical
noncomputable section
namespace SecondUnion.Small.Kummer

open LocalCount (Aut Col)
open WeierstrassCurve Affine in
lemma rational_point (x : Geo W) (hx : ∀ σ : GQ, act W σ x = x) :
    ∃ y : E.Point, liftQ W y = x := by
  cases x with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    simp only [act, Point.map_some, Point.some.injEq] at hx
    obtain ⟨a,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr
      (fun σ => (hx σ).1)
    obtain ⟨b,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) y).mpr
      (fun σ => (hx σ).2)
    have hab := (Affine.baseChange_nonsingular W.toAffine
      (Algebra.ofId ℚ qbar).injective a b).mp h
    exact ⟨Point.some a b hab,rfl⟩

variable {P : Fin 6 → E.Point}

lemma descent (hs : Saturated P) {l : Nat.Primes} (d : Division (W := W) P l)
    (a : Fin 6 → ℤ) (w : V l.val)
    (h : ∀ σ, (∑ j, a j • d.v σ j) + d.g σ w = w) :
    ∀ j, (l.val : ℤ) ∣ a j := by
  let X := (∑ j, a j • d.Q j) + d.t w
  have hfix (σ : GQ) : act W σ X = X := by
    unfold X
    rw [map_add, map_sum, d.onTorsion]
    have he := congrArg d.t (h σ)
    simp only [map_add,map_sum,map_zsmul,← d.onLifts,smul_sub,sum_sub_distrib] at he
    simp only [map_zsmul]
    exact sub_eq_zero.mp (by rw [← sub_eq_zero] at he; convert he using 1; abel)
  obtain ⟨Q,hQ⟩ := rational_point X hfix
  apply hs _ l.property a Q
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId ℚ qbar)
  change liftQ W _ = liftQ W _
  rw [map_nsmul,hQ,map_sum]
  unfold X
  rw [smul_add,(d.torsion _).mp ⟨w,rfl⟩,add_zero,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul,smul_comm,← d.divides]

def rot : Aut 2 where
  toFun x := ![x 1,x 0 + x 1]
  invFun x := ![x 1 - x 0,x 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp ; ring

lemma rot_normal (g : Aut 2) :
    (∀ x, g (rot x) = rot (g x)) ∨ (∀ x, rot (g (rot x)) = g x) := by
  have hh : ∀ x y : V 2, x ≠ 0 → y ≠ 0 → x ≠ y →
      (y = rot x ∧ x+y = rot y) ∨ (rot y = x ∧ rot (x+y) = y) := by
    decide
  have ha : e₀ 2 ≠ 0 := by decide
  have hb : e₁ 2 ≠ 0 := by decide
  have hc : e₀ 2 ≠ e₁ 2 := by decide
  have h1 : rot (e₁ 2) = e₀ 2 + e₁ 2 := by decide
  rcases hh (g (e₀ 2)) (g (e₁ 2)) (by simpa using ha) (by simpa using hb)
    (g.injective.ne hc) with h|h
  · left
    have h' : g.toAddMonoidHom.comp rot.toAddMonoidHom =
        rot.toAddMonoidHom.comp g.toAddMonoidHom :=
      coord_ext (by change g (rot (e₀ 2)) = _; rw [show rot (e₀ 2) = e₁ 2 by decide]; exact h.1)
        (by change g (rot (e₁ 2)) = _; rw [h1,map_add]; exact h.2)
    exact DFunLike.congr_fun h'
  · right
    have h' : rot.toAddMonoidHom.comp (g.toAddMonoidHom.comp rot.toAddMonoidHom) =
        g.toAddMonoidHom :=
      coord_ext (by change rot (g (rot (e₀ 2))) = _; rw [show rot (e₀ 2) = e₁ 2 by decide]; exact h.1)
        (by change rot (g (rot (e₁ 2))) = _; rw [h1,map_add]; exact h.2)
    exact DFunLike.congr_fun h'

lemma normal_element (l : ℕ) [Fact l.Prime] :
    ∃ r : Aut l, (∀ x, r x = x → x = 0) ∧
      ∀ g : Aut l, (∀ x, g (r x) = r (g x)) ∨ (∀ x, r (g (r x)) = g x) := by
  by_cases h : l = 2
  have hfix : ∀ x : V 2, rot x = x → x = 0 := by decide
  · subst l
    exact ⟨rot,hfix,rot_normal⟩
  refine ⟨AddEquiv.neg _,?_,fun g => .inl (fun x => map_neg g x)⟩
  intro x hx
  have hl : (2 : ZMod l) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  have hh : (2 : ZMod l) • x = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hx
  exact (smul_eq_zero.mp hh).resolve_left hl


variable (D : Family (W := W) P) {S : Finset ℕ} (hp : Cutoff.primes S)

abbrev Matrices (S : Finset ℕ) := ∀ i : S, Aut i.val
abbrev Columns (S : Finset ℕ) := ∀ i : S, Col i.val

def lin (σ : GQ) : Matrices S := fun i => (D (pr hp i)).g σ
def vec (σ : GQ) : Columns S := fun i => (D (pr hp i)).v σ
def inKer (σ : GQ) := ∀ i : S, ∀ x, lin D hp σ i x = x

lemma lin_mul (σ τ : GQ) (i : S) (x : V i.val) :
    lin D hp (σ * τ) i x = lin D hp σ i (lin D hp τ i x) := (D (pr hp i)).lin σ τ x

lemma vec_mul (σ τ : GQ) (i : S) (j : Fin 6) :
    vec D hp (σ * τ) i j = vec D hp σ i j + lin D hp σ i (vec D hp τ i j) :=
  (D (pr hp i)).cocycle σ τ j

lemma ker_one : inKer D hp 1 := by
  intro i x
  apply (lin D hp 1 i).injective
  rw [← lin_mul,one_mul]

lemma vec_one : vec D hp 1 = 0 := by
  funext i j
  have he := vec_mul D hp 1 1 i j
  rw [one_mul, ker_one] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

lemma equal_ker {σ τ : GQ} (h : lin D hp σ = lin D hp τ) : inKer D hp (σ * τ⁻¹) := by
  intro i x
  rw [lin_mul, h, ← lin_mul, mul_inv_cancel,ker_one]

def translations : AddSubgroup (Columns S) where
  carrier := {v | ∃ σ : GQ, inKer D hp σ ∧ vec D hp σ = v}
  zero_mem' := ⟨1,ker_one D hp,vec_one D hp⟩; add_mem' := by
    rintro _ _ ⟨σ,hσ,rfl⟩ ⟨τ,hτ,rfl⟩
    refine ⟨σ*τ,fun i x => ?_,?_⟩
    · rw [lin_mul,hτ,hσ]
    · funext i j
      rw [vec_mul,hσ]
      rfl
  neg_mem' := by
    rintro _ ⟨σ,hσ,rfl⟩
    refine ⟨σ⁻¹,fun i x => ?_,?_⟩
    · have h := lin_mul D hp σ σ⁻¹ i x
      rwa [mul_inv_cancel, ker_one,hσ,eq_comm] at h
    · funext i j
      have h := vec_mul D hp σ σ⁻¹ i j
      rw [mul_inv_cancel,vec_one,hσ] at h
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm,Pi.zero_apply] using h.symm)

lemma stable (hlin : Function.Surjective (lin D hp)) (g : Matrices S) {v : Columns S}
    (hv : v ∈ translations D hp) :
    (fun i j => g i (v i j)) ∈ translations D hp := by
  obtain ⟨σ,hσ,rfl⟩ := hv
  obtain ⟨τ,rfl⟩ := hlin g
  have h : lin D hp (τ * σ) = lin D hp τ := by
    funext i
    exact AddEquiv.ext fun x => by rw [lin_mul,hσ]
  have hk := equal_ker D hp h
  refine ⟨τ * σ * τ⁻¹,hk,?_⟩
  funext i j
  have he := vec_mul D hp (τ * σ * τ⁻¹) τ i j
  rw [inv_mul_cancel_right,vec_mul,hk] at he
  exact add_right_cancel (he.symm.trans (add_comm _ _))

def shift (i : S) (a : Fin 6 → ℤ) (σ : GQ) : V i.val :=
  ∑ j, a j • vec D hp σ i j

lemma shift_mul (i : S) (a : Fin 6 → ℤ) (σ τ : GQ) :
    shift D hp i a (σ*τ) = shift D hp i a σ + lin D hp σ i (shift D hp i a τ) := by
  simp only [shift, vec_mul, smul_add, sum_add_distrib, map_sum,map_zsmul]

def move (i : S) (a : Fin 6 → ℤ) (σ : GQ) (w : V i.val) :=
  shift D hp i a σ + lin D hp σ i w

lemma move_mul (i : S) (a : Fin 6 → ℤ) (σ τ : GQ) (w : V i.val) :
    move D hp i a (σ*τ) w = move D hp i a σ (move D hp i a τ w) := by
  simp only [move, shift_mul,lin_mul,map_add,add_assoc]

lemma move_eq (i : S) (a : Fin 6 → ℤ)
    (h : ∀ σ, inKer D hp σ → shift D hp i a σ = 0)
    (σ τ : GQ) (he : lin D hp σ = lin D hp τ) (w : V i.val) :
    move D hp i a σ w = move D hp i a τ w := by
  have hk := equal_ker D hp he
  calc
    _ = move D hp i a (σ * τ⁻¹ * τ) w := by rw [inv_mul_cancel_right]
    _ = _ := by
      rw [move_mul]
      unfold move
      rw [h _ hk,hk,zero_add]

-- A fixed-point-free linear map with a normal cyclic subgroup gives
-- a unique fixed point for its affine lift, also at the prime two.
lemma fixed_lift (hlin : Function.Surjective (lin D hp)) (i : S) (a : Fin 6 → ℤ)
    (h : ∀ σ, inKer D hp σ → shift D hp i a σ = 0) :
    ∃ w, ∀ σ, move D hp i a σ w = w := by
  let : Fact i.val.Prime := ⟨hp i.val i.property⟩
  obtain ⟨r,hr,hn⟩ := normal_element i.val
  let g : Matrices S := Function.update (fun j : S => AddEquiv.refl (V j.val)) i r
  obtain ⟨τ,hτ⟩ := hlin g
  have hg : lin D hp τ i = r := by rw [hτ]; exact Function.update_self ..
  have ht (j : S) (hj : j ≠ i) (x : V j.val) : lin D hp τ j x = x := by
    rw [hτ,show g j = AddEquiv.refl _ from Function.update_of_ne hj _ _]
    rfl
  have hi : Function.Injective (fun x => x - r x) := by
    intro x y he
    apply sub_eq_zero.mp
    apply hr
    rw [map_sub]
    change x - r x = y - r y at he
    rw [← sub_eq_zero] at he ⊢
    convert congrArg Neg.neg he using 1 <;> abel
  obtain ⟨w,hw⟩ := (Finite.injective_iff_surjective.mp hi) (shift D hp i a τ)
  have hw' : move D hp i a τ w = w := by
    unfold move
    rw [hg,← hw,sub_add_cancel]
  have hu (x) (hx : move D hp i a τ x = x) : x = w := by
    apply hi
    unfold move at hx
    rw [hg] at hx
    exact (sub_eq_of_eq_add hx.symm).trans hw.symm
  refine ⟨w,fun σ => hu _ ?_⟩
  rcases hn (lin D hp σ i) with hc|hc
  · have he : lin D hp (τ * σ) = lin D hp (σ * τ) := by
      funext j
      apply AddEquiv.ext
      intro x
      rw [lin_mul,lin_mul]
      by_cases hj : j = i
      · subst j
        rw [hg,hc]
      · rw [ht j hj,ht j hj]
    rw [← move_mul,move_eq D hp i a h _ _ he,move_mul,hw']
  · have he : lin D hp (τ * (σ * τ)) = lin D hp σ := by
      funext j
      apply AddEquiv.ext
      intro x
      rw [lin_mul,lin_mul]
      by_cases hj : j = i
      · subst j
        rw [hg,hc]
      · rw [ht j hj,ht j hj]
    have hh := move_eq D hp i a h _ _ he w
    rwa [move_mul,move_mul,hw'] at hh


def swap (l : ℕ) : Aut l where
  toFun x := ![x 1,x 0]
  invFun x := ![x 1,x 0]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

def shear (l : ℕ) : Aut l where
  toFun x := ![x 0, x 1 + x 0]
  invFun x := ![x 0, x 1 - x 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; ring

def first (i : S) : Columns S →+ (Fin 6 → ZMod i.val) where
  toFun v j := v i j 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma full_row (hs : Saturated P) (hlin : Function.Surjective (lin D hp)) (i : S)
    (b : Fin 6 → ZMod i.val) : ∃ v ∈ translations D hp, first i v = b := by
  let : Fact i.val.Prime := ⟨hp i.val i.property⟩
  let U := AddSubgroup.toZModSubmodule i.val ((translations D hp).map (first i))
  suffices h : U = ⊤ by
    have hb : b ∈ U := h.symm ▸ Submodule.mem_top
    exact hb
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  have hf' (v : Columns S) (hv : v ∈ translations D hp) : f (fun j => v i j 0) = 0 :=
    (Submodule.mem_dualAnnihilator f).mp hf (first i v) ⟨v,hv,rfl⟩
  let e := Pi.basisFun (ZMod i.val) (Fin 6)
  let a : Fin 6 → ℤ := fun j => (f (e j)).val
  have ha (j : Fin 6) : (a j : ZMod i.val) = f (e j) := by
    simp [a]
  have hrep (u : Fin 6 → ZMod i.val) : ∑ j, a j • u j = f u := by
    have h := congrArg f (e.sum_repr u)
    simp only [map_sum, map_smul, smul_eq_mul, e, Pi.basisFun_repr] at h
    rw [← h]
    exact sum_congr rfl fun j _ => by rw [zsmul_eq_mul,ha,mul_comm]
  have hv (σ : GQ) (hσ : inKer D hp σ) : shift D hp i a σ = 0 := by
    have hk : vec D hp σ ∈ translations D hp := ⟨σ,hσ,rfl⟩
    funext k
    unfold shift
    erw [Finset.sum_apply]
    simp only [Pi.smul_apply,Pi.zero_apply]
    rw [hrep (fun j => vec D hp σ i j k)]
    fin_cases k
    · exact hf' _ hk
    · exact hf' _ (stable D hp hlin (fun j => swap j.val) hk)
  obtain ⟨w,hw⟩ := fixed_lift D hp hlin i a hv
  have hd := descent hs (D (pr hp i)) a w hw
  have hz (j) : f (e j) = 0 := (ha j).symm.trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd j))
  change f = 0
  exact e.ext fun j => hz j

lemma isolated (hs : Saturated P) (hlin : Function.Surjective (lin D hp)) (i : S)
    (b : Fin 6 → ZMod i.val) :
    Pi.single i (fun j => ![0,b j]) ∈ translations D hp := by
  obtain ⟨v,hv,he⟩ := full_row D hp hs hlin i b
  let g : Matrices S := Function.update (fun j : S => AddEquiv.refl (V j.val)) i (shear i.val)
  have h := (translations D hp).sub_mem (stable D hp hlin g hv) hv
  refine Eq.mp (congrArg (· ∈ translations D hp) ?_) h
  funext k
  by_cases hk : k = i
  · subst k
    rw [Pi.single_eq_same,Pi.sub_apply,show g i = shear i.val from Function.update_self ..]
    funext j m
    have hh : v i j 0 = b j := congrFun he j
    fin_cases m <;> simp [shear,hh]
  · rw [Pi.single_eq_of_ne hk,Pi.sub_apply,show g k = AddEquiv.refl _ from Function.update_of_ne hk _ _]
    exact sub_self (v k)

lemma translations_full (hs : Saturated P) (hlin : Function.Surjective (lin D hp))
    (v : Columns S) : v ∈ translations D hp := by
  have h (i : S) : Pi.single i (v i) ∈ translations D hp := by
    have hx := stable D hp hlin (fun j => swap j.val)
      (isolated D hp hs hlin i (fun k => v i k 0))
    have hy := isolated D hp hs hlin i (fun k => v i k 1)
    have hz := (translations D hp).add_mem hx hy
    refine Eq.mp (congrArg (· ∈ translations D hp) ?_) hz
    funext k
    rw [Pi.add_apply]
    by_cases hk : k = i
    · subst k
      simp only [Pi.single_eq_same]
      funext j m
      fin_cases m <;> simp [swap]
    · simp [Pi.single_eq_of_ne hk,funext_iff]
  have he : ∑ i, Pi.single i (v i) = v := by
    funext i
    erw [Finset.sum_apply,Fintype.sum_pi_single]
  exact he ▸ (translations D hp).sum_mem (fun i _ => h i)

theorem affine_surjective (hs : Saturated P) (hlin : Function.Surjective (lin D hp)) :
    Function.Surjective (frames D hp) := by
  intro a
  obtain ⟨σ,hσ⟩ := hlin (fun i => (a i).1)
  obtain ⟨τ,hτ,hv⟩ := translations_full D hp hs hlin ((fun i => (a i).2) - vec D hp σ)
  refine ⟨τ * σ,?_⟩
  funext i
  apply Prod.ext
  · change lin D hp (τ * σ) i = (a i).1
    exact AddEquiv.ext fun x => by rw [lin_mul,hτ,hσ]
  · change vec D hp (τ * σ) i = (a i).2
    funext j
    rw [vec_mul,hτ,hv,Pi.sub_apply,Pi.sub_apply,sub_add_cancel]

end SecondUnion.Small.Kummer

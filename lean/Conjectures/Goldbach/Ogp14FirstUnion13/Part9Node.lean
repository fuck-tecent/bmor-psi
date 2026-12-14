import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Lift

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields.Bad
open Artin.DivisionAux WeierstrassCurve Local Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [DecidableEq F]

def node (F : Type) [Field F] : WeierstrassCurve F := ⟨1,0,0,0,0⟩
def nx (a : F) := a*(a+1)
def ny (a : F) := a*nx a

lemma ns {a : F} (h : nx a ≠ 0) : (node F).toAffine.Nonsingular (nx a) (ny a) := by
  rw [Affine.nonsingular_iff,Affine.equation_iff]
  simp only [node,toAffine,one_mul,zero_mul,mul_zero,add_zero,sub_zero]
  constructor
  · unfold ny nx
    ring
  by_contra! he
  have h₁ : nx a * (a - 3*nx a) = 0 := by unfold ny at he; linear_combination he.left
  have h₂ : nx a * (2*a+1) = 0 := by unfold ny at he; linear_combination he.right
  have ha := (mul_eq_zero.mp h₁).resolve_left h
  have hb := (mul_eq_zero.mp h₂).resolve_left h
  apply h
  unfold nx at *
  linear_combination -2*(a+1) * ha - 3*a*(a+1) * hb

def line (a b : F) := (a^2 + a*b + b^2 + a + b)/(a+b+1)

lemma slope {a b : F} (ha : nx a ≠ 0) (hd : a+b+1 ≠ 0) :
    ¬ (nx a = nx b ∧ ny a = (node F).toAffine.negY (nx b) (ny b)) ∧
    (node F).toAffine.slope (nx a) (nx b) (ny a) (ny b) = line a b := by
  by_cases e : nx a = nx b
  · have hab : a = b := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (a-b)*(a+b+1) = 0 by unfold nx at e; linear_combination e)).resolve_right hd
    subst b
    have h : ny a ≠ (node F).toAffine.negY (nx a) (ny a) := by
      simp only [Affine.negY,node,toAffine,one_mul,sub_zero,ny]
      intro he
      apply mul_ne_zero ha hd
      linear_combination he
    refine ⟨fun he => h he.2,?_⟩
    rw [Affine.slope_of_Y_ne rfl h,div_eq_iff (sub_ne_zero.mpr h)]
    rw [line,div_mul_eq_mul_div,eq_div_iff hd]
    simp only [Affine.negY,node,toAffine,ny,nx]
    ring
  refine ⟨fun he => e he.1,?_⟩
  rw [Affine.slope_of_X_ne e,div_eq_iff (sub_ne_zero.mpr e)]
  unfold ny nx line
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma add {a b : F} (ha : nx a ≠ 0) (hb : nx b ≠ 0) (hd : a+b+1 ≠ 0)
    {c : F} (hc : nx c ≠ 0) (he : c = a*b/(a+b+1)) :
    Affine.Point.some _ _ (ns ha) + Affine.Point.some _ _ (ns hb) =
      Affine.Point.some _ _ (ns hc) := by
  obtain ⟨hn,hs⟩ := slope ha hd
  rw [Affine.Point.add_some hn, Affine.Point.some.injEq,hs]
  have hx : (node F).toAffine.addX (nx a) (nx b) (line a b) = nx c := by
    simp only [Affine.addX,node,toAffine,line,nx,he]
    field_simp
    ring
  refine ⟨hx,?_⟩
  rw [Affine.addY,Affine.negAddY,hx]
  simp only [Affine.negY,node,toAffine,line,ny,nx,he]
  field_simp
  ring

def par (t : F) := 1/(t-1)
omit [DecidableEq F] in
lemma npar {t : F} (ht : t ≠ 0) (h : t ≠ 1) : nx (par t) ≠ 0 := by
  have hd := sub_ne_zero.mpr h
  unfold nx par
  apply mul_ne_zero (by exact div_ne_zero one_ne_zero hd)
  rw [div_add_one hd,add_sub_cancel]
  exact div_ne_zero ht hd

def param (t : F) (ht : t ≠ 0) : (node F).toAffine.Point :=
  if h : t = 1 then 0 else .some _ _ (ns (npar ht h))

lemma param_mul {t u : F} (ht : t ≠ 0) (hu : u ≠ 0) :
    param (t*u) (mul_ne_zero ht hu) = param t ht + param u hu := by
  by_cases ht' : t = 1
  · subst t; simp [param]
  by_cases hu' : u = 1
  · subst u; simp [param]
  have h₁ := sub_ne_zero.mpr ht'
  have h₂ := sub_ne_zero.mpr hu'
  have he : par t + par u + 1 = (t*u-1)/((t-1)*(u-1)) := by
    unfold par
    field_simp
    ring
  rw [param,param,param,dite_eq_right ht',dite_eq_right hu']
  symm
  by_cases e : t*u = 1
  · rw [dite_eq_left e]
    rw [e,sub_self,zero_div] at he
    have hq : par u = -par t - 1 := by linear_combination he
    apply Affine.Point.add_of_Y_eq
    · rw [hq]; unfold nx; ring
    · rw [hq]; simp only [Affine.negY,node,toAffine,ny,nx]; ring
  rw [dite_eq_right e]
  have h₃ := sub_ne_zero.mpr e
  refine add (npar ht ht') (npar hu hu') (by rw [he]; exact div_ne_zero h₃ (mul_ne_zero h₁ h₂))
    (npar (mul_ne_zero ht hu) e) ?_
  rw [he]; unfold par
  field_simp

lemma param_pow {t : F} (ht : t ≠ 0) (n : ℕ) : n • param t ht = param (t^n) (pow_ne_zero n ht) := by
  induction n with
  | zero => simp [param]
  | succ n ih => rw [succ_nsmul,ih,← param_mul]; simp only [pow_succ]

end

lemma residual_node (l : Nat.Primes) (hne : p ≠ l.val) :
    Residual (node (k p)) l.val := by
  have : NeZero (l.val : k p) := ⟨by
    rw [← map_natCast (residue (O p))]
    exact (residue_ne_zero_iff_isUnit _).mpr (unit_cast fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq Fact.out l.property).mp h))⟩
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (k p) l.val
  have ht₀ := ht.ne_zero l.property.ne_zero
  have ht₁ := ht.ne_one l.property.one_lt
  refine ⟨_,_,ns (npar ht₀ ht₁),?_⟩
  apply (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ (ns (npar ht₀ ht₁)) _).mpr
  apply zsmul_fromAffine_eq_zero_iff.mpr
  have eq := param_pow ht₀ l.val
  rw [param,dite_eq_right ht₁] at eq
  exact eq.trans (by simp [param,ht.pow_eq_one])

lemma residual_good (E : WeierstrassCurve (k p)) [E.IsElliptic]
    (l : Nat.Primes) (hne : p ≠ l.val) : Residual E l.val := by
  let : Fact l.val.Prime := ⟨l.property⟩
  have hl : (l.val : k p) ≠ 0 :=
    fun h => hne ((Nat.prime_dvd_prime_iff_eq Fact.out l.property).mp
      ((CharP.cast_eq_zero_iff (k p) p l.val).mp h))
  obtain ⟨b⟩ := E.nonempty_basis_torsionBy l.val hl
  let T := b 0
  have ht : l.val • T.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp T.property
  have hne : T.val ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  generalize T.val = z at ht hne
  cases z with
  | zero => exact (hne rfl).elim
  | some x y h =>
    exact ⟨x,y,h,(eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h _).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr ht)⟩

end SixFields.Bad

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree



open Polynomial

namespace FqMonicThreeOrbit

variable {K : Type*} [Field K]

 
noncomputable def affine (d : ℕ) (a b : K) (p : K[X]) : K[X] :=
  C ((a ^ d)⁻¹) * p.comp (C a * X + C b)

theorem affine_add (d : ℕ) (a b : K) (p h : K[X]) :
    affine d a b (p+h) = affine d a b p + affine d a b h := by
  simp only [affine, add_comp, mul_add]

theorem affine_sub (d : ℕ) (a b : K) (p h : K[X]) :
    affine d a b (p-h) = affine d a b p - affine d a b h := by
  simp only [affine, sub_comp, mul_sub]

theorem natDegree_affine (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) (p : K[X]) :
    (affine d a b p).natDegree = p.natDegree := by
  simp [affine, natDegree_C_mul (inv_ne_zero (pow_ne_zero d ha)), natDegree_comp, natDegree_linear ha]

theorem degree_affine (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) (p : K[X]) :
    (affine d a b p).degree = p.degree := by
  have pos : 0 < (C a * X + C b).degree := by simp [degree_linear ha]
  simp [affine, degree_C_mul (inv_ne_zero (pow_ne_zero d ha)), degree_comp pos, degree_linear ha]

theorem monic_affine (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) {p : K[X]}
    (hm : p.Monic) (hd : p.natDegree = d) : (affine d a b p).Monic := by
  change (C ((a^d)⁻¹) * p.comp (C a * X + C b)).leadingCoeff = 1
  have hnn : (C a * X + C b).natDegree ≠ 0 := by simp [natDegree_linear ha]
  rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero d ha))),
    leadingCoeff_comp hnn, hm.leadingCoeff, leadingCoeff_linear ha, hd, one_mul,
    inv_mul_cancel₀ (pow_ne_zero d ha)]

theorem irreducible_affine_iff (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) (p : K[X]) :
    Irreducible (affine d a b p) ↔ Irreducible p := by
  let := invertibleOfNonzero ha
  have hu : IsUnit (C ((a^d)⁻¹) : K[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero d ha)))
  rw [affine, irreducible_isUnit_mul hu, comp_eq_aeval, ← algEquivCMulXAddC_apply]
  exact MulEquiv.irreducible_iff (algEquivCMulXAddC a b)

 
theorem high_prefix_affine (d s : ℕ) {a : K} (ha : a ≠ 0) (b : K) {p h : K[X]}
    (H : ∀ i, s ≤ i → p.coeff i = h.coeff i) :
    ∀ i, s ≤ i → (affine d a b p).coeff i = (affine d a b h).coeff i := by
  have H' : (p-h).degree < (s : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    rw [coeff_sub, H i hi, sub_self]
  have H'' : (affine d a b p - affine d a b h).degree < (s : WithBot ℕ) := by
    rw [← affine_sub, degree_affine d ha b (p-h)]
    exact H'
  intro i hi
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using
    (degree_lt_iff_coeff_zero _ _).mp H'' i hi)

 
theorem pair_orbit (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) {h j : K[X]}
    (hh : h.Monic) (hj : j.Monic) (hd : h.natDegree = d) (jd : j.natDegree = d)
    (hi : Irreducible h) (ji : Irreducible j) :
    ∃ h' j' : K[X], h'.Monic ∧ j'.Monic ∧ h'.natDegree = d ∧ j'.natDegree = d ∧
        Irreducible h' ∧ Irreducible j' ∧ affine d a b (h+j) = h'+j' :=
  ⟨_,_, monic_affine d ha b hh hd, monic_affine d ha b hj jd,
   (natDegree_affine d ha b h).trans hd, (natDegree_affine d ha b j).trans jd,
   (irreducible_affine_iff d ha b h).mpr hi, (irreducible_affine_iff d ha b j).mpr ji,
   affine_add d a b h j⟩

end FqMonicThreeOrbit


open Polynomial

namespace FqMonicThreeOrbit
variable {K : Type*} [Field K]

theorem coeff_linear_pow {a : K} (ha : a ≠ 0) (b : K) (k j : ℕ) :
    (((C a * X + C b : K[X]) ^ k).coeff j) = a^k * ((b/a)^(k-j) * (k.choose j:K)) := by
  have hab : a*(b/a)=b := by rw [mul_comm, div_mul_cancel₀ _ ha]
  have heq : (C a * X + C b : K[X]) = C a * (X + C (b/a)) := by rw [mul_add,←map_mul,hab]
  rw [heq,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]

 
theorem affine_coeff (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) (p : K[X]) (j : ℕ) :
    (affine d a b p).coeff j =
      (a^d)⁻¹ * ∑ k ∈ Finset.range (p.natDegree+1),
        p.coeff k * (a^k * ((b/a)^(k-j) * (k.choose j : K))) := by
  rw [affine,coeff_C_mul]
  congr 1
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul,
    coeff_linear_pow ha]

end FqMonicThreeOrbit


open Polynomial
namespace FqMonicThreeOrbit
variable {K : Type*} [Field K]

 
structure Seed (K : Type*) [Field K] (d : ℕ) where
  val : K[X]
  monic : val.Monic
  deg : val.natDegree = d
  irr : Irreducible val

 
noncomputable def row (d : ℕ) (a b : K) (p : K[X]) (j : ℕ) : K :=
  (a^d)⁻¹ * ∑ k ∈ Finset.range (p.natDegree+1),
    p.coeff k * (a^k * ((b/a)^(k-j) * (k.choose j : K)))

theorem row_eq (d : ℕ) {a:K} (ha : a ≠ 0) (b:K) (p:K[X]) (j:ℕ) :
    row d a b p j = (affine d a b p).coeff j := (affine_coeff d ha b p j).symm

 
theorem cover_of_orbit_rows {I J : Type*} {n s : ℕ} (hsn : s<n)
    (high : I → Seed K n) (left right : J → Seed K s)
    (hi : ∀ u : Fin (n-s) → K, ∃ i:I, ∃ a b:K, a ≠ 0 ∧
        ∀ j:Fin (n-s), row n a b (high i).val (s+j.val) = u j)
    (lo : ∀ w : Fin s → K, ∃ j:J, ∃ a b:K, a ≠ 0 ∧
        ∀ v:Fin s, row s a b (left j).val v.val + row s a b (right j).val v.val = w v)
    (f : K[X]) (hm : f.Monic) (hd : f.natDegree=n) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  let U : Fin (n-s) → K := fun j ↦ f.coeff (s+j.val) - if j.val=0 then 2 else 0
  obtain ⟨i,a,b,ha,Hi⟩ := hi U
  let g := affine n a b (high i).val
  have gm : g.Monic := monic_affine n ha b (high i).monic (high i).deg
  have gd : g.natDegree=n := (natDegree_affine n ha b _).trans (high i).deg
  have gi : Irreducible g := (irreducible_affine_iff n ha b _).mpr (high i).irr
  have hc (v:ℕ) (hsv:s≤v) (hvn:v<n) :
      g.coeff v = f.coeff v - if v=s then 2 else 0 := by
    let ix : Fin (n-s) := ⟨v-s, by omega⟩
    have he := Hi ix
    rw [row_eq n ha] at he
    have hv : s + ix.val = v := by dsimp [ix];omega
    have hv' : ix.val = 0 ↔ v=s := by dsimp [ix];omega
    simpa only [U,hv,hv',g] using he
  let W : Fin s → K := fun v ↦ f.coeff v.val - g.coeff v.val
  obtain ⟨j,x,y,hx,Lo⟩ := lo W
  let h := affine s x y (left j).val
  let k := affine s x y (right j).val
  have hm' : h.Monic := monic_affine s hx y (left j).monic (left j).deg
  have km : k.Monic := monic_affine s hx y (right j).monic (right j).deg
  have hd' : h.natDegree=s := (natDegree_affine s hx y _).trans (left j).deg
  have kd : k.natDegree=s := (natDegree_affine s hx y _).trans (right j).deg
  refine ⟨g,h,k,gm,hm',km,gi,(irreducible_affine_iff s hx y _).mpr (left j).irr,
    (irreducible_affine_iff s hx y _).mpr (right j).irr,?_⟩
  ext v; simp only [coeff_add]
  by_cases hvs : v < s
  · let z : Fin s := ⟨v,hvs⟩
    have he := Lo z
    rw [row_eq s hx, row_eq s hx] at he
    change h.coeff v + k.coeff v = f.coeff v - g.coeff v at he
    rw [add_assoc,he]; abel
  by_cases eqs : v=s
  · subst v
    have he := hc s le_rfl hsn
    have ch : h.coeff s=1 := hd' ▸ hm'.coeff_natDegree
    have ck : k.coeff s=1 := kd ▸ km.coeff_natDegree
    simp at he
    rw [he,ch,ck]; ring
  have ch : h.coeff v=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ck : k.coeff v=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [ch,ck,add_zero,add_zero]
  by_cases hvn : v<n
  · simpa [eqs] using (hc v (by omega) hvn).symm
  by_cases evn : v=n
  · subst v
    exact (hd ▸ hm.coeff_natDegree).trans (gd ▸ gm.coeff_natDegree).symm
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree<v by omega),
    coeff_eq_zero_of_natDegree_lt (show g.natDegree<v by omega)]

end FqMonicThreeOrbit


open Polynomial
namespace FqMonicThreeOrbit
variable {K : Type*} [Field K]

private theorem term_pull {a : K} (ha:a ≠ 0) (b : K) (k j : ℕ) :
    a^k*((b/a)^(k-j)*(k.choose j : K)) =
      a^j*(b^(k-j)*(k.choose j : K)) := by
  by_cases le : j≤k
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.add_sub_cancel_left,pow_add,div_pow]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]

 
theorem row_inv (d : ℕ) {v:K} (hv:v≠0) (b:K) (p:K[X]) {i:ℕ} (hi:i≤d) :
    row d v⁻¹ b p i =
      v^(d-i) * ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k *
        (b^(k-i)*(k.choose i : K)) := by
  unfold row
  simp_rw [term_pull (inv_ne_zero hv)]
  have hfac (k : ℕ) :
      p.coeff k * (v⁻¹^i * (b^(k-i)*(k.choose i : K))) =
      v⁻¹^i * (p.coeff k * (b^(k-i)*(k.choose i : K))) := mul_left_comm _ _ _
  simp_rw [hfac]
  rw [←Finset.mul_sum, ←mul_assoc]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end FqMonicThreeOrbit


open Polynomial
namespace FqMonicThreeOrbit
variable {q : ℕ} [Fact q.Prime]

def digitNat (q:ℕ) : ℕ → ℕ → ℕ
  | c, 0 => c % q
  | c, i+1 => digitNat q (c/q) i

def digit (q c i:ℕ) : ZMod q := (digitNat q c i : ℕ)

def pack (q:ℕ) : (d:ℕ) → (Fin d → ZMod q) → ℕ
  | 0,_ => 0
  | d+1,u => (u 0).val + q*pack q d (fun i ↦ u i.succ)

theorem pack_lt (d:ℕ) (u:Fin d → ZMod q) : pack q d u < q^d := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    have hu : (u 0).val < q := (u 0).val_lt
    have hl := ih (fun i ↦ u i.succ)
    calc pack q (d+1) u < q + q*pack q d (fun i ↦ u i.succ) := Nat.add_lt_add_right hu _
         _ = q*(pack q d (fun i ↦ u i.succ)+1) := by ring
         _ ≤ q*(q^d) := Nat.mul_le_mul_left _ hl
         _ = q^(d+1) := by ring

theorem digit_pack (d:ℕ) (u:Fin d → ZMod q) (i:Fin d) :
    digit q (pack q d u) i.val = u i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [digit,pack,digitNat,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u 0).val_lt]
    · have hq : 0 < q := (Fact.out : q.Prime).pos
      have hdiv : ((u 0).val + q * pack q d (fun j ↦ u j.succ))/q =
          pack q d (fun j ↦ u j.succ) := by
        rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (u 0).val_lt,zero_add]
      simpa only [digit,pack,Fin.val_succ,digitNat,hdiv] using ih (fun j ↦ u j.succ) j

def vals (q d c i:ℕ) : ZMod q := if i=d then 1 else if i<d then digit q c i else 0

noncomputable def wordPoly (q d c:ℕ) : (ZMod q)[X] :=
  X^d + ∑ i ∈ Finset.range d, C (digit q c i)*X^i

theorem word_coeff (d c i:ℕ) : (wordPoly q d c).coeff i = vals q d c i := by
  classical
  simp only [wordPoly,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,vals]
  by_cases h:i=d <;> simp [h]

theorem word_degree (d c:ℕ) : (wordPoly q d c).natDegree=d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [word_coeff,vals,ne_of_gt hi,Nat.not_lt_of_ge hi.le]
  · simp [word_coeff,vals]

theorem word_monic (d c:ℕ) : (wordPoly q d c).Monic := by
  change (wordPoly q d c).coeff (wordPoly q d c).natDegree=1
  simp [word_degree,word_coeff,vals]

def numRow (q d code : ℕ) (v b:ZMod q) (i:ℕ) : ZMod q :=
  v^(d-i) * ∑ k ∈ Finset.range (d+1), vals q d code k *
    (b^(k-i) * (k.choose i:ZMod q))

theorem transport_numRow (d code:ℕ) {v:ZMod q} (hv:v≠0) (b:ZMod q) {i:ℕ} (hi:i≤d) :
    row d v⁻¹ b (wordPoly q d code) i = numRow q d code v b i := by
  rw [row_inv d hv b _ hi,word_degree]
  simp only [numRow,word_coeff]

 
theorem range_join (P:ℕ→Prop) {a n m:ℕ}
    (l:∀ i:Fin n,P (a+i.val)) (r:∀ i:Fin m,P ((a+n)+i.val)) :
    ∀ i:Fin (n+m),P (a+i.val) := by
  intro i
  by_cases h:i.val<n
  · exact l ⟨i.val,h⟩
  · let j : Fin m := ⟨i.val-n,by omega⟩
    have hj := r j
    have he : a+n+j.val = a+i.val := by dsimp[j];omega
    rwa [he] at hj

end FqMonicThreeOrbit


open Polynomial
namespace FqMonicThreeOrbit
variable {q:ℕ} [Fact q.Prime]

 
theorem cover_of_codes {I J:Type*} {n s:ℕ} (hsn:s<n)
    (high:I→ℕ) (left right:J→ℕ)
    (ih:∀ i,Irreducible (wordPoly q n (high i)))
    (il:∀ j,Irreducible (wordPoly q s (left j)))
    (ir:∀ j,Irreducible (wordPoly q s (right j)))
    (H : ∀ t:Fin (q^(n-s)), ∃ i:I,∃ v b:ZMod q,v≠0 ∧
      ∀ j:Fin (n-s),numRow q n (high i) v b (s+j.val) = digit q t.val j.val)
    (L : ∀ t:Fin (q^s),∃ l:J,∃ v b:ZMod q,v≠0 ∧
      ∀ j:Fin s,numRow q s (left l) v b j.val + numRow q s (right l) v b j.val
        = digit q t.val j.val)
    (f:(ZMod q)[X]) (hm:f.Monic) (hd:f.natDegree=n) :
    ∃ g h k : (ZMod q)[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  let hi : I→Seed (ZMod q) n := fun i ↦
    ⟨_,word_monic _ _, word_degree _ _, ih i⟩
  let le : J→Seed (ZMod q) s := fun j ↦
    ⟨_,word_monic _ _, word_degree _ _, il j⟩
  let ri : J→Seed (ZMod q) s := fun j ↦
    ⟨_,word_monic _ _, word_degree _ _, ir j⟩
  apply cover_of_orbit_rows hsn hi le ri _ _ f hm hd
  · intro u
    obtain ⟨i,v,b,hv,hu⟩ := H ⟨pack q (n-s) u,pack_lt _ _⟩
    refine ⟨i,v⁻¹,b,inv_ne_zero hv,?_⟩
    intro j
    change row n v⁻¹ b (wordPoly q n (high i)) (s+j.val)=u j
    rw [transport_numRow _ _ hv _ (by omega)]
    exact (hu j).trans (digit_pack _ u j)
  · intro w
    obtain ⟨i,v,b,hv,hw⟩ := L ⟨pack q s w,pack_lt _ _⟩
    refine ⟨i,v⁻¹,b,inv_ne_zero hv,?_⟩
    intro j
    change row s v⁻¹ b (wordPoly q s (left i)) j.val +
        row s v⁻¹ b (wordPoly q s (right i)) j.val=w j
    rw [transport_numRow _ _ hv _ j.isLt.le,transport_numRow _ _ hv _ j.isLt.le]
    exact (hw j).trans (digit_pack _ w j)

end FqMonicThreeOrbit


namespace FqMonicThreeOrbit
 
def span (P : ℕ→Prop) (start size:ℕ) : Prop := ∀ i : Fin size, P (start+i.val)

instance {P:ℕ→Prop} [DecidablePred P] (a n:ℕ) : Decidable (span P a n) :=
  inferInstanceAs (Decidable (∀i:Fin n,P (a+i.val)))

theorem bisect {P : ℕ→Prop} {a n:ℕ} (left:span P a (n/2))
    (right:span P (a+n/2) (n-n/2)) : span P a n := by
  have hn : n/2+(n-n/2)=n := by omega
  have h : span P a (n/2+(n-n/2)) := range_join P left right
  rwa [hn] at h

def fixedWidth (bits:ℕ) (data:Array ℕ) (i:ℕ) : ℕ :=
  (((data[i/32]?).getD 0) >>> (bits*(i % 32))) % (2^bits)

end FqMonicThreeOrbit


open FqMonicThreeOrbit
namespace FqMonicThreeOrbit

def natVal (q d c i:ℕ) : ℕ := if i=d then 1 else if i<d then digitNat q c i else 0

def rowSumN (q d c b i:ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => rowSumN q d c b i k + natVal q d c k * (b^(k-i) * k.choose i)

def rowN (q d c v b i:ℕ) : ℕ := v^(d-i) * rowSumN q d c b i (d+1)

theorem cast_natVal (q d c i:ℕ) : (natVal q d c i:ZMod q)=vals q d c i := by
  by_cases h:i=d <;> by_cases l:i<d <;> simp [natVal,vals,h,l,digit]

theorem cast_rowSumN (q d c b i L:ℕ) : (rowSumN q d c b i L:ZMod q) =
    ∑ k ∈ Finset.range L, vals q d c k * ((b:ZMod q)^(k-i) * (k.choose i:ZMod q)) := by
  induction L with
  | zero => simp [rowSumN]
  | succ k ih => simp only [rowSumN,Finset.sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,cast_natVal,ih]

theorem cast_rowN (q d c v b i:ℕ) : (rowN q d c v b i:ZMod q) =
    numRow q d c (v:ZMod q) (b:ZMod q) i := by
  simp [rowN,numRow,Nat.cast_mul,Nat.cast_pow,cast_rowSumN]

theorem zmod_of_mod_eq {q u w:ℕ} (h:u % q=w) :
    (u:ZMod q)=(w:ZMod q) := by
  rw [←h,ZMod.natCast_mod]

end FqMonicThreeOrbit

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P3 (c0 c1 c2 : K) : K[X] := X^3+C c2*X^2+C c1*X+C c0

def Gate3 (c0 c1 c2 : K) : Prop :=
  (∀ x : K, x^3+c2*x^2+c1*x+c0 ≠ 0)

theorem monic3 (c0 c1 c2 : K) : (P3 c0 c1 c2).Monic := by unfold P3; monicity!
theorem degree3 (c0 c1 c2 : K) : (P3 c0 c1 c2).natDegree=3 := by unfold P3; compute_degree!
theorem form3 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=3) :
    p = P3 (p.coeff 0) (p.coeff 1) (p.coeff 2) := by
  have hc : p.coeff 3=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P3,Finset.sum_range_succ,hc]; ring

theorem irr3 {c0 c1 c2 : K} (H : Gate3 c0 c1 c2) : Irreducible (P3 c0 c1 c2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree3]; decide
  · intro x hx
    exact H x (by simpa [IsRoot,P3] using hx)

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P4 (c0 c1 c2 c3 : K) : K[X] := X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate4 (c0 c1 c2 c3 : K) : Prop :=
  (∀ x : K, x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z2 := (1:K)
      let z1 := c3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)

theorem monic4 (c0 c1 c2 c3 : K) : (P4 c0 c1 c2 c3).Monic := by unfold P4; monicity!
theorem degree4 (c0 c1 c2 c3 : K) : (P4 c0 c1 c2 c3).natDegree=4 := by unfold P4; compute_degree!
theorem form4 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=4) :
    p = P4 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) := by
  have hc : p.coeff 4=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P4,Finset.sum_range_succ,hc]; ring

theorem irr4 {c0 c1 c2 c3 : K} (H : Gate4 c0 c1 c2 c3) : Irreducible (P4 c0 c1 c2 c3) := by
  obtain ⟨H1,H2⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2) (ph : p*f=P4 c0 c1 c2 c3) : False := by
    rcases hp with h1|h2
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P4] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z2 := (1:K)
      let z1 := c3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^2+C z1*X+C z0
      have eqn : P4 c0 c1 c2 c3=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P4,g,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P4 c0 c1 c2 c3-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
  rw [(monic4 c0 c1 c2 c3).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree4 c0 c1 c2 c3
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=4 := by rw [←hp.natDegree_mul hq,he,degree4]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P5 (c0 c1 c2 c3 c4 : K) : K[X] := X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate5 (c0 c1 c2 c3 c4 : K) : Prop :=
  (∀ x : K, x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z3 := (1:K)
      let z2 := c4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)

theorem monic5 (c0 c1 c2 c3 c4 : K) : (P5 c0 c1 c2 c3 c4).Monic := by unfold P5; monicity!
theorem degree5 (c0 c1 c2 c3 c4 : K) : (P5 c0 c1 c2 c3 c4).natDegree=5 := by unfold P5; compute_degree!
theorem form5 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=5) :
    p = P5 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) := by
  have hc : p.coeff 5=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P5,Finset.sum_range_succ,hc]; ring

theorem irr5 {c0 c1 c2 c3 c4 : K} (H : Gate5 c0 c1 c2 c3 c4) : Irreducible (P5 c0 c1 c2 c3 c4) := by
  obtain ⟨H1,H2⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2) (ph : p*f=P5 c0 c1 c2 c3 c4) : False := by
    rcases hp with h1|h2
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P5] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z3 := (1:K)
      let z2 := c4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^3+C z2*X^2+C z1*X+C z0
      have eqn : P5 c0 c1 c2 c3 c4=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P5,g,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P5 c0 c1 c2 c3 c4-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
  rw [(monic5 c0 c1 c2 c3 c4).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree5 c0 c1 c2 c3 c4
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=5 := by rw [←hp.natDegree_mul hq,he,degree5]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P6 (c0 c1 c2 c3 c4 c5 : K) : K[X] := X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate6 (c0 c1 c2 c3 c4 c5 : K) : Prop :=
  (∀ x : K, x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z4 := (1:K)
      let z3 := c5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z3 := (1:K)
      let z2 := c5-u2*z3
      let z1 := c4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)

theorem monic6 (c0 c1 c2 c3 c4 c5 : K) : (P6 c0 c1 c2 c3 c4 c5).Monic := by unfold P6; monicity!
theorem degree6 (c0 c1 c2 c3 c4 c5 : K) : (P6 c0 c1 c2 c3 c4 c5).natDegree=6 := by unfold P6; compute_degree!
theorem form6 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=6) :
    p = P6 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) := by
  have hc : p.coeff 6=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P6,Finset.sum_range_succ,hc]; ring

theorem irr6 {c0 c1 c2 c3 c4 c5 : K} (H : Gate6 c0 c1 c2 c3 c4 c5) : Irreducible (P6 c0 c1 c2 c3 c4 c5) := by
  obtain ⟨H1,H2,H3⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3) (ph : p*f=P6 c0 c1 c2 c3 c4 c5) : False := by
    rcases hp with h1|h2|h3
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P6] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z4 := (1:K)
      let z3 := c5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P6 c0 c1 c2 c3 c4 c5=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P6,g,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P6 c0 c1 c2 c3 c4 c5-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z3 := (1:K)
      let z2 := c5-u2*z3
      let z1 := c4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^3+C z2*X^2+C z1*X+C z0
      have eqn : P6 c0 c1 c2 c3 c4 c5=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P6,g,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P6 c0 c1 c2 c3 c4 c5-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
  rw [(monic6 c0 c1 c2 c3 c4 c5).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree6 c0 c1 c2 c3 c4 c5
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=6 := by rw [←hp.natDegree_mul hq,he,degree6]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P7 (c0 c1 c2 c3 c4 c5 c6 : K) : K[X] := X^7+C c6*X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate7 (c0 c1 c2 c3 c4 c5 c6 : K) : Prop :=
  (∀ x : K, x^7+c6*x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z5 := (1:K)
      let z4 := c6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z4 := (1:K)
      let z3 := c6-u2*z4
      let z2 := c5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)

theorem monic7 (c0 c1 c2 c3 c4 c5 c6 : K) : (P7 c0 c1 c2 c3 c4 c5 c6).Monic := by unfold P7; monicity!
theorem degree7 (c0 c1 c2 c3 c4 c5 c6 : K) : (P7 c0 c1 c2 c3 c4 c5 c6).natDegree=7 := by unfold P7; compute_degree!
theorem form7 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=7) :
    p = P7 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) (p.coeff 6) := by
  have hc : p.coeff 7=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P7,Finset.sum_range_succ,hc]; ring

theorem irr7 {c0 c1 c2 c3 c4 c5 c6 : K} (H : Gate7 c0 c1 c2 c3 c4 c5 c6) : Irreducible (P7 c0 c1 c2 c3 c4 c5 c6) := by
  obtain ⟨H1,H2,H3⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3) (ph : p*f=P7 c0 c1 c2 c3 c4 c5 c6) : False := by
    rcases hp with h1|h2|h3
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P7] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z5 := (1:K)
      let z4 := c6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P7 c0 c1 c2 c3 c4 c5 c6=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P7,g,z5,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P7 c0 c1 c2 c3 c4 c5 c6-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z4 := (1:K)
      let z3 := c6-u2*z4
      let z2 := c5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P7 c0 c1 c2 c3 c4 c5 c6=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P7,g,z4,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P7 c0 c1 c2 c3 c4 c5 c6-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
  rw [(monic7 c0 c1 c2 c3 c4 c5 c6).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree7 c0 c1 c2 c3 c4 c5 c6
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=7 := by rw [←hp.natDegree_mul hq,he,degree7]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P8 (c0 c1 c2 c3 c4 c5 c6 c7 : K) : K[X] := X^8+C c7*X^7+C c6*X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate8 (c0 c1 c2 c3 c4 c5 c6 c7 : K) : Prop :=
  (∀ x : K, x^8+c7*x^7+c6*x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z6 := (1:K)
      let z5 := c7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z5 := (1:K)
      let z4 := c7-u2*z5
      let z3 := c6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 : K,
      let z4 := (1:K)
      let z3 := c7-u3*z4
      let z2 := c6-u2*z4-u3*z3
      let z1 := c5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0)

theorem monic8 (c0 c1 c2 c3 c4 c5 c6 c7 : K) : (P8 c0 c1 c2 c3 c4 c5 c6 c7).Monic := by unfold P8; monicity!
theorem degree8 (c0 c1 c2 c3 c4 c5 c6 c7 : K) : (P8 c0 c1 c2 c3 c4 c5 c6 c7).natDegree=8 := by unfold P8; compute_degree!
theorem form8 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=8) :
    p = P8 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) (p.coeff 6) (p.coeff 7) := by
  have hc : p.coeff 8=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P8,Finset.sum_range_succ,hc]; ring

theorem irr8 {c0 c1 c2 c3 c4 c5 c6 c7 : K} (H : Gate8 c0 c1 c2 c3 c4 c5 c6 c7) : Irreducible (P8 c0 c1 c2 c3 c4 c5 c6 c7) := by
  obtain ⟨H1,H2,H3,H4⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4) (ph : p*f=P8 c0 c1 c2 c3 c4 c5 c6 c7) : False := by
    rcases hp with h1|h2|h3|h4
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P8] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z6 := (1:K)
      let z5 := c7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P8 c0 c1 c2 c3 c4 c5 c6 c7=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P8,g,z6,z5,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P8 c0 c1 c2 c3 c4 c5 c6 c7-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z5 := (1:K)
      let z4 := c7-u2*z5
      let z3 := c6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P8 c0 c1 c2 c3 c4 c5 c6 c7=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P8,g,z5,z4,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P8 c0 c1 c2 c3 c4 c5 c6 c7-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      have hform : p=X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 4=1 := h4 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h4]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3]; ring
      let z4 := (1:K)
      let z3 := c7-u3*z4
      let z2 := c6-u2*z4-u3*z3
      let z1 := c5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let g : K[X] := X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P8 c0 c1 c2 c3 c4 c5 c6 c7=p*g+(C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P8,g,z4,z3,z2,z1,z0,r0,r1,r2,r3]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r3*X^3+C r2*X^2+C r1*X+C r0 = P8 c0 c1 c2 c3 c4 c5 c6 c7-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 := H4 u0 u1 u2 u3
        rcases hn with e0|e1|e2|e3
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 3 := by compute_degree
      omega
  rw [(monic8 c0 c1 c2 c3 c4 c5 c6 c7).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree8 c0 c1 c2 c3 c4 c5 c6 c7
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=8 := by rw [←hp.natDegree_mul hq,he,degree8]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : K) : K[X] := X^9+C c8*X^8+C c7*X^7+C c6*X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : K) : Prop :=
  (∀ x : K, x^9+c8*x^8+c7*x^7+c6*x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z7 := (1:K)
      let z6 := c8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z6 := (1:K)
      let z5 := c8-u2*z6
      let z4 := c7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 : K,
      let z5 := (1:K)
      let z4 := c8-u3*z5
      let z3 := c7-u2*z5-u3*z4
      let z2 := c6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0)

theorem monic9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : K) : (P9 c0 c1 c2 c3 c4 c5 c6 c7 c8).Monic := by unfold P9; monicity!
theorem degree9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : K) : (P9 c0 c1 c2 c3 c4 c5 c6 c7 c8).natDegree=9 := by unfold P9; compute_degree!
theorem form9 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=9) :
    p = P9 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) (p.coeff 6) (p.coeff 7) (p.coeff 8) := by
  have hc : p.coeff 9=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P9,Finset.sum_range_succ,hc]; ring

theorem irr9 {c0 c1 c2 c3 c4 c5 c6 c7 c8 : K} (H : Gate9 c0 c1 c2 c3 c4 c5 c6 c7 c8) : Irreducible (P9 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  obtain ⟨H1,H2,H3,H4⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4) (ph : p*f=P9 c0 c1 c2 c3 c4 c5 c6 c7 c8) : False := by
    rcases hp with h1|h2|h3|h4
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P9] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z7 := (1:K)
      let z6 := c8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P9 c0 c1 c2 c3 c4 c5 c6 c7 c8=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P9,g,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P9 c0 c1 c2 c3 c4 c5 c6 c7 c8-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z6 := (1:K)
      let z5 := c8-u2*z6
      let z4 := c7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P9 c0 c1 c2 c3 c4 c5 c6 c7 c8=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P9,g,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P9 c0 c1 c2 c3 c4 c5 c6 c7 c8-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      have hform : p=X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 4=1 := h4 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h4]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3]; ring
      let z5 := (1:K)
      let z4 := c8-u3*z5
      let z3 := c7-u2*z5-u3*z4
      let z2 := c6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let g : K[X] := X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P9 c0 c1 c2 c3 c4 c5 c6 c7 c8=p*g+(C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P9,g,z5,z4,z3,z2,z1,z0,r0,r1,r2,r3]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r3*X^3+C r2*X^2+C r1*X+C r0 = P9 c0 c1 c2 c3 c4 c5 c6 c7 c8-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 := H4 u0 u1 u2 u3
        rcases hn with e0|e1|e2|e3
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 3 := by compute_degree
      omega
  rw [(monic9 c0 c1 c2 c3 c4 c5 c6 c7 c8).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree9 c0 c1 c2 c3 c4 c5 c6 c7 c8
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=9 := by rw [←hp.natDegree_mul hq,he,degree9]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K) : K[X] := X^10+C c9*X^9+C c8*X^8+C c7*X^7+C c6*X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K) : Prop :=
  (∀ x : K, x^10+c9*x^9+c8*x^8+c7*x^7+c6*x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z8 := (1:K)
      let z7 := c9-u1*z8
      let z6 := c8-u0*z8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z7 := (1:K)
      let z6 := c9-u2*z7
      let z5 := c8-u1*z7-u2*z6
      let z4 := c7-u0*z7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 : K,
      let z6 := (1:K)
      let z5 := c9-u3*z6
      let z4 := c8-u2*z6-u3*z5
      let z3 := c7-u1*z6-u2*z5-u3*z4
      let z2 := c6-u0*z6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 u4 : K,
      let z5 := (1:K)
      let z4 := c9-u4*z5
      let z3 := c8-u3*z5-u4*z4
      let z2 := c7-u2*z5-u3*z4-u4*z3
      let z1 := c6-u1*z5-u2*z4-u3*z3-u4*z2
      let z0 := c5-u0*z5-u1*z4-u2*z3-u3*z2-u4*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let r4 := c4-u0*z4-u1*z3-u2*z2-u3*z1-u4*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0 ∨ r4 ≠ 0)

theorem monic10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K) : (P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).Monic := by unfold P10; monicity!
theorem degree10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K) : (P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).natDegree=10 := by unfold P10; compute_degree!
theorem form10 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=10) :
    p = P10 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) (p.coeff 6) (p.coeff 7) (p.coeff 8) (p.coeff 9) := by
  have hc : p.coeff 10=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P10,Finset.sum_range_succ,hc]; ring

theorem irr10 {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K} (H : Gate10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) : Irreducible (P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) := by
  obtain ⟨H1,H2,H3,H4,H5⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4 ∨ p.natDegree=5) (ph : p*f=P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) : False := by
    rcases hp with h1|h2|h3|h4|h5
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P10] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z8 := (1:K)
      let z7 := c9-u1*z8
      let z6 := c8-u0*z8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^8+C z7*X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P10,g,z8,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z7 := (1:K)
      let z6 := c9-u2*z7
      let z5 := c8-u1*z7-u2*z6
      let z4 := c7-u0*z7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P10,g,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      have hform : p=X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 4=1 := h4 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h4]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3]; ring
      let z6 := (1:K)
      let z5 := c9-u3*z6
      let z4 := c8-u2*z6-u3*z5
      let z3 := c7-u1*z6-u2*z5-u3*z4
      let z2 := c6-u0*z6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let g : K[X] := X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9=p*g+(C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P10,g,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2,r3]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r3*X^3+C r2*X^2+C r1*X+C r0 = P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 := H4 u0 u1 u2 u3
        rcases hn with e0|e1|e2|e3
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 3 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      let u4 := p.coeff 4
      have hform : p=X^5+C u4*X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 5=1 := h5 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h5]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3,u4]; ring
      let z5 := (1:K)
      let z4 := c9-u4*z5
      let z3 := c8-u3*z5-u4*z4
      let z2 := c7-u2*z5-u3*z4-u4*z3
      let z1 := c6-u1*z5-u2*z4-u3*z3-u4*z2
      let z0 := c5-u0*z5-u1*z4-u2*z3-u3*z2-u4*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let r4 := c4-u0*z4-u1*z3-u2*z2-u3*z1-u4*z0
      let g : K[X] := X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9=p*g+(C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P10,g,z5,z4,z3,z2,z1,z0,r0,r1,r2,r3,r4]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 = P10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 ∨ r4≠0 := H5 u0 u1 u2 u3 u4
        rcases hn with e0|e1|e2|e3|e4
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
        · apply e4
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 4) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 4 := by compute_degree
      omega
  rw [(monic10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=10 := by rw [←hp.natDegree_mul hq,he,degree10]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

open Polynomial
namespace FqSmallGate
variable {K : Type*} [Field K]

noncomputable def P11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : K) : K[X] := X^11+C c10*X^10+C c9*X^9+C c8*X^8+C c7*X^7+C c6*X^6+C c5*X^5+C c4*X^4+C c3*X^3+C c2*X^2+C c1*X+C c0

def Gate11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : K) : Prop :=
  (∀ x : K, x^11+c10*x^10+c9*x^9+c8*x^8+c7*x^7+c6*x^6+c5*x^5+c4*x^4+c3*x^3+c2*x^2+c1*x+c0 ≠ 0)
  ∧ (∀ u0 u1 : K,
      let z9 := (1:K)
      let z8 := c10-u1*z9
      let z7 := c9-u0*z9-u1*z8
      let z6 := c8-u0*z8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      r0 ≠ 0 ∨ r1 ≠ 0)
  ∧ (∀ u0 u1 u2 : K,
      let z8 := (1:K)
      let z7 := c10-u2*z8
      let z6 := c9-u1*z8-u2*z7
      let z5 := c8-u0*z8-u1*z7-u2*z6
      let z4 := c7-u0*z7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 : K,
      let z7 := (1:K)
      let z6 := c10-u3*z7
      let z5 := c9-u2*z7-u3*z6
      let z4 := c8-u1*z7-u2*z6-u3*z5
      let z3 := c7-u0*z7-u1*z6-u2*z5-u3*z4
      let z2 := c6-u0*z6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0)
  ∧ (∀ u0 u1 u2 u3 u4 : K,
      let z6 := (1:K)
      let z5 := c10-u4*z6
      let z4 := c9-u3*z6-u4*z5
      let z3 := c8-u2*z6-u3*z5-u4*z4
      let z2 := c7-u1*z6-u2*z5-u3*z4-u4*z3
      let z1 := c6-u0*z6-u1*z5-u2*z4-u3*z3-u4*z2
      let z0 := c5-u0*z5-u1*z4-u2*z3-u3*z2-u4*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let r4 := c4-u0*z4-u1*z3-u2*z2-u3*z1-u4*z0
      r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0 ∨ r4 ≠ 0)

set_option maxHeartbeats 1400000 in
theorem monic11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : K) : (P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10).Monic := by unfold P11; monicity!
set_option maxHeartbeats 1400000 in
theorem degree11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : K) : (P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10).natDegree=11 := by unfold P11; compute_degree!
set_option maxHeartbeats 1400000 in
theorem form11 {p:K[X]} (hm:p.Monic) (hd:p.natDegree=11) :
    p = P11 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) (p.coeff 5) (p.coeff 6) (p.coeff 7) (p.coeff 8) (p.coeff 9) (p.coeff 10) := by
  have hc : p.coeff 11=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [P11,Finset.sum_range_succ,hc]; ring

set_option maxHeartbeats 1400000 in
theorem irr11 {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : K} (H : Gate11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) : Irreducible (P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) := by
  obtain ⟨H1,H2,H3,H4,H5⟩ := H
  have noSmall (p f:K[X]) (hm:p.Monic) (hp : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4 ∨ p.natDegree=5) (ph : p*f=P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) : False := by
    rcases hp with h1|h2|h3|h4|h5
    · have px : p=X+C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f:K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul,eval_add,eval_X,eval_C] at he
      exact H1 (-(p.coeff 0)) (by simpa [P11] using he.symm)
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      have hform : p=X^2+C u1*X+C u0 := by
        have hc : p.coeff 2=1 := h2 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h2]; simp [Finset.sum_range_succ,hc,u0,u1]; ring
      let z9 := (1:K)
      let z8 := c10-u1*z9
      let z7 := c9-u0*z9-u1*z8
      let z6 := c8-u0*z8-u1*z7
      let z5 := c7-u0*z7-u1*z6
      let z4 := c6-u0*z6-u1*z5
      let z3 := c5-u0*z5-u1*z4
      let z2 := c4-u0*z4-u1*z3
      let z1 := c3-u0*z3-u1*z2
      let z0 := c2-u0*z2-u1*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let g : K[X] := X^9+C z8*X^8+C z7*X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10=p*g+(C r1*X+C r0) := by
        rw [hform]
        dsimp [P11,g,z9,z8,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r1*X+C r0 = P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 := H2 u0 u1
        rcases hn with e0|e1
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r1*X+C r0 : K[X]).natDegree ≤ 1 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      have hform : p=X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 3=1 := h3 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h3]; simp [Finset.sum_range_succ,hc,u0,u1,u2]; ring
      let z8 := (1:K)
      let z7 := c10-u2*z8
      let z6 := c9-u1*z8-u2*z7
      let z5 := c8-u0*z8-u1*z7-u2*z6
      let z4 := c7-u0*z7-u1*z6-u2*z5
      let z3 := c6-u0*z6-u1*z5-u2*z4
      let z2 := c5-u0*z5-u1*z4-u2*z3
      let z1 := c4-u0*z4-u1*z3-u2*z2
      let z0 := c3-u0*z3-u1*z2-u2*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let g : K[X] := X^8+C z7*X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10=p*g+(C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P11,g,z8,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r2*X^2+C r1*X+C r0 = P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 := H3 u0 u1 u2
        rcases hn with e0|e1|e2
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 2 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      have hform : p=X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 4=1 := h4 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h4]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3]; ring
      let z7 := (1:K)
      let z6 := c10-u3*z7
      let z5 := c9-u2*z7-u3*z6
      let z4 := c8-u1*z7-u2*z6-u3*z5
      let z3 := c7-u0*z7-u1*z6-u2*z5-u3*z4
      let z2 := c6-u0*z6-u1*z5-u2*z4-u3*z3
      let z1 := c5-u0*z5-u1*z4-u2*z3-u3*z2
      let z0 := c4-u0*z4-u1*z3-u2*z2-u3*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let g : K[X] := X^7+C z6*X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10=p*g+(C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P11,g,z7,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2,r3]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r3*X^3+C r2*X^2+C r1*X+C r0 = P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 := H4 u0 u1 u2 u3
        rcases hn with e0|e1|e2|e3
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 3 := by compute_degree
      omega
    · let u0 := p.coeff 0
      let u1 := p.coeff 1
      let u2 := p.coeff 2
      let u3 := p.coeff 3
      let u4 := p.coeff 4
      have hform : p=X^5+C u4*X^4+C u3*X^3+C u2*X^2+C u1*X+C u0 := by
        have hc : p.coeff 5=1 := h5 ▸ hm.coeff_natDegree
        calc p = _ := p.as_sum_range_C_mul_X_pow
             _ = _ := by rw [h5]; simp [Finset.sum_range_succ,hc,u0,u1,u2,u3,u4]; ring
      let z6 := (1:K)
      let z5 := c10-u4*z6
      let z4 := c9-u3*z6-u4*z5
      let z3 := c8-u2*z6-u3*z5-u4*z4
      let z2 := c7-u1*z6-u2*z5-u3*z4-u4*z3
      let z1 := c6-u0*z6-u1*z5-u2*z4-u3*z3-u4*z2
      let z0 := c5-u0*z5-u1*z4-u2*z3-u3*z2-u4*z1
      let r0 := c0-u0*z0
      let r1 := c1-u0*z1-u1*z0
      let r2 := c2-u0*z2-u1*z1-u2*z0
      let r3 := c3-u0*z3-u1*z2-u2*z1-u3*z0
      let r4 := c4-u0*z4-u1*z3-u2*z2-u3*z1-u4*z0
      let g : K[X] := X^6+C z5*X^5+C z4*X^4+C z3*X^3+C z2*X^2+C z1*X+C z0
      have eqn : P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10=p*g+(C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0) := by
        rw [hform]
        dsimp [P11,g,z6,z5,z4,z3,z2,z1,z0,r0,r1,r2,r3,r4]
        simp only [map_sub,map_mul,map_one]
        ring
      have dv : p ∣ C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 := by
        refine ⟨f-g,?_⟩
        calc C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 = P11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10-p*g := by rw [eqn]; abel
             _ = p*(f-g) := by rw [←ph,mul_sub]
      have nz : (C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]) ≠ 0 := by
        intro hz
        have hn : r0≠0 ∨ r1≠0 ∨ r2≠0 ∨ r3≠0 ∨ r4≠0 := H5 u0 u1 u2 u3 u4
        rcases hn with e0|e1|e2|e3|e4
        · apply e0
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 0) hz)
        · apply e1
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 1) hz)
        · apply e2
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 2) hz)
        · apply e3
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 3) hz)
        · apply e4
          simpa [coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using (congrArg (fun f:K[X] => f.coeff 4) hz)
      have lo := natDegree_le_of_dvd dv nz
      have hi : (C r4*X^4+C r3*X^3+C r2*X^2+C r1*X+C r0 : K[X]).natDegree ≤ 4 := by compute_degree
      omega
  rw [(monic11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10).irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    have d := degree11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    rw [h,natDegree_one] at d
    contradiction
  · intro p q hp hq he
    have hdeg : p.natDegree+q.natDegree=11 := by rw [←hp.natDegree_mul hq,he,degree11]
    by_cases h : p.natDegree=0
    · exact Or.inl h
    by_cases h' : q.natDegree=0
    · exact Or.inr h'
    rcases le_total p.natDegree q.natDegree with H|H
    · exact (noSmall p q hp (by omega) he).elim
    · exact (noSmall q p hq (by omega) ((mul_comm q p).trans he)).elim

end FqSmallGate

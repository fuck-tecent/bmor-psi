import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsConeAlgebra
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkSpace

/- Lift the homogeneous basis to characteristic zero and use weights on
coefficients to pass to complete spaces of convergent series. -/

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
variable {ι J : Type}

def tower (d : ℤ) (x : Lat ι) : Lat (Option ι) := fun i => i.elim d x

def cols (e : J → Lat ι) (j : Option J) : Lat (Option ι) :=
  tower 1 (j.elim 0 e)

lemma cols_height (e : J → Lat ι) (j : Option J) : cols e j none = 1 := rfl

lemma cols_bound {e : J → Lat ι} {D : ℕ} (hd : ∀ j i, |e j i| ≤ D)
    (j : Option J) (i : Option ι) : |cols e j i| ≤ ↑(D+1) := by
  cases i with
  | none => rw [cols_height, abs_one]; omega
  | some i =>
    cases j with
    | none => change |(0:ℤ)| ≤ _; rw [abs_zero]; positivity
    | some j => exact (hd j i).trans (by omega)

variable [Fintype J]

lemma lin_cols (e : J → Lat ι) (a : Option J → ℕ) :
    lin (cols e) a =
      tower ((a none:ℤ) + ∑ j, (a (some j):ℤ)) (lin e (a ∘ some)) := by
  funext i
  rw [lin_apply, Fintype.sum_option]
  cases i with
  | none => simp only [cols_height, mul_one]; rfl
  | some i =>
    change ↑(a none) * (0:ℤ) + (∑ j, ↑(a (some j)) * e j i) = lin e _ i
    rw [lin_apply, mul_zero, zero_add]
    rfl

variable {e : J → Lat ι}

def down (x : sat (cols e)) : sat e :=
  ⟨x.val ∘ some, by
    obtain ⟨m,a,hm,ha⟩ := x.property
    rw [lin_cols] at ha
    exact ⟨m,a ∘ some,hm,funext fun i => congrFun ha (some i)⟩⟩

lemma tower_exists (x : sat e) : ∃ d : ℕ, tower d x.val ∈ sat (cols e) := by
  obtain ⟨m,a,hm,ha⟩ := x.property
  let d := ∑ j, a j
  have hd : d ≤ m*d := Nat.le_mul_of_pos_left d hm
  let b : Option J → ℕ := fun j => j.elim (m*d-d) a
  refine ⟨d,m,b,hm,?_⟩
  rw [lin_cols]
  funext i
  cases i with
  | none =>
    change m • (d:ℤ) = ↑(m*d-d) + ∑ j, (a j : ℤ)
    rw [nsmul_eq_mul, ← Nat.cast_sum, Nat.cast_sub hd, Nat.cast_mul]
    exact (sub_add_cancel _ _).symm
  | some i => exact congrFun ha i

open scoped Classical in
def height (x : sat e) : ℕ := Nat.find (tower_exists x)

lemma tower_height (x : sat e) : tower (height x) x.val ∈ sat (cols e) := by
  classical
  exact Nat.find_spec (tower_exists x)

lemma height_le {x : sat e} {d : ℕ} (h : tower d x.val ∈ sat (cols e)) : height x ≤ d := by
  classical
  exact Nat.find_min' (tower_exists x) h

def up (x : sat e) : sat (cols e) := ⟨_,tower_height x⟩

lemma down_up (x : sat e) : down (up x) = x := rfl

lemma ht_up (x : sat e) : ht none (up x) = height x := rfl

lemma down_atom (e : J → Lat ι) (j : J) : down (atom (cols e) (some j)) = atom e j := rfl

lemma down_add (x y : sat (cols e)) : down (x+y) = down x + down y := rfl

lemma tower_of_sat (x : sat (cols e)) : tower (ht none x) (down x).val = x.val := by
  funext i
  cases i <;> rfl

lemma down_ht (x : sat (cols e)) : (height (down x):ℤ) ≤ ht none x := by
  have hx := ht_nonneg (cols_height e) x
  have hy : tower (ht none x).toNat (down x).val ∈ sat (cols e) := by
    rw [Int.toNat_of_nonneg hx, tower_of_sat]
    exact x.property
  have := height_le hy
  omega

lemma tower_add (d k : ℤ) (x y : Lat ι) :
    tower (d+k) (x+y) = tower d x + tower k y := by
  funext i
  cases i <;> rfl

lemma tower_nsmul (m : ℕ) (d : ℤ) (x : Lat ι) :
    tower (m • d) (m • x) = m • tower d x := by
  funext i
  cases i <;> rfl

lemma tower_mem {x : sat e} {d : ℕ} : tower d x.val ∈ sat (cols e) ↔ height x ≤ d := by
  refine ⟨height_le,fun h => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : tower k (0 : Lat ι) ∈ sat (cols e) := by
    have he : tower (k:ℤ) (0 : Lat ι) = k • cols e none := by
      rw [← show tower 1 (0 : Lat ι) = cols e none from rfl, ← tower_nsmul, smul_zero,
        nsmul_eq_mul, mul_one]
    exact he.symm ▸ (sat (cols e)).nsmul_mem (gen_mem _ none) k
  rw [Nat.cast_add, ← add_zero x.val, tower_add]
  exact (sat (cols e)).add_mem (tower_height x) hk

lemma height_zero : height (0 : sat e) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply height_le
  rw [Nat.cast_zero, show tower 0 (0 : sat e).val = 0 by funext i; cases i <;> rfl]
  exact (sat _).zero_mem

lemma height_atom (e : J → Lat ι) (j : J) : height (atom e j) ≤ 1 := by
  apply height_le
  rw [Nat.cast_one]
  exact gen_mem (cols e) (some j)

lemma height_add (x y : sat e) : height (x+y) ≤ height x + height y := by
  apply height_le
  rw [Nat.cast_add, AddSubmonoid.coe_add, tower_add]
  exact (sat _).add_mem (tower_height x) (tower_height y)

lemma height_nsmul (m : ℕ) (x : sat e) : height (m • x) ≤ m * height x := by
  apply height_le
  rw [Nat.cast_mul, ← nsmul_eq_mul, show (m • x).val = m • x.val from rfl, tower_nsmul]
  exact (sat _).nsmul_mem (tower_height x) m

lemma height_lower {m : ℕ} (hm : 0 < m) (x : sat e) :
    m * height x ≤ height (m • x) + m := by
  by_contra! h
  have hx : 0 < height x := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at h
    omega)
  have hs : tower (m*(height x - 1) : ℕ) (m • x).val ∈ sat (cols e) :=
    tower_mem.mpr (by rw [Nat.mul_sub, mul_one]; omega)
  rw [Nat.cast_mul, ← nsmul_eq_mul, show (m • x).val = m • x.val from rfl, tower_nsmul] at hs
  have := height_le (x:=x) (sat_down hm hs)
  omega
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ι J K M : Type} [Fintype J] [Field K] {e : J → Lat ι}

lemma term_induction [AddCommMonoid M] (f : AddMonoidAlgebra K M)
    {motive : AddMonoidAlgebra K M → Prop}
    (basis : ∀ x, motive (term K x))
    (add : ∀ f h, motive f → motive h → motive (f+h))
    (smul : ∀ (c : K) f, motive f → motive (c • f)) : motive f :=
  AddMonoidAlgebra.induction_on f basis add smul

def byTerms {N : Type} [AddCommGroup N] [Module K N] (v : M → N) :
    AddMonoidAlgebra K M →ₗ[K] N :=
  (Finsupp.lsum K (fun i => LinearMap.toSpanSingleton K N (v i))).comp
    (coeffLinearEquiv K).toLinearMap

lemma byTerms_apply [AddCommMonoid M] {N : Type} [AddCommGroup N] [Module K N]
    (v : M → N) (x : M) : byTerms (K:=K) v (term K x) = v x := by
  change Finsupp.lsum K _ (Finsupp.single x (1:K)) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

def rise (K : Type) [Field K] : ConeRing K e →ₗ[K] ConeRing K (cols e) :=
  byTerms (fun x => term K (up x))

def fall (K : Type) [Field K] : ConeRing K (cols e) →ₗ[K] ConeRing K e :=
  byTerms (fun x => if (height (down x):ℤ) = ht none x then term K (down x) else 0)

lemma rise_term (K : Type) [Field K] (x : sat e) : rise K (term K x) = term K (up x) :=
  byTerms_apply _ _

lemma fall_term (K : Type) [Field K] (x : sat (cols e)) :
    fall K (term K x) = if (height (down x):ℤ) = ht none x then term K (down x) else 0 :=
  byTerms_apply _ _

lemma fall_rise (f : ConeRing K e) : fall K (rise K f) = f := by
  induction f using term_induction with
  | basis x => rw [rise_term, fall_term, down_up, ht_up, ite_eq_left rfl]
  | add f h hf hh => rw [map_add, map_add, hf, hh]
  | smul c f hf => rw [map_smul, map_smul, hf]

def T (K : Type) [Field K] (e : J → Lat ι) := term K (atom (cols e) none)

lemma fall_T (f : ConeRing K (cols e)) : fall K (f * T K e) = 0 := by
  induction f using term_induction with
  | basis x =>
    rw [T, ← term_add, fall_term]
    apply ite_eq_right
    rw [down_add, show down (atom (cols e) none) = 0 from rfl, add_zero]
    change (height (down x):ℤ) ≠ ht none x + 1
    have := down_ht x
    omega
  | add f h hf hh => rw [add_mul, map_add, hf, hh, zero_add]
  | smul c f hf => rw [smul_mul_assoc, map_smul, hf, smul_zero]

lemma split_ht (x : sat (cols e)) (h : (height (down x):ℤ) < ht none x) :
    ∃ y : sat (cols e), x = y + atom (cols e) none := by
  have hy : tower (ht none x - 1).toNat (down x).val ∈ sat (cols e) :=
    tower_mem.mpr (by omega)
  refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
  change x.val = tower (ht none x - 1).toNat (down x).val + tower 1 0
  rw [← tower_add, add_zero, show (((ht none x - 1).toNat : ℤ) + 1) = ht none x by omega,
    tower_of_sat]

lemma rise_fall {N : Type} [AddCommGroup N] [Module K N]
    (φ : ConeRing K (cols e) →ₗ[K] N) (hφ : ∀ f, φ (f * T K e) = 0)
    (f : ConeRing K (cols e)) : φ (rise K (fall K f)) = φ f := by
  induction f using term_induction with
  | basis x =>
    rw [fall_term]
    split_ifs with hx
    · have he : up (down x) = x := Subtype.ext (by
        change tower (height (down x)) (down x).val = x.val
        rw [hx, tower_of_sat])
      rw [rise_term, he]
    obtain ⟨y,hy⟩ := split_ht x (lt_of_le_of_ne (down_ht x) hx)
    rw [map_zero, map_zero, hy, term_add]
    exact (hφ _).symm
  | add f h hf hh => rw [map_add, map_add, map_add, hf, hh, map_add]
  | smul c f hf => rw [map_smul, map_smul, map_smul, hf, map_smul]
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra Module

variable {ι J S K : Type} [Fintype J] [Fintype S] [Field K] {e : J → Lat ι}
  {v : S → sat (cols e)} {P : Option ι → ConeRing K (cols e)}

def fill (n : ℕ) (u : S × (ι → ℕ)) : S × (Option ι → ℕ) :=
  (u.1,fun i => i.elim n u.2)

omit [Fintype S] in
lemma fill_cases {motive : S × (Option ι → ℕ) → Prop}
    (u : S × (Option ι → ℕ)) (h : ∀ n z, motive (fill n z)) : motive u := by
  have he : fill (u.2 none) (u.1, u.2 ∘ some) = u :=
    Prod.ext rfl (funext fun i => by cases i <;> rfl)
  exact he ▸ h _ (u.1, u.2 ∘ some)

variable [Fintype ι]

omit [Fintype S] in
lemma vector_succ (hP : P none = T K e) (v : S → sat (cols e)) (n : ℕ) (z : S × (ι → ℕ)) :
    vector P v (fill (n+1) z) = vector P v (fill n z) * T K e := by
  simp only [vector, powers, Fintype.prod_option, fill, Option.elim_none, Option.elim_some,
    hP, pow_succ]
  ring

def floorVec (P : Option ι → ConeRing K (cols e)) (v : S → sat (cols e))
    (z : S × (ι → ℕ)) : ConeRing K e :=
  fall K (vector P v (fill 0 z))

def BlockBasis.select (h : BlockBasis P v) :
    ConeRing K (cols e) →ₗ[K] (S × (ι → ℕ) →₀ K) :=
  h.basis.constr K (fun u =>
    if u.2 none = 0 then Finsupp.single (u.1,u.2 ∘ some) 1 else 0)

lemma BlockBasis.select_apply (h : BlockBasis P v) (n : ℕ) (z : S × (ι → ℕ)) :
    h.select (vector P v (fill n z)) = if n = 0 then Finsupp.single z 1 else 0 := by
  rw [select, ← h.coe_basis, Basis.constr_basis]
  rfl

lemma BlockBasis.select_T (h : BlockBasis P v) (hP : P none = T K e)
    (f : ConeRing K (cols e)) : h.select (f * T K e) = 0 := by
  let L := h.select.comp (LinearMap.mulRight K (T K e))
  have hl : L = 0 := by
    apply h.basis.ext
    intro u
    induction u using fill_cases with
    | h n z =>
      rw [h.coe_basis]
      change h.select (vector P v (fill n z) * T K e) = 0
      rw [← vector_succ hP, select_apply, ite_eq_right (Nat.succ_ne_zero _)]
  exact DFunLike.congr_fun hl f

def BlockBasis.floorRepr (h : BlockBasis P v) (hP : P none = T K e) :
    ConeRing K e ≃ₗ[K] (S × (ι → ℕ) →₀ K) := by
  refine LinearEquiv.ofLinearMap (h.select.comp (rise K))
    (Finsupp.linearCombination K (floorVec P v)) ?_ ?_
  · apply Finsupp.lhom_ext
    intro z c
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, LinearMap.comp_apply,
      floorVec, rise_fall h.select (h.select_T hP), select_apply, ite_eq_left rfl,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  have he : (Finsupp.linearCombination K (floorVec P v)).comp h.select = fall K := by
    apply h.basis.ext
    intro u
    induction u using fill_cases with
    | h n z =>
      rw [h.coe_basis, LinearMap.comp_apply, select_apply]
      cases n with
      | zero => rw [ite_eq_left rfl, Finsupp.linearCombination_single, one_smul]; rfl
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero _), map_zero, vector_succ hP, fall_T]
  rw [← LinearMap.comp_assoc, he]
  exact LinearMap.ext fun f => fall_rise f

def BlockBasis.floorBasis (h : BlockBasis P v) (hP : P none = T K e) :
    Basis (S × (ι → ℕ)) K (ConeRing K e) := Basis.ofRepr (h.floorRepr hP)

lemma BlockBasis.coe_floorBasis (h : BlockBasis P v) (hP : P none = T K e) :
    ⇑(h.floorBasis hP) = floorVec P v := by
  funext z
  change Finsupp.linearCombination K (floorVec P v) (Finsupp.single z 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra Module

abbrev Layer {X : Type} (d : X → ℕ) (r : ℕ) := {x : X // d x = r}

variable {K U X : Type} [Field K] {du : U → ℕ} {dx : X → ℕ}

def Graded (du : U → ℕ) (dx : X → ℕ) (f : U → AddMonoidAlgebra K X) : Prop :=
  ∀ u x, (f u).coeff x ≠ 0 → dx x = du u

def layerMat (du : U → ℕ) (dx : X → ℕ) (f : U → AddMonoidAlgebra K X)
    (n : ℕ) : Matrix (Layer dx n) (Layer du n) K :=
  Matrix.of fun x u => (f u.val).coeff x.val

variable {b : Basis U K (AddMonoidAlgebra K X)}

lemma graded_col (h : Graded du dx b) (n : ℕ) [Fintype (Layer du n)] :
    LinearIndependent K (layerMat du dx b n).col := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp
    (b.linearIndependent.comp (fun u : Layer du n => u.val) Subtype.val_injective)
  apply AddMonoidAlgebra.ext
  ext x
  change coordinate K x _ = 0
  rw [map_sum]
  simp only [Function.comp_apply, map_smul, coordinate_apply]
  by_cases hx : dx x = n
  · have he := congrFun hc (⟨x,hx⟩ : Layer dx n)
    rw [Finset.sum_apply] at he
    exact he
  refine sum_eq_zero fun u _ => ?_
  rw [show (b u.val).coeff x = 0 from by
    by_contra hz
    exact hx ((h _ _ hz).trans u.property), smul_zero]

lemma graded_row [AddCommMonoid X] (h : Graded du dx b) (n : ℕ) [Fintype (Layer dx n)] :
    LinearIndependent K (layerMat du dx b n).row := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc x
  let L : AddMonoidAlgebra K X →ₗ[K] K :=
    ∑ y : Layer dx n, c y • coordinate K y.val
  have hL : L = 0 := by
    apply b.ext
    intro u
    rw [show L = _ from rfl, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, coordinate_apply]
    by_cases hu : du u = n
    · have he := congrFun hc (⟨u,hu⟩ : Layer du n)
      rw [Finset.sum_apply] at he
      exact he
    refine sum_eq_zero fun y _ => ?_
    rw [show (b u).coeff y.val = 0 from by
      by_contra hz
      exact hu ((h _ _ hz).symm.trans y.property), smul_zero]
  have he := DFunLike.congr_fun hL (term K x.val)
  dsimp only [L] at he
  rw [LinearMap.sum_apply, sum_eq_single_of_mem x (mem_univ x)] at he
  · simpa only [LinearMap.smul_apply, coordinate_apply, term, coeff_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, LinearMap.zero_apply] using he
  intro y _ hy
  rw [LinearMap.smul_apply, coordinate_apply, term, coeff_single,
    Finsupp.single_eq_of_ne (show y.val ≠ x.val from fun e => hy (Subtype.ext e)), smul_zero]

lemma graded_card [AddCommMonoid X] (h : Graded du dx b) (n : ℕ)
    [Fintype (Layer dx n)] [Fintype (Layer du n)] :
    Fintype.card (Layer du n) = Fintype.card (Layer dx n) := by
  exact le_antisymm
    (by simpa only [finrank_pi] using (graded_col h n).fintype_card_le_finrank)
    (by simpa only [finrank_pi] using (graded_row h n).fintype_card_le_finrank)
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ι J K R : Type} [Fintype J] [CommRing R] [Field K] {e : J → Lat ι}

def param (e : J → Lat ι) (c : J → R) (i : Option ι) :
    AddMonoidAlgebra R (sat (cols e)) :=
  i.elim (single (atom (cols e) none) 1)
    (fun a => ∑ j, single (atom (cols e) (some j)) ((e j a : R)*c j))

lemma param_none (e : J → Lat ι) (c : J → K) : param e c none = T K e := rfl

lemma param_some (e : J → Lat ι) (c : J → K) (i : ι) :
    param e c (some i) = ∑ j, ((e j i : K)*c j) • term K (atom (cols e) (some j)) := by
  simp only [param, Option.elim_some, term, smul_single, smul_eq_mul, mul_one]

lemma param_map {A : Type} [CommRing A] (e : J → Lat ι) (c : J → R) (φ : R →+* A)
    (i : Option ι) :
    mapRingHom _ φ (param e c i) = param e (φ ∘ c) i := by
  cases i <;>
    simp only [param, Option.elim_none, Option.elim_some, mapRingHom_single, map_one, map_sum,
      map_mul, map_intCast, Function.comp_apply]

lemma param_form (e : J → Lat ι) (c : J → K) (i : Option ι) :
    LinearForm none (param e c i) := by
  intro d r
  cases i with
  | none => exact slice_mul_term none d (atom (cols e) none) r
  | some i =>
    rw [param_some, mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, slice_mul_term, mul_smul_comm]
    rfl

def Nondeg (e : J → Lat ι) (c : J → K) : Prop := NoZeros (param e c)

variable [Fintype ι]

def FullRank (e : J → Lat ι) : Prop := ∃ b : ι → J, Function.Injective (lin (e ∘ b))

omit [Fintype J] in
lemma full_cols (h : FullRank e) : FullRank (cols e) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨Option.map b,?_⟩
  have he : cols e ∘ Option.map b = cols (e ∘ b) := by
    funext i
    cases i <;> rfl
  rw [he]
  intro a d ha
  rw [lin_cols, lin_cols] at ha
  have ht : a ∘ some = d ∘ some := hb (funext fun i => congrFun ha (some i))
  funext i
  cases i with
  | none =>
    have h1 := congrFun ha none
    change (a none:ℤ) + (∑ j, (a (some j):ℤ)) = (d none:ℤ) + (∑ j, (d (some j):ℤ)) at h1
    have he' (j) : a (some j) = d (some j) := congrFun ht j
    simp only [he', add_left_inj] at h1
    omega
  | some i => exact congrFun ht i

def dimCap (ι : Type) [Fintype ι] (D : ℕ) := rankCap (Option ι) (D+1)

theorem free_parameters (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {c : J → K} (hi : FullRank e) (hn : Nondeg e c) :
    ∃ (S : Type) (_ : Fintype S) (v : S → sat (cols e)), BlockBasis (param e c) v ∧
      ∀ D : ℕ, (∀ j i, |e j i| ≤ D) → Fintype.card S ≤ dimCap ι D := by
  obtain ⟨b,hb⟩ := full_cols hi
  obtain ⟨S,_,v,hv⟩ := block_basis p hn (cols_height e) (param_form e c) b hb
  exact ⟨S,‹_›,v,hv,fun D hd => hv.card_le (param_form e c) (cols_height e) (cols_bound hd)⟩
end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open AddMonoidAlgebra

variable {ι J K R S : Type} [Fintype J] [CommRing R] [Field K] {e : J → Lat ι}

lemma up_inj : Function.Injective (up (e:=e)) :=
  Function.LeftInverse.injective down_up

lemma fall_coeff (f : ConeRing K (cols e)) (x : sat e) :
    (fall K f).coeff x = f.coeff (up x) := by
  classical
  induction f using term_induction with
  | basis y =>
    rw [fall_term]
    split_ifs with h
    · have he : up (down y) = y := Subtype.ext (by
        change tower (height (down y)) (down y).val = y.val
        rw [h, tower_of_sat])
      rw [term, term, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by rw [← he, down_up, up_inj.eq_iff]) rfl rfl
    have hx : up x ≠ y := by
      rintro rfl
      exact h rfl
    rw [term, coeff_single, Finsupp.single_eq_of_ne hx]; rfl
  | add f g hf hg =>
    rw [map_add, coeff_add, Finsupp.add_apply, hf, hg, coeff_add, Finsupp.add_apply]
  | smul c f hf => rw [map_smul, coeff_smul, Finsupp.smul_apply, hf, coeff_smul, Finsupp.smul_apply]

variable [Fintype ι]

def ord (v : S → sat (cols e)) (u : S × (ι → ℕ)) : ℕ :=
  (ht none (v u.1)).toNat + ∑ i, u.2 i

lemma ord_eq (v : S → sat (cols e)) (u : S × (ι → ℕ)) :
    (ord v u : ℤ) = wt none v (fill 0 u) := by
  rw [ord, Nat.cast_add, Int.toNat_of_nonneg (ht_nonneg (cols_height e) _),
    Nat.cast_sum, wt, Fintype.sum_option]
  simp only [fill, Option.elim_none, Option.elim_some, Nat.cast_zero, zero_add, add_comm]

lemma floor_graded (c : J → K) (v : S → sat (cols e)) :
    Graded (ord v) height (floorVec (param e c) v) := by
  intro u x hx
  rw [floorVec, fall_coeff] at hx
  have he := (vector_hom (param_form e c) v (fill 0 u)).coeff (up x) hx
  rw [ht_up, ← ord_eq] at he
  exact_mod_cast he

def floorIntegral (c : J → R) (v : S → sat (cols e)) (u : S × (ι → ℕ)) :
    AddMonoidAlgebra R (sat e) :=
  ofCoeff (Finsupp.comapDomain up
    (powers (param e c) (fill 0 u).2 * single (v u.1) (1:R)).coeff up_inj.injOn)

lemma map_floor (φ : R →+* K) (c : J → R) (v : S → sat (cols e)) (u : S × (ι → ℕ)) :
    mapRingHom _ φ (floorIntegral c v u) = floorVec (param e (φ ∘ c)) v u := by
  have h : mapRingHom _ φ (powers (param e c) (fill 0 u).2 * single (v u.1) (1:R)) =
      vector (param e (φ ∘ c)) v (fill 0 u) := by
    simp only [vector, powers, map_mul, map_prod, map_pow, param_map, mapRingHom_single,
      map_one, term]
    rfl
  apply AddMonoidAlgebra.ext
  ext x
  rw [floorVec, fall_coeff, ← h, coeff_mapRingHom, coeff_mapRingHom, floorIntegral,
    coeff_ofCoeff, Finsupp.comapDomain_apply]

lemma coord_bound (e : J → Lat ι) : ∃ D : ℕ, ∀ j i, |e j i| ≤ D := by
  let d (j : J) := univ.sup (fun i => (e j i).natAbs)
  refine ⟨univ.sup d,fun j i => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show (e j i).natAbs ≤ univ.sup d from
    (le_sup (f:=fun i => (e j i).natAbs) (mem_univ i)).trans (le_sup (f:=d) (mem_univ j)))

lemma finite_height (e : J → Lat ι) (n : ℕ) : {x : sat e | height x ≤ n}.Finite := by
  obtain ⟨D,hD⟩ := coord_bound (cols e)
  let f : {x : sat e // height x ≤ n} → box (cols e) (n*D) := fun x =>
    ⟨up x.val,fun i => by
      apply (abs_le_ht (cols_height e) hD _ i).trans
      rw [ht_up, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr x.property) (Int.natCast_nonneg D)⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f (fun _ _ he =>
    Subtype.ext (up_inj (congrArg Subtype.val he))))

lemma tendsto_height (e : J → Lat ι) : Tendsto (height (e:=e)) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact eventually_cofinite.mpr ((finite_height e n).subset
    (fun _ hx => (lt_of_not_ge hx).le))

lemma height_layer (e : J → Lat ι) (n : ℕ) : Finite (Layer (height (e:=e)) n) :=
  (Set.finite_coe_iff (s:={x : sat e | height x = n})).mpr
    ((finite_height e n).subset fun _ h => le_of_eq h)

lemma ord_layer [Fintype S] (v : S → sat (cols e)) (n : ℕ) : Finite (Layer (ord v) n) := by
  let f : Layer (ord v) n → S × (ι → Fin (n+1)) := fun u =>
    (u.val.1,fun i => ⟨u.val.2 i,by
      have h := single_le_sum (f:=u.val.2) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have he := u.property
      rw [ord] at he
      omega⟩)
  exact Finite.of_injective f (fun x y he => Subtype.ext (Prod.ext
    (congrArg (fun z : S × (ι → Fin (n+1)) => z.1) he)
    (funext fun i => congrArg (fun z : S × (ι → Fin (n+1)) => (z.2 i).val) he)))

lemma floor_zero (P : Option ι → ConeRing K (cols e)) (v : S → sat (cols e)) (i : S) :
    floorVec P v (i,0) = fall K (term K (v i)) := by
  simp [floorVec, vector, fill, powers, Fintype.prod_option]

lemma BlockBasis.minimal [Fintype S] {P : Option ι → ConeRing K (cols e)}
    {v : S → sat (cols e)} (h : BlockBasis P v) (ht : P none = T K e) (i : S) :
    (height (down (v i)):ℤ) = KmsFkm.Toric.ht none (v i) := by
  have hh := (h.floorBasis ht).ne_zero (i,0)
  rw [h.coe_floorBasis ht, floor_zero, fall_term] at hh
  exact of_not_not (fun hn => hh (ite_eq_right hn))
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Matrix Module

variable {p : ℕ} [Fact p.Prime] {U X : Type}

lemma unit_of_red {x : padicValSubring p} (h : padicRed p x ≠ 0) : IsUnit x := by
  have ht : ‖(x:ℂ_[p])‖ = 1 :=
    le_antisymm x.property (not_lt.mp (mt (padicRed_eq_zero_iff p x).mpr h))
  let y : padicValSubring p := ⟨(x:ℂ_[p])⁻¹,by
    rw [mem_padicValSubring, norm_inv, ht, inv_one]⟩
  exact IsUnit.of_mul_eq_one y (Subtype.ext (mul_inv_cancel₀
    (norm_ne_zero_iff.mp (ht ▸ one_ne_zero))))

lemma integral_inverse [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
    (A : Matrix X U (padicValSubring p)) (e : X ≃ U)
    (hA : LinearIndependent (PadicResidueField p) (A.map (padicRed p)).col) :
    ∃ B : Matrix U X (padicValSubring p), B * A = 1 ∧ A * B = 1 := by
  let C := A.submatrix id e
  have hC : LinearIndependent (PadicResidueField p) ((padicRed p).mapMatrix C).col :=
    hA.comp e e.injective
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hC))
  have h : IsUnit C.det := unit_of_red (by rw [(padicRed p).map_det C]; exact hd.ne_zero)
  refine ⟨C⁻¹.submatrix e.symm id,?_,?_⟩
  · apply Matrix.ext
    intro i j
    have he := congrArg (fun M : Matrix X X (padicValSubring p) => M (e.symm i) (e.symm j))
      (C.nonsing_inv_mul h)
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, C, id_eq, Equiv.apply_symm_apply,
      Matrix.one_apply, e.symm.injective.eq_iff] using he
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, ← e.sum_comp]
  have he := congrArg (fun M : Matrix X X (padicValSubring p) => M i j) (C.mul_nonsing_inv h)
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, C, id_eq, Equiv.symm_apply_apply] using he

variable {du : U → ℕ} {dx : X → ℕ} [AddCommMonoid X]
  {b : Basis U (PadicResidueField p) (AddMonoidAlgebra (PadicResidueField p) X)}

def integralMatrix (du : U → ℕ) (dx : X → ℕ) (f : U → AddMonoidAlgebra (padicValSubring p) X)
    (n : ℕ) : Matrix (Layer dx n) (Layer du n) (padicValSubring p) :=
  Matrix.of fun x u => (f u.val).coeff x.val

lemma lift_matrix (h : Graded du dx b) (n : ℕ)
    [Fintype (Layer dx n)] [Fintype (Layer du n)] [DecidableEq (Layer dx n)]
    [DecidableEq (Layer du n)]
    (f : U → AddMonoidAlgebra (padicValSubring p) X)
    (hr : ∀ u, AddMonoidAlgebra.mapRingHom X (padicRed p) (f u) = b u) :
    ∃ B : Matrix (Layer du n) (Layer dx n) (padicValSubring p),
      B * integralMatrix du dx f n = 1 ∧ integralMatrix du dx f n * B = 1 := by
  apply integral_inverse _ (Fintype.equivOfCardEq (graded_card h n).symm)
  have he : (integralMatrix du dx f n).map (padicRed p) = layerMat du dx b n := by
    ext i j
    rw [Matrix.map_apply, integralMatrix, Matrix.of_apply, layerMat, Matrix.of_apply, ← hr,
      AddMonoidAlgebra.coeff_mapRingHom]
  rw [he]
  exact graded_col h n

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open WeightedC0

variable {p : ℕ} [Fact p.Prime] {X Y Z : Type} {dx : X → ℕ} {dy : Y → ℕ} {dz : Z → ℕ}
  {r s : ℝ}

def weight (p : ℕ) [Fact p.Prime] (d : X → ℕ) (r : ℝ) (x : X) : PosReal :=
  dworkRadius p (d x) r

abbrev Series (p : ℕ) [Fact p.Prime] (d : X → ℕ) (r : ℝ) := WeightedC0 p X (weight p d r)

def rad (p : ℕ) [Fact p.Prime] (r : ℝ) (n : ℕ) : ℝ := (dworkRadius p n r).val

lemma rad_pos (p : ℕ) [Fact p.Prime] (r : ℝ) (n : ℕ) : 0 < rad p r n :=
  (dworkRadius p n r).property

lemma rad_add (p : ℕ) [Fact p.Prime] (r : ℝ) (m n : ℕ) :
    rad p r (m+n) = rad p r m * rad p r n := by
  simp only [rad, dworkRadius_val, Nat.cast_add, add_mul]
  exact Real.rpow_add (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _ _

lemma rad_mul (p : ℕ) [Fact p.Prime] (r : ℝ) (m n : ℕ) :
    rad p r (m*n) = rad p ((m:ℝ)*r) n := by
  simp only [rad, dworkRadius_val, Nat.cast_mul]
  congr 1
  ring

lemma rad_mono (hr : 0 ≤ r) {m n : ℕ} (h : m ≤ n) : rad p r m ≤ rad p r n := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr

lemma rad_le (h : r ≤ s) (n : ℕ) : rad p r n ≤ rad p s n := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma rad_one (p : ℕ) [Fact p.Prime] (r : ℝ) : rad p r 1 = (p:ℝ)^r := by simp [rad]

def ket (x : X) : Series p dx r := WeightedC0.single x 1

lemma ket_apply [DecidableEq X] (x y : X) :
    (ket (p:=p) (dx:=dx) (r:=r) x) y = if y = x then 1 else 0 :=
  single_apply _ _ _

lemma norm_ket (x : X) : ‖ket (p:=p) (dx:=dx) (r:=r) x‖ = rad p r (dx x) := by
  rw [ket, norm_single, norm_one, one_mul]; rfl

lemma series_expansion (f : Series p dx r) : HasSum (fun x => f x • ket x) f := by
  convert hasSum_single f using 1
  funext i
  rw [ket, ← single_smul, mul_one]

lemma by_ket {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    {L T : Series p dx r →L[ℂ_[p]] V} (h : ∀ x, L (ket x) = T (ket x)) : L = T := by
  apply ContinuousLinearMap.ext
  intro f
  have a := L.hasSum (series_expansion f)
  have b := T.hasSum (series_expansion f)
  simp only [map_smul, h] at a b
  exact a.unique b

def seriesOp (F : X → Series p dy s) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x, ‖F x‖ ≤ C * rad p r (dx x)) :
    Series p dx r →L[ℂ_[p]] Series p dy s := mkCLM F C hC hF

lemma seriesOp_ket (F : X → Series p dy s) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x, ‖F x‖ ≤ C * rad p r (dx x)) (x : X) :
    seriesOp (dx:=dx) (r:=r) F C hC hF (ket x) = F x := by
  exact (mkCLM_single (w:=weight p dx r) F C hC hF x 1).trans (one_smul _ _)

lemma seriesOp_le (F : X → Series p dy s) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x, ‖F x‖ ≤ C * rad p r (dx x)) :
    ‖seriesOp (dx:=dx) (r:=r) F C hC hF‖ ≤ C := norm_mkCLM_le F C hC hF

lemma norm_by_ket (L : Series p dx r →L[ℂ_[p]] Series p dy s) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ x, ‖L (ket x)‖ ≤ C * rad p r (dx x)) : ‖L‖ ≤ C := by
  let F := fun x => L (ket x)
  have he : L = seriesOp (dx:=dx) (r:=r) F C hC hL :=
    by_ket (fun x => (seriesOp_ket F C hC hL x).symm)
  exact he ▸ seriesOp_le F C hC hL

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {p : ℕ} [Fact p.Prime] {X Y Z : Type} {dx : X → ℕ} {dy : Y → ℕ} {dz : Z → ℕ}
  {r : ℝ}

abbrev Blocks (p : ℕ) [Fact p.Prime] (dx : X → ℕ) (dy : Y → ℕ) :=
  ∀ n, Matrix (Layer dy n) (Layer dx n) (padicValSubring p)

variable [∀ n, Fintype (Layer dy n)]

def column (A : Blocks p dx dy) (x : X) : Series p dy r :=
  ∑ y : Layer dy (dx x), (A (dx x) y ⟨x,rfl⟩ : ℂ_[p]) • ket y.val

lemma norm_column (A : Blocks p dx dy) (x : X) :
    ‖column (r:=r) A x‖ ≤ 1 * rad p r (dx x) := by
  rw [one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rad_pos p _ _).le fun y _ => ?_
  rw [norm_smul, norm_ket, y.property]
  exact mul_le_of_le_one_left (rad_pos p _ _).le (A _ y _).property

def layerOp (A : Blocks p dx dy) : Series p dx r →L[ℂ_[p]] Series p dy r :=
  seriesOp (column A) 1 zero_le_one (norm_column A)

lemma norm_layerOp (A : Blocks p dx dy) : ‖layerOp (r:=r) A‖ ≤ 1 :=
  seriesOp_le _ _ _ _

lemma layerOp_ket (A : Blocks p dx dy) (n : ℕ) (x : Layer dx n) :
    layerOp (r:=r) A (ket x.val) = ∑ y : Layer dy n, (A n y x : ℂ_[p]) • ket y.val := by
  obtain ⟨x,rfl⟩ := x
  exact seriesOp_ket _ _ _ _ x

lemma layerOp_coeff (A : Blocks p dx dy) (x : X) (y : Y) :
    layerOp (r:=r) A (ket x) y = if h : dy y = dx x then
      (A (dx x) ⟨y,h⟩ ⟨x,rfl⟩ : ℂ_[p]) else 0 := by
  classical
  have he := layerOp_ket (r:=r) A (dx x) ⟨x,rfl⟩
  change layerOp _ (ket x) = _ at he
  rw [he, WeightedC0.sum_apply]
  split_ifs with h
  · rw [sum_eq_single_of_mem (⟨y,h⟩ : Layer dy (dx x)) (mem_univ _)]
    · rw [WeightedC0.smul_apply, ket, WeightedC0.single_apply_same, mul_one]
    intro i _ hi
    rw [WeightedC0.smul_apply, ket, WeightedC0.single_apply_ne
      (show y ≠ i.val from fun t => hi (Subtype.ext t.symm)), mul_zero]
  apply sum_eq_zero
  intro i _
  rw [WeightedC0.smul_apply, ket, WeightedC0.single_apply_ne
    (show y ≠ i.val from fun t => h (t.symm ▸ i.property)), mul_zero]

variable [∀ n, Fintype (Layer dx n)]

lemma layerOp_inv [∀ n, DecidableEq (Layer dx n)] (A : Blocks p dx dy) (B : Blocks p dy dx)
    (h : ∀ n, B n * A n = 1) :
    (layerOp (r:=r) B).comp (layerOp A) = ContinuousLinearMap.id ℂ_[p] _ := by
  apply by_ket
  intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  suffices ∀ n (i : Layer dx n),
      layerOp (r:=r) B (layerOp A (ket i.val)) = ket i.val from this _ ⟨x,rfl⟩
  intro n i
  rw [layerOp_ket, map_sum]
  simp only [map_smul, layerOp_ket B n, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have he (j : Layer dx n) : ∑ y : Layer dy n,
      ((A n y i : ℂ_[p]) * (B n j y : ℂ_[p])) = if j = i then 1 else 0 := by
    have hh := congrArg (fun M : Matrix (Layer dx n) (Layer dx n) (padicValSubring p) =>
      (M j i : ℂ_[p])) (h n)
    rw [Matrix.mul_apply, show (↑(∑ x, B n j x * A n x i) : ℂ_[p]) =
      ∑ x, (↑(B n j x * A n x i) : ℂ_[p]) from map_sum (padicValSubring p).subtype _ _] at hh
    simpa only [Subring.coe_mul, Matrix.one_apply,
      apply_ite Subtype.val, Subring.coe_one, Subring.coe_zero, mul_comm] using hh
  simp only [← sum_smul, he, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra Module

variable {p : ℕ} [Fact p.Prime] {X U : Type} {du : U → ℕ} {dx : X → ℕ} {r : ℝ}

def toSeries (dx : X → ℕ) (r : ℝ) : AddMonoidAlgebra ℂ_[p] X →ₗ[ℂ_[p]] Series p dx r :=
  byTerms (fun x => ket x)

lemma toSeries_single (x : X) (c : ℂ_[p]) :
    toSeries dx r (single x c) = c • ket x := by
  change Finsupp.lsum ℂ_[p] _ (Finsupp.single x c) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

lemma toSeries_term [AddCommMonoid X] (x : X) :
    toSeries dx r (term ℂ_[p] x) = ket x := by
  rw [term, toSeries_single, one_smul]

lemma toSeries_coeff (f : AddMonoidAlgebra ℂ_[p] X) (x : X) :
    toSeries dx r f x = f.coeff x := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, WeightedC0.add_apply, hf, hg, coeff_add, Finsupp.add_apply]
  | single i c =>
    rw [toSeries_single, WeightedC0.smul_apply, ket_apply, coeff_single, Finsupp.single_apply]
    by_cases h : x = i
    · subst i; simp
    simp [h,Ne.symm h]

def SplitOp {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ_[p] V] [NormedSpace ℂ_[p] W] (L : V →L[ℂ_[p]] W) : Prop :=
  ∃ T : W →L[ℂ_[p]] V, ‖T‖ ≤ 1 ∧ T.comp L = ContinuousLinearMap.id ℂ_[p] V ∧
    L.comp T = ContinuousLinearMap.id ℂ_[p] W

variable [AddCommMonoid X]

theorem lift_series (du : U → ℕ) (dx : X → ℕ) (r : ℝ)
    (hu : ∀ n, Finite (Layer du n)) (hx : ∀ n, Finite (Layer dx n))
    (b : Basis U (PadicResidueField p) (AddMonoidAlgebra (PadicResidueField p) X))
    (hb : Graded du dx b)
    (f : U → AddMonoidAlgebra (padicValSubring p) X)
    (hr : ∀ u, mapRingHom X (padicRed p) (f u) = b u)
    (hf : Graded du dx (fun u => mapRingHom X (padicValSubring p).subtype (f u))) :
    ∃ L : Series p du r →L[ℂ_[p]] Series p dx r, ‖L‖ ≤ 1 ∧ SplitOp L ∧
      ∀ u, L (ket u) = toSeries dx r (mapRingHom X (padicValSubring p).subtype (f u)) := by
  classical
  let _ : ∀ n, Fintype (Layer du n) := fun n => Fintype.ofFinite _
  let _ : ∀ n, Fintype (Layer dx n) := fun n => Fintype.ofFinite _
  let A : Blocks p du dx := integralMatrix du dx f
  choose B hB hB' using fun n => lift_matrix hb n f hr
  refine ⟨layerOp A,norm_layerOp _,⟨layerOp B,norm_layerOp _,layerOp_inv A B hB,
    layerOp_inv B A hB'⟩,fun u => ?_⟩
  apply WeightedC0.ext
  intro x
  rw [layerOp_coeff, toSeries_coeff]
  split_ifs with he
  · rw [coeff_mapRingHom]
    rfl
  exact (not_not.mp (mt (hf u x) he)).symm


lemma perturb {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ_[p] V] [NormedSpace ℂ_[p] W] [CompleteSpace V]
    {L R : V →L[ℂ_[p]] W} (h : SplitOp L) (he : ‖R - L‖ < 1) :
    ∃ E : V ≃L[ℂ_[p]] W, ∀ v, E v = R v := by
  obtain ⟨T,hT,h1,h2⟩ := h
  let A := ContinuousLinearEquiv.equivOfInverse L T
    (fun x => DFunLike.congr_fun h1 x) (fun x => DFunLike.congr_fun h2 x)
  have hs := (T.opNorm_comp_le (R-L)).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hT).trans_lt he)
  obtain ⟨S,hS,_⟩ := neumann_isUnit _ hs
  refine ⟨S.trans A,fun v => ?_⟩
  change L (S.toContinuousLinearMap v) = R v
  rw [hS, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, map_add, show L (T ((R-L) v)) = (R-L) v from
      DFunLike.congr_fun h2 _, sub_apply, add_sub_cancel]
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open AddMonoidAlgebra Module

variable {ι J K S : Type} [Fintype J] [Fintype ι] {p : ℕ} [Fact p.Prime] {e : J → Lat ι}

abbrev Tor (p : ℕ) [Fact p.Prime] (e : J → Lat ι) (r : ℝ) :=
  Series p (height (e:=e)) r

abbrev Frame (p : ℕ) [Fact p.Prime] (v : S → sat (cols e)) (r : ℝ) :=
  Series p (ord v) r

def coeffLift (c : J → padicValSubring p) := (padicValSubring p).subtype ∘ c

def initial (c : J → ℂ_[p]) (v : S → sat (cols e)) (r : ℝ)
    (u : S × (ι → ℕ)) : Tor p e r :=
  toSeries height r (floorVec (param e c) v u)

lemma lift_leading [Fintype S] {c : J → padicValSubring p}
    {v : S → sat (cols e)} (h : BlockBasis (param e (padicRed p ∘ c)) v) (r : ℝ) :
    ∃ L : Frame p v r →L[ℂ_[p]] Tor p e r,
      ‖L‖ ≤ 1 ∧ SplitOp L ∧ ∀ u, L (ket u) = initial (coeffLift c) v r u := by
  let b := h.floorBasis (param_none e (padicRed p ∘ c))
  have hb : ⇑b = floorVec (param e (padicRed p ∘ c)) v := h.coe_floorBasis _
  obtain ⟨L,hL,hS,he⟩ := lift_series (ord v) height r (ord_layer v) (height_layer e)
    b (by rw [hb]; exact floor_graded _ _) (floorIntegral c v)
    (by intro u; rw [hb, map_floor])
    (by simp only [map_floor]; exact floor_graded _ _)
  refine ⟨L,hL,hS,fun u => ?_⟩
  rw [he, map_floor]
  rfl

def liftTeich (p : ℕ) [Fact p.Prime] (a : AlgebraicClosure (ZMod p)) : padicValSubring p :=
  ⟨teichLift p a,norm_teichLift_le_one a⟩

lemma leading_exists {c : J → AlgebraicClosure (ZMod p)} (hi : FullRank e)
    (hn : Nondeg e (padicResidueLift p ∘ c)) (r : ℝ) :
    ∃ (S : Type) (_ : Fintype S) (v : S → sat (cols e)),
      (∀ i, (height (down (v i)):ℤ) = ht none (v i)) ∧
      (∀ D : ℕ, (∀ j i, |e j i| ≤ D) → Fintype.card S ≤ dimCap ι D) ∧
      ∃ L : Frame p v r →L[ℂ_[p]] Tor p e r,
        ‖L‖ ≤ 1 ∧ SplitOp L ∧ ∀ u, L (ket u) = initial (teichLift p ∘ c) v r u := by
  have hr : padicRed p ∘ (liftTeich p ∘ c) = padicResidueLift p ∘ c :=
    funext fun j => padicRed_teichLift _
  obtain ⟨S,_,v,hv,hcard⟩ := free_parameters p hi hn
  refine ⟨S,‹_›,v,hv.minimal (param_none _ _),hcard,?_⟩
  rw [← hr] at hv
  exact lift_leading hv r

end KmsFkm.Toric

end
end

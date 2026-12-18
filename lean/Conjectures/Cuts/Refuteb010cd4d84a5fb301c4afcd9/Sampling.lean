import Conjectures.Cuts.Refuteb010cd4d84a5fb301c4afcd9.Energy

section

/-! Finite product decompositions and restriction to the complement of a prescribed residue. -/
open Finset OMA32Rad2
noncomputable section
namespace Gn.Sp

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def Id {n : ℕ} : Mat n := fun x y => if x = y then 1 else 0
def C {n : ℕ} : Mat n := fun _ _ => 1 / (n : ℝ)
def D {n : ℕ} : Mat n := fun x y => Id x y - C x y
def T {n : ℕ} (r : Fin n) : Mat n :=
  fun _ y => if y = r then 0 else 1 / ((n : ℝ) - 1)
def U {n : ℕ} (r : Fin n) : Mat n :=
  fun x y => if x = r then 0 else Id x y - T r x y
def B {n : ℕ} (r : Fin n) : Mat n := fun x y => T r x y - C x y
def mm {n : ℕ} (A E : Mat n) : Mat n := fun x y => ∑ z, A x z * E z y
def tr {n : ℕ} (A : Mat n) : Mat n := fun x y => A y x

section Local

variable {n : ℕ} (hn : 1 < n) (r : Fin n)

theorem tr_C : tr (C (n := n)) = C := rfl
theorem tr_D : tr (D (n := n)) = D := by ext; simp [tr,D,Id,C,eq_comm]
theorem tr_U : tr (U r) = U r := by
  ext x y
  by_cases hx : x = r
  · subst x; by_cases hy : y = r <;> simp [tr,U,Id,T,hy]
  by_cases hy : y = r
  · subst y; simp [tr,U,Id,T,hx]
  simp [tr,U,Id,T,hx,hy,eq_comm]

theorem U_zero (x : Fin n) : U r x r = 0 := by
  by_cases h : x = r <;> simp [U, Id, T, h]

theorem tr_mm (A E : Mat n) : tr (mm A E) = mm (tr E) (tr A) := by
  ext; simp [tr,mm,mul_comm]

theorem mm_Id (A : Mat n) : mm A Id = A := by
  ext; simp [mm,Id]

theorem Id_mm (A : Mat n) : mm Id A = A := by
  ext; simp [mm,Id]

theorem mm_D (A : Mat n) : mm A D = fun x y => A x y - mm A C x y := by
  ext; simp [D,mm,Id,mul_sub,sum_sub_distrib]

include hn

theorem sum_C (x : Fin n) : ∑ y, C x y = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [C, hn0]

theorem sum_T (x : Fin n) : ∑ y, T r x y = 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have eq : ∀ y, T r x y = 1 / ((n : ℝ) - 1) -
      (if y = r then 1 / ((n : ℝ) - 1) else 0) := by
    intro y; by_cases h : y = r <;> simp [T,h]
  simp_rw [eq]
  simp [sum_sub_distrib]
  field_simp

theorem sum_U (x : Fin n) : ∑ y, U r x y = 0 := by
  by_cases h : x = r
  · simp [U,h]
  simp [U,h,sum_sub_distrib,Id,sum_T hn]

theorem mm_C_C : mm (C (n := n)) C = C := by
  ext x y
  change (∑ z, C x z * (1 / (n : ℝ))) = _
  rw [← sum_mul, sum_C hn, one_mul]
  rfl

theorem mm_D_C : mm (D (n := n)) C = 0 := by
  ext x y
  change (∑ z, (Id x z - C x z) * C z y) = 0
  simp_rw [sub_mul,sum_sub_distrib]
  change mm Id C x y - mm C C x y = 0
  rw [Id_mm,mm_C_C hn,sub_self]

theorem mm_C_D : mm (C (n := n)) D = 0 := by
  rw [mm_D,mm_C_C hn]
  ext; simp

theorem mm_D_D : mm (D (n := n)) D = D := by
  rw [mm_D,mm_D_C hn]
  ext; simp

theorem mm_T_C : mm (T r) C = C := by
  ext x y
  change (∑ z, T r x z * (1 / (n : ℝ))) = _
  rw [← sum_mul, sum_T hn, one_mul]
  rfl

theorem mm_T_D : mm (T r) D = B r := by
  rw [mm_D, mm_T_C hn]; rfl

theorem mm_U_C : mm (U r) C = 0 := by
  ext x y
  change (∑ z, U r x z * (1 / (n : ℝ))) = 0
  rw [← sum_mul, sum_U hn, zero_mul]

theorem mm_U_D : mm (U r) D = U r := by
  rw [mm_D, mm_U_C hn]; ext; simp

theorem mm_U_T' : mm (tr (U r)) (T r) = 0 := by
  rw [tr_U]
  ext x y
  change (∑ z, U r x z * (if y = r then 0 else 1 / ((n : ℝ) - 1))) = 0
  rw [← sum_mul, sum_U hn, zero_mul]

theorem mm_T_U : mm (tr (T r)) (U r) = 0 := by
  have h := congrArg tr (mm_U_T' hn r)
  rw [tr_mm] at h
  exact h

theorem mm_U_U : mm (tr (U r)) (U r) = U r := by
  rw [tr_U]
  ext x y
  have h : ∀ z, U r x z * U r z y = U r x z * (Id z y - T r z y) := by
    intro z
    by_cases hz : z = r
    · simp [hz, U_zero]
    · simp [U, hz]
  unfold mm
  simp_rw [h,mul_sub,sum_sub_distrib]
  change mm (U r) Id x y - mm (U r) (T r) x y = _
  have ht := mm_U_T' hn r
  rw [tr_U] at ht
  rw [mm_Id,ht]
  simp

set_option maxHeartbeats 600000 in
theorem decompose_D (x y : Fin n) :
    D x y = mm (tr (U r)) (U r) x y +
      ((n : ℝ) - 1) * mm (tr (B r)) (B r) x y := by
  rw [mm_U_U hn]
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  by_cases hx : x = r
  · subst x; by_cases hy : y = r
    · subst y; simp [D, Id, C, U, mm, tr, B, T, hn0]; field_simp
    · simp [D, Id, C, U, mm, tr, B, T, hy, Ne.symm hy]; field_simp; ring
  by_cases hy : y = r
  · subst y; simp [D, Id, C, U, mm, tr, B, T, hx]; field_simp; ring
  simp [D, C, U, mm, tr, B, T, hx, hy]
  field_simp
  ring

end Local

section Tensor
variable {P : Finset ℕ}

abbrev Kerns (P : Finset ℕ) := (p : P) → Mat p.val

def kernel (A : Kerns P) (x y : Space P) : ℝ := ∏ p : P, A p (x p) (y p)
def ten (A : Kerns P) (F : Space P → ℝ) (x : Space P) : ℝ :=
  ∑ y : Space P, kernel A x y * F y
def dot (F G : Space P → ℝ) : ℝ := ∑ z, F z * G z
def mass (F : Space P → ℝ) : ℝ := ∑ z, F z ^ 2

theorem mass_nonneg (F : Space P → ℝ) : 0 ≤ mass F :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self (F : Space P → ℝ) : dot F F = mass F := by simp [dot,mass,sq]

theorem ten_sum {ι : Type} (A : Kerns P) (s : Finset ι) (F : ι → Space P → ℝ)
    (x : Space P) :
    ten A (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, ten A (F i) x := by
  simp only [ten,mul_sum]; rw [sum_comm]

theorem ten_const_mul (A : Kerns P) (a : ℝ) (F : Space P → ℝ) (x : Space P) :
    ten A (fun y => a * F y) x = a * ten A F x := by
  simp only [ten,mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem comp (A E : Kerns P) (F : Space P → ℝ) :
    ten A (ten E F) = ten (fun p => mm (A p) (E p)) F := by
  ext x
  simp only [ten,kernel,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,show (∏ p : P, mm (A p) (E p) (x p) (y p)) =
    ∑ z : Space P, ∏ p : P, A p (x p) (z p) * E p (z p) (y p)
      from Fintype.prod_sum (fun p : P => fun a : Fin p.val => A p (x p) a * E p a (y p))]
  simp_rw [prod_mul_distrib]

theorem transpose (A : Kerns P) (F G : Space P → ℝ) :
    dot (ten A F) G = dot F (ten (fun p => tr (A p)) G) := by
  simp only [ten,dot,kernel,tr,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram (A E : Kerns P) (F G : Space P → ℝ) :
    dot (ten A F) (ten E G) = dot F (ten (fun p => mm (tr (A p)) (E p)) G) := by
  rw [transpose, comp]

theorem ten_zero (A : Kerns P) (F : Space P → ℝ) (p : P) (hp : A p = 0) :
    ten A F = 0 := by
  ext x
  apply sum_eq_zero
  intro y _
  unfold kernel
  rw [prod_eq_zero (mem_univ p) (by rw [hp]; rfl),zero_mul]

theorem kernel_Id (x y : Space P) :
    kernel (fun _ => Id) x y = if x = y then 1 else 0 := by
  unfold kernel
  split_ifs with h
  · simp [h,Id]
  · obtain ⟨p,hp⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ p) (by simp [Id,hp])

/-- Expansion in two choices on the active coordinates. -/
def pick (s : Finset ℕ) (A E : Kerns P) : Kerns P :=
  fun p => if p.val ∈ s then A p else E p

theorem tensor_expand (s : Finset ℕ) (hs : s ⊆ P) (A E L : Kerns P) (x y : Space P) :
    kernel (pick s (fun p u v => A p u v + E p u v) L) x y =
      ∑ r ∈ s.powerset, kernel (pick r A (pick s E L)) x y := by
  let a := fun n : ℕ => if h : n ∈ P then A ⟨n,h⟩ (x ⟨n,h⟩) (y ⟨n,h⟩) else 0
  let b := fun n : ℕ => if h : n ∈ P then E ⟨n,h⟩ (x ⟨n,h⟩) (y ⟨n,h⟩) else 0
  let c := fun n : ℕ => if h : n ∈ P then L ⟨n,h⟩ (x ⟨n,h⟩) (y ⟨n,h⟩) else 0
  have hleft : kernel (pick s (fun p u v => A p u v + E p u v) L) x y =
      (∏ i ∈ s, (a i + b i)) * (∏ i ∈ P \ s, c i) := by
    let f := fun i => if i ∈ s then a i + b i else c i
    calc
      _ = ∏ i ∈ P, f i := by
        rw [← prod_coe_sort]
        exact prod_congr rfl fun i _ => by simp [pick,f,a,b,c,i.property,ite_apply]
      _ = _ := by
        rw [← prod_sdiff hs, mul_comm]
        congr 1
        · exact prod_congr rfl fun i hi => by simp [f,hi]
        · exact prod_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
  rw [hleft,prod_add,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  let f := fun i => if i ∈ r then a i else if i ∈ s then b i else c i
  have hright : kernel (pick r A (pick s E L)) x y = ∏ i ∈ P, f i := by
    rw [← prod_coe_sort]
    exact prod_congr rfl fun i _ => by simp [pick,f,a,b,c,i.property,ite_apply]
  rw [hright,← prod_sdiff hs,mul_comm (∏ x ∈ P \ s, f x),← prod_sdiff (mem_powerset.mp hr),
    mul_comm (∏ x ∈ s \ r, f x)]
  congr 1
  · congr 1
    · exact prod_congr rfl fun i hi => by simp [f,hi]
    · exact prod_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  · refine prod_congr rfl fun i hi => ?_
    have hn : i ∉ r := fun h => (mem_sdiff.mp hi).2 (mem_powerset.mp hr h)
    simp [f,hn,(mem_sdiff.mp hi).2]

def K (P s : Finset ℕ) : Kerns P := pick s (fun _ => D) (fun _ => C)
def proj (s : Finset ℕ) (F : Space P → ℝ) := ten (K P s) F

theorem sum_proj (F : Space P → ℝ) (x : Space P) :
    ∑ s ∈ P.powerset, proj s F x = F x := by
  unfold proj ten
  rw [sum_comm]
  have h : ∀ y, (∑ s ∈ P.powerset, kernel (K P s) x y) = if x = y then 1 else 0 := by
    intro y
    have e := tensor_expand P (Subset.refl P) (fun _ => D) (fun _ => C) (fun _ => C) x y
    have h1 : pick P (fun p : P => fun u v => D u v + C u v) (fun _ => C) = (fun _ => Id) := by
      ext p u v; simp [pick,p.property,D]
    have h2 : pick P (P := P) (fun _ => C) (fun _ => C) = (fun _ => C) := by
      funext p; simp [pick]
    rw [h1,h2,kernel_Id] at e
    exact e.symm
  simp_rw [← sum_mul,h]
  simp

theorem kernel_dep (A : Kerns P) (s : Finset ℕ) (h : ∀ p : P, p.val ∉ s → A p = C)
    (F : Space P → ℝ) (x y : Space P) (he : ∀ p : P, p.val ∈ s → x p = y p) :
    ten A F x = ten A F y := by
  refine sum_congr rfl fun z _ => congrArg (· * F z) (prod_congr rfl fun p _ => ?_)
  by_cases hp : p.val ∈ s
  · rw [he p hp]
  · rw [h p hp]; rfl

theorem proj_dep (s : Finset ℕ) (F : Space P → ℝ) (x y : Space P)
    (he : ∀ p : P, p.val ∈ s → x p = y p) : proj s F x = proj s F y :=
  kernel_dep _ s (fun _ hp => ite_eq_right hp) F x y he

theorem proj_ortho (hP : ∀ p ∈ P, Nat.Prime p)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ P) (hne : s ≠ r)
    (F G : Space P → ℝ) : dot (proj s F) (proj r G) = 0 := by
  unfold proj
  rw [gram]
  have ex : ∃ p : P, (p.val ∈ s ∧ p.val ∉ r) ∨ (p.val ∉ s ∧ p.val ∈ r) := by
    by_contra! h
    apply hne
    ext i
    constructor
    · intro hi; exact (h ⟨i,hs hi⟩).1 hi
    · intro hi; exact by_contra fun hn => (h ⟨i,hr hi⟩).2 hn hi
  obtain ⟨p,hp⟩ := ex
  have hn := (hP p.val p.property).one_lt
  rw [ten_zero _ G p (by
    rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [K,pick,a,b,tr_C,tr_D,mm_C_D hn,mm_D_C hn])]
  simp [dot]

theorem proj_idem (hP : ∀ p ∈ P, Nat.Prime p) (s : Finset ℕ)
    (F : Space P → ℝ) : mass (proj s F) = dot F (proj s F) := by
  rw [← dot_self]
  unfold proj
  rw [gram]
  congr 2
  funext p
  have hn := (hP p.val p.property).one_lt
  by_cases hp : p.val ∈ s <;> simp [K,pick,hp,tr_C,tr_D,mm_C_C hn,mm_D_D hn]

theorem sum_mass_proj (hP : ∀ p ∈ P, Nat.Prime p) (F : Space P → ℝ) :
    ∑ s ∈ P.powerset, mass (proj s F) = mass F := by
  simp_rw [proj_idem hP, dot]
  rw [sum_comm]
  simp_rw [← mul_sum,sum_proj]
  simp [mass,sq]

end Tensor

section Restriction
variable {P : Finset ℕ}
def A (a : Space P) (r : Finset ℕ) : Kerns P :=
  pick r (fun p => U (a p)) (fun p => T (a p))
def res (a : Space P) (r : Finset ℕ) (F : Space P → ℝ) := ten (A a r) F

theorem res_dep (a : Space P) (r : Finset ℕ) (F : Space P → ℝ)
    (x y : Space P) (he : ∀ p : P, p.val ∈ r → x p = y p) :
    res a r F x = res a r F y := by
  refine sum_congr rfl fun z _ => congrArg (· * F z) (prod_congr rfl fun p _ => ?_)
  by_cases hp : p.val ∈ r
  · rw [he p hp]
  · simp [A,pick,hp,T]

theorem res_ortho (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ P) (hne : s ≠ r)
    (F G : Space P → ℝ) : dot (res a s F) (res a r G) = 0 := by
  unfold res
  rw [gram]
  have ex : ∃ p : P, (p.val ∈ s ∧ p.val ∉ r) ∨ (p.val ∉ s ∧ p.val ∈ r) := by
    by_contra! h
    apply hne
    ext i
    constructor
    · intro hi; exact (h ⟨i,hs hi⟩).1 hi
    · intro hi; exact by_contra fun hn => (h ⟨i,hr hi⟩).2 hn hi
  obtain ⟨p,hp⟩ := ex
  have hn := (hP p.val p.property).one_lt
  rw [ten_zero _ G p (by
    rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [A,pick,a,b,mm_U_T' hn,mm_T_U hn])]
  simp [dot]

theorem sum_res (a : Space P) (F : Space P → ℝ) (x : Space P)
    (hx : ∀ p : P, x p ≠ a p) :
    ∑ r ∈ P.powerset, res a r F x = F x := by
  unfold res ten
  rw [sum_comm]
  have h : ∀ y, (∑ r ∈ P.powerset, kernel (A a r) x y) = if x = y then 1 else 0 := by
    intro y
    have e := tensor_expand P (Subset.refl P) (fun p => U (a p)) (fun p => T (a p))
      (fun p => T (a p)) x y
    have h1 : kernel (pick P (fun p => fun u v => U (a p) u v + T (a p) u v)
        (fun p => T (a p))) x y = kernel (fun _ => Id) x y := by
      exact prod_congr rfl fun p _ => by simp [pick, p.property, U, hx]
    have h2 : pick P (fun p => T (a p)) (fun p => T (a p)) = (fun p => T (a p)) := by
      funext p; simp [pick]
    rw [h1,h2,kernel_Id] at e
    exact e.symm
  simp_rw [← sum_mul,h]
  simp

theorem res_zero (a : Space P) (F : Space P → ℝ)
    (hf : ∀ z, F z ≠ 0 → ∃ p : P, z p = a p) (r : Finset ℕ) : res a r F = 0 := by
  ext x
  apply sum_eq_zero
  intro y _
  by_cases hy : F y = 0
  · simp [hy]
  obtain ⟨p,hp⟩ := hf y hy
  unfold kernel
  rw [prod_eq_zero (mem_univ p) (by
    by_cases h : p.val ∈ r <;> simp [A,pick,h,hp,U_zero,T]),zero_mul]

def part (a : Space P) (s r : Finset ℕ) : Kerns P :=
  pick r (fun p => U (a p)) (pick s (fun p => B (a p)) (fun _ => C))

theorem res_proj (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s r : Finset ℕ} (hr : r ⊆ s) (F : Space P → ℝ) :
    res a r (proj s F) = ten (part a s r) F := by
  unfold proj res
  rw [comp]
  congr 1
  funext p
  have hn := (hP p.val p.property).one_lt
  by_cases h : p.val ∈ r
  · simp [A,part,pick,K,h,hr h,mm_U_D hn]
  · by_cases e : p.val ∈ s <;> simp [A,part,pick,K,h,e,mm_T_D hn,mm_T_C hn]

theorem res_proj_zero (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s r : Finset ℕ} (hr : r ⊆ P) (hn : ¬r ⊆ s) (F : Space P → ℝ) :
    res a r (proj s F) = 0 := by
  obtain ⟨n,hnr,hns⟩ := not_subset.mp hn
  unfold res proj
  rw [comp]
  exact ten_zero _ _ ⟨n,hr hnr⟩ (by simp [A,pick,K,hnr,hns,mm_U_C (hP n (hr hnr)).one_lt])

def cross (A : Kerns P) : Kerns P := fun p => mm (tr (A p)) (A p)

theorem weighted_kernel (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ s) (x y : Space P) :
    phi (s \ r) * kernel (cross (part a s r)) x y =
      kernel (pick r (cross (fun p => U (a p))) (pick s
        (fun p u v => ((p.val : ℝ) - 1) * mm (tr (B (a p))) (B (a p)) u v)
        (fun _ => C))) x y := by
  have eq : phi (s \ r) = ∏ p : P, if p.val ∈ s \ r then ((p.val : ℝ) - 1) else 1 := by
    rw [prod_coe_sort P (fun n => if n ∈ s \ r then (n : ℝ) - 1 else 1),
        prod_ite_mem, inter_eq_right.mpr (sdiff_subset.trans hs)]
    rfl
  rw [eq,kernel,← prod_mul_distrib,kernel]
  refine prod_congr rfl fun p _ => ?_
  have hn := (hP p.val p.property).one_lt
  by_cases h : p.val ∈ r
  · simp [cross,part,pick,h,hr h]
  · by_cases e : p.val ∈ s <;> simp [cross,part,pick,h,e,tr_C,mm_C_C hn]

theorem part_kernel (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s : Finset ℕ} (hs : s ⊆ P) (x y : Space P) :
    ∑ r ∈ s.powerset, phi (s \ r) * kernel (cross (part a s r)) x y =
      kernel (K P s) x y := by
  have e := tensor_expand s hs (cross (fun p => U (a p)))
    (fun p u v => ((p.val : ℝ) - 1) * mm (tr (B (a p))) (B (a p)) u v) (fun _ => C) x y
  rw [sum_congr rfl fun r hr => weighted_kernel hP a hs (mem_powerset.mp hr) x y, ← e]
  exact prod_congr rfl fun p _ => by
    by_cases hp : p.val ∈ s
    · simp [K,pick,hp,cross, decompose_D (hP p.val p.property).one_lt (a p)]
    · simp [K,pick,hp]

theorem part_mass (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P)
    {s : Finset ℕ} (hs : s ⊆ P) (F : Space P → ℝ) :
    ∑ r ∈ s.powerset, phi (s \ r) * mass (res a r (proj s F)) = mass (proj s F) := by
  have hx : ∀ r ∈ s.powerset, mass (res a r (proj s F)) =
      dot F (ten (cross (part a s r)) F) := by
    intro r hr
    rw [res_proj hP _ (mem_powerset.mp hr),← dot_self,gram]; rfl
  rw [sum_congr rfl fun r hr => congrArg (phi (s \ r) * ·) (hx r hr),proj_idem hP]
  simp only [proj,dot,ten,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← part_kernel hP a hs, sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Restriction

section Energy
variable {P : Finset ℕ}

theorem sum_kernel (hP : ∀ p ∈ P, Nat.Prime p) (s : Finset ℕ)
    (p : P) (hp : p.val ∈ s) (z y : Space P) :
    (∑ u, kernel (K P s) (Function.update z p u) y) = 0 := by
  have he : ∀ u, kernel (K P s) (Function.update z p u) y =
      D u (y p) * ∏ q ∈ univ.erase p, K P s q (z q) (y q) := by
    intro u
    unfold kernel
    rw [← mul_prod_erase _ _ (mem_univ p)]
    congr 1
    · simp [K,pick,hp]
    · exact prod_congr rfl fun q hq => by rw [Function.update_of_ne (mem_erase.mp hq).1]
  simp_rw [he,← sum_mul]
  have hn := (hP p.val p.property).one_lt
  have hd : (∑ u, D u (y p)) = 0 := by
    have hsym : ∀ u, D u (y p) = D (y p) u := fun u => congrFun (congrFun tr_D (y p)) u
    simp_rw [hsym,D,sum_sub_distrib,sum_C hn]
    simp [Id]
  rw [hd,zero_mul]

theorem coord_proj (hP : ∀ p ∈ P, Nat.Prime p) (s : Finset ℕ) (F : Space P → ℝ)
    (z : Space P) (p : P) :
    coord P (proj s F) z p = if p.val ∈ s then proj s F z else 0 := by
  unfold coord
  by_cases hp : p.val ∈ s
  · rw [ite_eq_left hp]
    unfold proj ten
    rw [sum_comm (f := fun u y => kernel (K P s) (Function.update z p u) y * F y)]
    simp_rw [← sum_mul,sum_kernel hP s p hp]
    simp
  · have he : ∀ u, proj s F (Function.update z p u) = proj s F z := by
      intro u
      apply proj_dep
      intro q hq
      have hn : q ≠ p := fun h => hp (h ▸ hq)
      rw [Function.update_of_ne hn]
    have hn : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hP p.val p.property).ne_zero
    simp [hp, he]
    field_simp
    ring

theorem coord_sum (hP : ∀ p ∈ P, Nat.Prime p) (F : Space P → ℝ)
    (z : Space P) (p : P) :
    coord P F z p = ∑ s ∈ P.powerset, if p.val ∈ s then proj s F z else 0 := by
  simp_rw [← coord_proj hP,coord,sum_sub_distrib,← mul_sum]
  rw [sum_comm (s := P.powerset) (t := univ)]
  simp_rw [sum_proj]

def cost (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, w p

theorem sum_weighted (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (F : Space P → ℝ)
    (z : Space P) :
    (∑ p : P, w p.val * coord P F z p) =
      ∑ s ∈ P.powerset, cost w s * proj s F z := by
  simp_rw [coord_sum hP,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_coe_sort P (fun i => w i * (if i ∈ s then proj s F z else 0))]
  simp_rw [mul_ite,mul_zero, sum_ite_mem P s (fun i => w i * proj s F z),← sum_mul,
    inter_eq_right.mpr (mem_powerset.mp hs)]
  rfl

theorem rayleigh (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (F : Space P → ℝ)
    (c : ℝ) (he : ∀ z, F z * (∑ p : P, w p.val * coord P F z p) ≤ c * (F z)^2) :
    (∑ s ∈ P.powerset, cost w s * mass (proj s F)) ≤ c * mass F := by
  simp_rw [proj_idem hP,dot,mass,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => le_trans ?_ (he z)
  rw [sum_weighted hP,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

def cut (w : ℕ → ℝ) (b : ℝ) (s : Finset ℕ) : ℝ := max 0 (b - cost w s)
def g (w : ℕ → ℝ) (b : ℝ) (F : Space P → ℝ) (z : Space P) : ℝ :=
  ∑ s ∈ P.powerset, cut w b s * proj s F z

theorem mass_decomp {ι : Type} (s : Finset ι) (F : ι → Space P → ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (F i) (F j) = 0) :
    mass (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, mass (F i) := by
  rw [← dot_self]
  simp only [dot,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · exact dot_self (F i)
  · exact fun j hj hn => ho i hi j hj hn.symm

theorem mass_g (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (b : ℝ) (F : Space P → ℝ) :
    mass (g w b F) = ∑ s ∈ P.powerset, cut w b s ^ 2 * mass (proj s F) := by
  unfold g
  rw [mass_decomp P.powerset (fun s z => cut w b s * proj s F z)]
  · exact sum_congr rfl fun _ _ => by simp [mass,mul_pow,mul_sum]
  · intro s hs r hr hn
    have h := proj_ortho hP (mem_powerset.mp hs) (mem_powerset.mp hr) hn F F
    calc
      _ = (cut w b s * cut w b r) * dot (proj s F) (proj r F) := by
        simp only [dot,mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h,mul_zero]

theorem mass_g_lower (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (F : Space P → ℝ)
    (he : ∀ z, F z * (∑ p : P, w p.val * coord P F z p) ≤ (b / 2) * (F z)^2) :
    b^2 / 4 * mass F ≤ mass (g w b F) := by
  have h : (∑ s ∈ P.powerset, (3 * b^2 / 4 - b * cost w s) * mass (proj s F)) ≤
      mass (g w b F) := by
    rw [mass_g hP]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)
    have ht : b - cost w s ≤ cut w b s := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left ht hb, sq_nonneg (cut w b s - b/2)]
  simp_rw [sub_mul,sum_sub_distrib,mul_assoc b (cost w _) _,← mul_sum,sum_mass_proj hP] at h
  nlinarith [mul_le_mul_of_nonneg_left (rayleigh hP w F (b/2) he) hb]

end Energy

section Loss
variable {P : Finset ℕ}

def supersets (P r : Finset ℕ) := P.powerset.filter (fun s => r ⊆ s)
def moment (P : Finset ℕ) (w : ℕ → ℝ) := ∑ s ∈ P.powerset, cost w s ^ 2 / phi s

theorem weighted_cauchy {ι : Type} (s : Finset ι) (f g v : ι → ℝ)
    (h : ∀ i ∈ s, 0 < v i) :
    (∑ i ∈ s, f i * g i)^2 ≤ (∑ i ∈ s, (f i)^2 / v i) * ∑ i ∈ s, v i * (g i)^2 := by
  have e := sum_mul_sq_le_sq_mul_sq s (fun i => f i / Real.sqrt (v i))
    (fun i => Real.sqrt (v i) * g i)
  have h1 : ∀ i ∈ s, f i / Real.sqrt (v i) * (Real.sqrt (v i) * g i) = f i * g i := by
    intro i hi
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (h i hi)).ne']
  have h2 : ∀ i ∈ s, (f i / Real.sqrt (v i))^2 = (f i)^2 / v i := by
    intro i hi; rw [div_pow,Real.sq_sqrt (h i hi).le]
  have h3 : ∀ i ∈ s, (Real.sqrt (v i) * g i)^2 = v i * (g i)^2 := by
    intro i hi; rw [mul_pow,Real.sq_sqrt (h i hi).le]
  rwa [sum_congr rfl h1,sum_congr rfl h2,sum_congr rfl h3] at e

theorem cost_mono {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ s) : cost w r ≤ cost w s :=
  sum_le_sum_of_subset_of_nonneg hr fun p hp _ => hw p (hs hp)

theorem cut_sq_le {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (b : ℝ)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ s) :
    (cut w b s - cut w b r)^2 ≤ cost w (s \ r)^2 := by
  have h := cost_mono hw hs hr
  have e : cost w (s \ r) = cost w s - cost w r := sum_sdiff_eq_sub hr
  rw [e]
  unfold cut
  apply sq_le_sq'
  · simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem cut_sum_le (hP : ∀ p ∈ P, Nat.Prime p) {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (b : ℝ) (r : Finset ℕ) :
    ∑ s ∈ supersets P r, (cut w b s - cut w b r)^2 / phi (s \ r) ≤ moment P w := by
  apply sum_le_sum_of_injOn (fun s => s \ r)
  · intro s hs t ht e
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    exact (union_sdiff_of_subset hs').symm.trans
      ((congrArg (r ∪ ·) e).trans (union_sdiff_of_subset ht'))
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp ht).1))
  · intro s hs
    have hs' := mem_powerset.mp (mem_filter.mp hs).1
    exact div_le_div_of_nonneg_right (cut_sq_le hw b hs' (mem_filter.mp hs).2)
      (phi_pos fun p hp => hP p (hs' (mem_sdiff.mp hp).1)).le
  · intro s hs _
    exact div_nonneg (sq_nonneg _) (phi_pos fun p hp => hP p (mem_powerset.mp hs hp)).le

theorem res_g_sum (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (b : ℝ)
    (a : Space P) (F : Space P → ℝ) (r : Finset ℕ) (hr : r ⊆ P) (x : Space P) :
    res a r (g w b F) x =
      ∑ s ∈ supersets P r, cut w b s * res a r (proj s F) x := by
  unfold supersets
  rw [sum_filter]
  have h : res a r (g w b F) x =
      ∑ s ∈ P.powerset, cut w b s * res a r (proj s F) x := by
    unfold res g
    rw [ten_sum (A a r) _ (fun s z => cut w b s * proj s F z)]
    simp_rw [ten_const_mul]
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : r ⊆ s
  · simp [he]
  · simp [he,res_proj_zero hP a hr he]

theorem res_sum (hP : ∀ p ∈ P, Nat.Prime p) (a : Space P) (F : Space P → ℝ)
    (r : Finset ℕ) (hr : r ⊆ P) (x : Space P) :
    res a r F x = ∑ s ∈ supersets P r, res a r (proj s F) x := by
  unfold supersets
  rw [sum_filter]
  have h : res a r F x = ∑ s ∈ P.powerset, res a r (proj s F) x := by
    unfold res
    rw [← ten_sum _ _ (fun s => proj s F)]
    simp_rw [sum_proj]
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : r ⊆ s
  · simp [he]
  · simp [he,res_proj_zero hP a hr he]

theorem res_loss (hP : ∀ p ∈ P, Nat.Prime p) {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (b : ℝ) (a : Space P) (F : Space P → ℝ)
    (hf : ∀ z, F z ≠ 0 → ∃ p : P, z p = a p) {r : Finset ℕ} (hr : r ⊆ P) :
    mass (res a r (g w b F)) ≤ moment P w *
      ∑ s ∈ supersets P r, phi (s \ r) * mass (res a r (proj s F)) := by
  have hphi : ∀ s ∈ supersets P r, 0 < phi (s \ r) := by
    intro s hs
    exact phi_pos fun p hp => hP p (mem_powerset.mp (mem_filter.mp hs).1 (mem_sdiff.mp hp).1)
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm (s := supersets P r)]
  refine sum_le_sum fun x _ => ?_
  have e : res a r (g w b F) x =
      ∑ s ∈ supersets P r, (cut w b s - cut w b r) * res a r (proj s F) x := by
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum,← res_sum hP a F r hr,res_zero a F hf]
    simp [res_g_sum hP _ _ _ _ _ hr]
  rw [e,← mul_sum]
  refine (weighted_cauchy _ _ _ _ hphi).trans (mul_le_mul_of_nonneg_right
    (cut_sum_le hP hw b r) ?_)
  exact sum_nonneg fun s hs => mul_nonneg (hphi s hs).le (sq_nonneg _)

theorem res_loss_sum (hP : ∀ p ∈ P, Nat.Prime p) {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (b : ℝ) (a : Space P) (F : Space P → ℝ)
    (hf : ∀ z, F z ≠ 0 → ∃ p : P, z p = a p) :
    (∑ r ∈ P.powerset, mass (res a r (g w b F))) ≤ moment P w * mass F := by
  refine (sum_le_sum fun r hr => res_loss hP hw b a F hf (mem_powerset.mp hr)).trans ?_
  have hc : ∀ r s : Finset ℕ, r ∈ P.powerset ∧ s ∈ supersets P r ↔
      r ∈ s.powerset ∧ s ∈ P.powerset := by
    intro r s
    simp only [supersets,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨h.1.trans h.2,h.2,h.1⟩⟩
  rw [← mul_sum,sum_comm' hc, sum_congr rfl fun s hs => part_mass hP a (mem_powerset.mp hs) F,
    sum_mass_proj hP]

theorem res_cost_zero (hP : ∀ p ∈ P, Nat.Prime p) {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (b : ℝ) (a : Space P) (F : Space P → ℝ)
    {r : Finset ℕ} (hr : r ⊆ P) (hc : b ≤ cost w r) (x : Space P) :
    res a r (g w b F) x = 0 := by
  rw [res_g_sum hP w b a F r hr x]
  refine sum_eq_zero fun s hs => ?_
  have h := hc.trans (cost_mono hw (mem_powerset.mp (mem_filter.mp hs).1) (mem_filter.mp hs).2)
  simp [cut,max_eq_left (sub_nonpos.mpr h)]

end Loss
end Gn.Sp

end
end

section

/-! Simultaneous sampling of low-period components. -/
open Finset OMA32Rad2
noncomputable section
namespace Gn.Sp

variable {P : Finset ℕ}

def row (hP : ∀ p ∈ P, Nat.Prime p) (t : ℕ) : Space P :=
  fun p => ⟨t % p.val,Nat.mod_lt _ (hP p.val p.property).pos⟩

theorem modEq_val (hP : ∀ p ∈ P, Nat.Prime p) {a b : ℕ}
    (he : ∀ p ∈ P, a ≡ b [MOD p]) : a ≡ b [MOD OMA32Rad2.val P] := by
  induction P using Finset.induction_on with
  | empty => simp [val_empty,Nat.ModEq,Nat.mod_one]
  | insert p s hp ih =>
    have hpp := hP p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (OMA32Rad2.val s) :=
      hpp.coprime_iff_not_dvd.mpr fun hd => hp ((mem_iff_dvd_val hs hpp).mpr hd)
    rw [val_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he p (mem_insert_self _ _),ih hs fun q hq => he q (mem_insert_of_mem hq)⟩

theorem row_sum (hP : ∀ p ∈ P, Nat.Prime p) (H : Space P → ℝ) :
    (∑ t ∈ range (OMA32Rad2.val P), H (row hP t)) = ∑ z, H z := by
  let f : Fin (OMA32Rad2.val P) → Space P := fun t => row hP t.val
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro a b he
      have hm := modEq_val hP (a := a.val) (b := b.val) fun p hp =>
        congrArg Fin.val (congrFun he ⟨p,hp⟩)
      rw [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at hm
      exact Fin.ext hm
    · rw [Fintype.card_fin, Fintype.card_pi]
      simp_rw [Fintype.card_fin]
      exact (prod_coe_sort P (fun p => p)).symm
  rw [← Fin.sum_univ_eq_sum_range (fun t => H (row hP t))]
  exact (Equiv.ofBijective f hf).sum_comp H

theorem mean_period {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m)
    (H : ℕ → ℝ) (he : ∀ t, H (t % q) = H t) :
    avg m H = avg q H := by
  have h : ∀ t, H t = ∑ a ∈ range q,
      H a * (if t % q = a then (1 : ℝ) else 0) := by
    intro t
    simp [Nat.mod_lt t hq,he]
  calc
    _ = avg m (fun t => ∑ a ∈ range q, H a * (if t % q = a then (1 : ℝ) else 0)) :=
      congrArg (avg m) (funext h)
    _ = _ := by
      rw [avg_sum _ _ (fun a t => H a * (if t % q = a then (1 : ℝ) else 0))]
      unfold avg
      rw [mul_sum (a := 1 / (q : ℝ))]
      refine sum_congr rfl fun a ha => ?_
      change avg m (fun t => H a * (if t % q = a then (1 : ℝ) else 0)) = _
      rw [avg_const_mul, avg_mod_eq_inv hq hd hm (mem_range.mp ha),mul_comm]

def samp (t : ℕ) (H : ℕ → ℝ) := (1 / (t : ℝ)) * ∑ i ∈ Icc 1 t, H i

theorem samp_period {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (H : ℕ → ℝ) (he : ∀ x, H (x % q) = H x) :
    |samp t H - avg q H| ≤ (q : ℝ) / (t : ℝ) * avg q (fun x => |H x|) := by
  have h : ∀ x, H x = ∑ a ∈ range q,
      H a * (if x % q = a then (1 : ℝ) else 0) := by
    intro x
    simp [Nat.mod_lt x hq,he]
  have eq : samp t H - avg q H = ∑ a ∈ range q, H a *
      ((1 / (t : ℝ)) * (∑ x ∈ Icc 1 t, if x % q = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) := by
    unfold samp avg
    rw [sum_congr rfl fun x (_ : x ∈ Icc 1 t) => h x, sum_comm]
    simp_rw [← mul_sum]
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  unfold avg
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (Icc_mod_count_diff ht hq (mem_range.mp ha))
    (abs_nonneg (H a))).trans ?_
  field_simp
  exact le_rfl

def Depends (s : Finset ℕ) (H : Space P → ℝ) : Prop :=
  ∀ x y : Space P, (∀ p : P, p.val ∈ s → x p = y p) → H x = H y

theorem sample_bound (hP : ∀ p ∈ P, Nat.Prime p) {s : Finset ℕ} (hs : s ⊆ P)
    {t : ℕ} (ht : 0 < t) (H : Space P → ℝ) (he : Depends s H) :
    |(OMA32Rad2.val P : ℝ) * (∑ i ∈ Icc 1 t, H (row hP i)) - (t : ℝ) * (∑ z, H z)| ≤
      (OMA32Rad2.val s : ℝ) * (∑ z, |H z|) := by
  let f := fun i => H (row hP i)
  have hper : ∀ i, f (i % OMA32Rad2.val s) = f i := by
    intro i
    apply he
    intro p hp
    exact Fin.ext (Nat.mod_mod_of_dvd i (show p.val ∣ OMA32Rad2.val s from dvd_prod_of_mem _ hp))
  have hM := val_pos hP
  have hq := val_pos (t := s) fun p hp => hP p (hs hp)
  have hd : OMA32Rad2.val s ∣ OMA32Rad2.val P := prod_dvd_prod_of_subset s P id hs
  have h := samp_period ht hq f hper
  rw [← mean_period hM hq hd f hper, ← mean_period hM hq hd (fun i => |f i|)
    (fun i => congrArg abs (hper i))] at h
  have hm0 : (0 : ℝ) < OMA32Rad2.val P := by exact_mod_cast hM
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have h' := mul_le_mul_of_nonneg_left h (mul_pos hm0 ht0).le
  unfold samp avg at h'
  dsimp only [f] at h'
  rw [row_sum hP H,row_sum hP (fun z => |H z|), ← abs_of_pos (mul_pos hm0 ht0),
    ← abs_mul, abs_of_pos (mul_pos hm0 ht0)] at h'
  field_simp at h'
  exact h'


theorem period_pair (hP : ∀ p ∈ P, Nat.Prime p)
    {s r : Finset ℕ} (hs : s ⊆ P) (_hr : r ⊆ P) {d : ℝ}
    (hds : (OMA32Rad2.val s : ℝ) ≤ d) (hdr : (OMA32Rad2.val r : ℝ) ≤ d) :
    (OMA32Rad2.val (s ∪ r) : ℝ) ≤ d^2 := by
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) hds
  have h : OMA32Rad2.val (s \ r) ≤ OMA32Rad2.val s :=
    Nat.le_of_dvd (val_pos fun p hp => hP p (hs hp))
      (prod_dvd_prod_of_subset _ _ id sdiff_subset)
  rw [show s ∪ r = r ∪ (s \ r) by ext; simp; tauto, val_union_of_disjoint disjoint_sdiff,
    Nat.cast_mul,sq]
  exact mul_le_mul hdr (le_trans (by exact_mod_cast h) hds) (Nat.cast_nonneg _) hd

theorem sample_pair (hP : ∀ p ∈ P, Nat.Prime p)
    {s r : Finset ℕ} (hs : s ⊆ P) (hr : r ⊆ P) {d : ℝ}
    (hds : (OMA32Rad2.val s : ℝ) ≤ d) (hdr : (OMA32Rad2.val r : ℝ) ≤ d)
    {t : ℕ} (ht : 0 < t) (F G : Space P → ℝ) (hf : Depends s F) (hg : Depends r G) :
    |(OMA32Rad2.val P : ℝ) * (∑ i ∈ Icc 1 t, F (row hP i) * G (row hP i)) -
      (t : ℝ) * dot F G| ≤ d^2 * ((mass F + mass G) / 2) := by
  have h : Depends (s ∪ r) (fun z => F z * G z) := by
    intro x y he
    exact congrArg₂ (· * ·) (hf x y fun p hp => he p (mem_union_left _ hp))
      (hg x y fun p hp => he p (mem_union_right _ hp))
  refine (sample_bound hP (union_subset hs hr) ht _ h).trans ?_
  refine mul_le_mul (period_pair hP hs hr hds hdr) ?_
    (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg d)
  unfold mass
  rw [← sum_add_distrib,sum_div]
  exact sum_le_sum fun z _ => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F z - G z),sq_nonneg (F z + G z)]

theorem count_support (hP : ∀ p ∈ P, Nat.Prime p)
    (S : Finset (Finset ℕ)) (hs : ∀ s ∈ S, s ⊆ P) {d : ℝ}
    (hd : ∀ s ∈ S, (OMA32Rad2.val s : ℝ) ≤ d) : (S.card : ℝ) ≤ d ∨ S = ∅ := by
  by_cases he : S = ∅
  · exact Or.inr he
  left
  obtain ⟨s,hs1⟩ := nonempty_iff_ne_empty.mpr he
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans (hd s hs1)
  have hc : S.card ≤ (Icc 1 ⌊d⌋₊).card := by
    refine card_le_card_of_injOn OMA32Rad2.val ?_ ?_
    · intro r hr
      exact mem_Icc.mpr ⟨val_pos (fun p hp => hP p (hs r hr hp)),Nat.le_floor (hd r hr)⟩
    · intro r hr t ht
      exact val_inj_on_primes (fun p hp => hP p (hs r hr hp)) (fun p hp => hP p (hs t ht hp))
  simp at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hd0)

def sampled (hP : ∀ p ∈ P, Nat.Prime p) (t : ℕ) (F : Space P → ℝ) :=
  (OMA32Rad2.val P : ℝ) * ∑ i ∈ Icc 1 t, F (row hP i)^2

theorem sample_expansion (hP : ∀ p ∈ P, Nat.Prime p)
    (S : Finset (Finset ℕ)) (F : Finset ℕ → Space P → ℝ) (t : ℕ) :
    sampled hP t (fun z => ∑ s ∈ S, F s z) - (t : ℝ) * mass (fun z => ∑ s ∈ S, F s z) =
      ∑ s ∈ S, ∑ r ∈ S, ((OMA32Rad2.val P : ℝ) *
        (∑ i ∈ Icc 1 t, F s (row hP i) * F r (row hP i)) - (t : ℝ) * dot (F s) (F r)) := by
  simp only [sampled,mass,dot,sq,sum_mul_sum,sum_sub_distrib]
  rw [sum_comm (s := Icc 1 t),sum_comm (s := (univ : Finset (Space P))),mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun s _ => by rw [sum_comm,mul_sum]
  · exact sum_congr rfl fun s _ => by rw [sum_comm,mul_sum]

theorem sampled_close (hP : ∀ p ∈ P, Nat.Prime p)
    (S : Finset (Finset ℕ)) (hs : ∀ s ∈ S, s ⊆ P) {d : ℝ} (hd : 1 ≤ d)
    (hds : ∀ s ∈ S, (OMA32Rad2.val s : ℝ) ≤ d)
    {t : ℕ} (ht : 0 < t) (F : Finset ℕ → Space P → ℝ)
    (hf : ∀ s ∈ S, Depends s (F s))
    (ho : ∀ s ∈ S, ∀ r ∈ S, s ≠ r → dot (F s) (F r) = 0) :
    |sampled hP t (fun z => ∑ s ∈ S, F s z) - (t : ℝ) * mass (fun z => ∑ s ∈ S, F s z)| ≤
      d^3 * mass (fun z => ∑ s ∈ S, F s z) := by
  rw [sample_expansion,mass_decomp S F ho]
  have hc : (S.card : ℝ) ≤ d := by
    rcases count_support hP S hs hds with h|h
    · exact h
    · simp [h]; linarith
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ s ∈ S, ∑ r ∈ S, d^2 * ((mass (F s) + mass (F r))/2)) ?_ ?_
  · exact sum_le_sum fun s h => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r h' =>
      sample_pair hP (hs s h) (hs r h') (hds s h) (hds r h') ht (F s) (F r)
        (hf s h) (hf r h'))
  calc
    _ = d^2 * (S.card : ℝ) * ∑ s ∈ S, mass (F s) := by
      simp only [← mul_sum,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [pow_succ d 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg d))
        (sum_nonneg fun _ _ => mass_nonneg _)

theorem sampled_bounds (hP : ∀ p ∈ P, Nat.Prime p)
    {d b : ℝ} (hd : 1 ≤ d) {t : ℕ} (ht : 2 * d^3 ≤ (t : ℝ))
    {w : ℕ → ℝ} (hper : ∀ s ∈ P.powerset, cost w s < b → (OMA32Rad2.val s : ℝ) ≤ d)
    (F : Finset ℕ → Space P → ℝ)
    (hf : ∀ s ∈ P.powerset, Depends s (F s))
    (ho : ∀ s ∈ P.powerset, ∀ r ∈ P.powerset, s ≠ r → dot (F s) (F r) = 0)
    (hz : ∀ s ∈ P.powerset, b ≤ cost w s → ∀ x, F s x = 0) :
    let H := fun z => ∑ s ∈ P.powerset, F s z
    (t : ℝ) / 2 * mass H ≤ sampled hP t H ∧
    sampled hP t H ≤ 3 * (t : ℝ) / 2 * mass H := by
  let S := P.powerset.filter fun s => cost w s < b
  have hs : S ⊆ P.powerset := filter_subset _ _
  have he : (fun z => ∑ s ∈ S, F s z) = fun z => ∑ s ∈ P.powerset, F s z := by
    ext z
    exact sum_subset hs fun s h hn => hz s h
      (le_of_not_gt fun h' => hn (mem_filter.mpr ⟨h,h'⟩)) z
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < t := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 * d^3) ht)
  have e := sampled_close hP S (fun s h => mem_powerset.mp (hs h)) hd
    (fun s h => hper s (hs h) (mem_filter.mp h).2) ht0 F
    (fun s h => hf s (hs h)) (fun s h r h' => ho s (hs h) r (hs h'))
  rw [he,abs_le] at e
  intro H
  change -(d^3 * mass H) ≤ sampled hP t H - (t : ℝ) * mass H ∧
    sampled hP t H - (t : ℝ) * mass H ≤ d^3 * mass H at e
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ht (mass_nonneg H)]

theorem sampled_main (hP : ∀ p ∈ P, Nat.Prime p) {d b : ℝ}
    (hb : 0 < b) (hd : 1 ≤ d) {t : ℕ} (ht : 2 * d^3 ≤ (t : ℝ))
    {w : ℕ → ℝ} (hper : ∀ s ∈ P.powerset, cost w s < b → (OMA32Rad2.val s : ℝ) ≤ d)
    (F : Space P → ℝ)
    (he : ∀ z, F z * (∑ p : P, w p.val * coord P F z p) ≤ (b / 2) * (F z)^2) :
    (t : ℝ) / 2 * (b^2 / 4 * mass F) ≤ sampled hP t (g w b F) := by
  let L := fun s z => cut w b s * proj s F z
  have hf : ∀ s ∈ P.powerset, Depends s (L s) := by
    intro s _ x y h
    exact congrArg (cut w b s * ·) (proj_dep s F x y h)
  have ho : ∀ s ∈ P.powerset, ∀ r ∈ P.powerset, s ≠ r → dot (L s) (L r) = 0 := by
    intro s hs r hr hn
    have h := proj_ortho hP (mem_powerset.mp hs) (mem_powerset.mp hr) hn F F
    calc
      _ = (cut w b s * cut w b r) * dot (proj s F) (proj r F) := by
        simp only [dot,mul_sum,L]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h,mul_zero]
  have hz : ∀ s ∈ P.powerset, b ≤ cost w s → ∀ x, L s x = 0 := by
    intro s _ hs x
    simp [L,cut,max_eq_left (sub_nonpos.mpr hs)]
  exact le_trans (mul_le_mul_of_nonneg_left (mass_g_lower hP w b hb.le F he)
    (by positivity : 0 ≤ (t : ℝ)/2)) (sampled_bounds hP hd ht hper L hf ho hz).1

def extend (w : ℕ → ℝ) (b : ℝ) (a : Space P) (F : Space P → ℝ) (z : Space P) :=
    ∑ r ∈ P.powerset, res a r (g w b F) z

theorem sampled_error (hP : ∀ p ∈ P, Nat.Prime p) {d b : ℝ}
    (hd : 1 ≤ d) {t : ℕ} (ht : 2 * d^3 ≤ (t : ℝ))
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (hper : ∀ s ∈ P.powerset, cost w s < b → (OMA32Rad2.val s : ℝ) ≤ d)
    (a : Space P) (F : Space P → ℝ) (hf : ∀ z, F z ≠ 0 → ∃ p : P, z p = a p) :
    sampled hP t (extend w b a F) ≤ 3 * (t : ℝ) / 2 * (moment P w * mass F) := by
  let L := fun r => res a r (g w b F)
  have hdep : ∀ r ∈ P.powerset, Depends r (L r) := fun r _ => res_dep a r _
  have ho : ∀ s ∈ P.powerset, ∀ r ∈ P.powerset, s ≠ r → dot (L s) (L r) = 0 :=
    fun _ hs _ hr hn => res_ortho hP a (mem_powerset.mp hs) (mem_powerset.mp hr) hn _ _
  have hz : ∀ s ∈ P.powerset, b ≤ cost w s → ∀ x, L s x = 0 :=
    fun s hs => res_cost_zero hP hw b a F (mem_powerset.mp hs)
  refine (sampled_bounds hP hd ht hper L hdep ho hz).2.trans ?_
  rw [mass_decomp _ _ ho]
  exact mul_le_mul_of_nonneg_left (res_loss_sum hP hw b a F hf) (by positivity)

theorem sampled_union (hP : ∀ p ∈ P, Nat.Prime p) (J : Finset ℤ) (root : ℤ → Space P)
    (w : ℕ → ℝ) (b : ℝ) (t : ℕ) (F : Space P → ℝ)
    (h : ∀ i ∈ Icc 1 t, ∃ j ∈ J, ∀ p : P, i % p.val ≠ (root j p).val) :
    sampled hP t (g w b F) ≤ ∑ j ∈ J, sampled hP t (extend w b (root j) F) := by
  unfold sampled
  rw [← mul_sum,sum_comm (s := J)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
  obtain ⟨j,hj,hn⟩ := h i hi
  have he : extend w b (root j) F (row hP i) = g w b F (row hP i) :=
    sum_res _ _ _ (fun p heq => hn p (congrArg Fin.val heq))
  rw [← he]
  exact single_le_sum (f := fun j => extend w b (root j) F (row hP i) ^ 2)
    (fun _ _ => sq_nonneg _) hj

end Gn.Sp

namespace Gn
open Sp

/-- A function of low energy supported where each row is hit forces an actual integer sample.
The roots may coincide in any pattern. -/
theorem sieve_sample (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (J : Finset ℤ)
    (root : ℤ → Space P) (w : ℕ → ℝ) (B D : ℝ) (T : ℕ) (hB : 0 < B) (hD : 1 ≤ D)
    (hT : 2 * D ^ 3 ≤ (T : ℝ))
    (hperiod : ∀ s ∈ P.powerset, (∑ p ∈ s, w p) < B → (OMA32Rad2.val s : ℝ) ≤ D)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hmoment : 16 * (J.card : ℝ) *
      (∑ s ∈ P.powerset, (∑ p ∈ s, w p)^2 / OMA32Rad2.phi s) < B ^ 2)
    (F : Space P → ℝ) (hn : ∃ z, F z ≠ 0)
    (hf : ∀ z, F z ≠ 0 → ∀ j ∈ J, ∃ p : P, z p = root j p)
    (he : ∀ z, F z * (∑ p : P, w p.val * coord P F z p) ≤ (B / 2) * (F z)^2) :
    ∃ t ∈ Finset.Icc 1 T, ∀ j ∈ J, ∃ p : P, t % p.val = (root j p).val := by
  by_contra! h
  have h1 := sampled_main hP hB hD hT (w := w) hperiod F he
  have h2 := sampled_union hP J root w B T F h
  have h3 : (∑ j ∈ J, sampled hP T (extend w B (root j) F)) ≤
      ∑ _ ∈ J, 3 * (T : ℝ) / 2 * (moment P w * mass F) := by
    exact sum_le_sum fun j hj => sampled_error hP hD hT hw hperiod (root j) F
      (fun z hz => hf z hz j hj)
  rw [sum_const,nsmul_eq_mul] at h3
  obtain ⟨z,hz⟩ := hn
  have hmass : 0 < mass F :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hz) (single_le_sum (f := fun z => F z^2)
      (fun _ _ => sq_nonneg _) (mem_univ z))
  have hd0 : 0 < D := by linarith
  have ht0 := lt_of_lt_of_le (by positivity : 0 < 2 * D^3) hT
  change 16 * (J.card : ℝ) * moment P w < B ^ 2 at hmoment
  have h4 : 12 * (J.card : ℝ) * moment P w < B ^ 2 := by nlinarith [sq_pos_of_pos hB]
  have h5 := mul_lt_mul_of_pos_right h4 (mul_pos ht0 hmass)
  linarith only [h1.trans (h2.trans h3),h5]

end Gn

end
end

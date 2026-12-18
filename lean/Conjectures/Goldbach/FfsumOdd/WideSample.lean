import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.WindowSupply

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Partition the prime slots by the factors shared with the modulus.
A label names those factors literally and vanishes elsewhere.
-/

open Windows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Poly}
    {D : ι → ℕ} {x y : ι → Poly}

def flag (H : Poly) (x : ι → Poly) (i : ι) :=
  if IsCoprime (x i) H then 0 else x i

def flags (H : Poly) (D : ι → ℕ) :=
  (slots D).image (flag H)

theorem flags_count (hh : H.Monic) (D : ι → ℕ) :
    (flags H D).card ≤ (H.natDegree+1)^Fintype.card ι := by
  let S := insert (0 : Poly) (factors H)
  have hl : S.card ≤ H.natDegree+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((Multiset.toFinset_card_le _).trans (factors_size hh.ne_zero)) _)
  have ht : flags H D ⊆ Fintype.piFinset fun _ => S := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    rw [Fintype.mem_piFinset]
    intro i
    by_cases h : IsCoprime (x i) H
    · rw [flag,ite_eq_left h]; exact mem_insert_self _ _
    obtain ⟨hm,hi,_⟩ := mem_slots.mp hx i
    rw [flag,ite_eq_right h]
    exact mem_insert_of_mem ((mem_factors hh.ne_zero).mpr
      ⟨hm,hi,Classical.byContradiction fun hn => h (hi.coprime_iff_not_dvd.mpr hn)⟩)
  refine (card_le_card ht).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ]
  exact Nat.pow_le_pow_left hl _

abbrev Clean (H : Poly) (x : ι → Poly) := {i // IsCoprime (x i) H}

def restrictClean (H : Poly) (x : ι → Poly) {α : Type*} (y : ι → α) (i : Clean H x) :=
  y i.val

def fixedSlots (H : Poly) (x : ι → Poly) := univ.filter fun i => ¬ IsCoprime (x i) H

def fixedPart (H : Poly) (x : ι → Poly) := ∏ i ∈ fixedSlots H x, x i

def flagSet (H : Poly) (D : ι → ℕ) (x : ι → Poly) :=
  (slots D).filter fun y => flag H y = flag H x

theorem flag_spec (hx : x ∈ slots D) (hy : y ∈ flagSet H D x) (i : ι) :
    (IsCoprime (x i) H → IsCoprime (y i) H) ∧ (¬ IsCoprime (x i) H → y i = x i) := by
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  have he := congrFun hf i
  unfold flag at he
  constructor
  · intro h
    by_contra hn
    rw [ite_eq_left h,ite_eq_right hn] at he
    exact (mem_slots.mp hy i).1.ne_zero he
  · intro h
    rw [ite_eq_right h] at he
    split at he
    · exact ((mem_slots.mp hx i).1.ne_zero he.symm).elim
    exact he

omit [DecidableEq ι] in
theorem slot_split (H : Poly) (x y : ι → Poly) :
    slotProduct y = slotProduct (restrictClean H x y) * ∏ i ∈ fixedSlots H x, y i := by
  unfold slotProduct fixedSlots
  rw [← prod_filter_mul_prod_filter_not univ (fun i => IsCoprime (x i) H) y]
  congr 1
  exact prod_subtype _ (fun i => mem_filter.trans (and_iff_right (mem_univ i))) y

theorem clean_degrees (H : Poly) (D : ι → ℕ) (hx : x ∈ slots D) :
    (fixedPart H x).Monic ∧
    (∑ i, restrictClean H x D i) + (fixedPart H x).natDegree = ∑ i, D i := by
  have hf : (fixedPart H x).Monic := monic_prod_of_monic _ _ fun i _ => (mem_slots.mp hx i).1
  have hc : restrictClean H x x ∈ slots (restrictClean H x D) :=
    mem_slots.mpr fun i => mem_slots.mp hx i.val
  have he := (slot_degree hx).2
  rw [slot_split H x x] at he
  change (slotProduct (restrictClean H x x)*fixedPart H x).natDegree = _ at he
  rw [natDegree_mul (slot_degree hc).1.ne_zero hf.ne_zero,
    (slot_degree hc).2] at he
  exact ⟨hf,he⟩


theorem flag_sum (hx : x ∈ slots D) (H R : Poly) (V : Poly → ℝ) :
    ∑ y ∈ flagSet H D x, V (slotProduct y * R) =
      ∑ z ∈ unitSlots (restrictClean H x D) H, V (fixedPart H x * R * slotProduct z) := by
  refine sum_bij (fun y _ => restrictClean H x y) ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_slots.mpr (fun i => mem_slots.mp (mem_filter.mp hy).1 i.val),?_⟩
    exact IsCoprime.prod_left fun i _ => (flag_spec hx hy i.val).1 i.property
  · intro y hy w hw he
    funext i
    by_cases hi : IsCoprime (x i) H
    · exact congrFun he ⟨i,hi⟩
    exact ((flag_spec hx hy i).2 hi).trans ((flag_spec hx hw i).2 hi).symm
  · intro z hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    let y (i : ι) := if h : IsCoprime (x i) H then z ⟨i,h⟩ else x i
    refine ⟨y,mem_filter.mpr ⟨mem_slots.mpr ?_,?_⟩,?_⟩
    · intro i
      unfold y
      split
      next h => exact mem_slots.mp hz ⟨i,h⟩
      next => exact mem_slots.mp hx i
    · funext i
      by_cases h : IsCoprime (x i) H
      · have hi : IsCoprime (z ⟨i,h⟩) H :=
          hc.of_isCoprime_of_dvd_left (dvd_prod_of_mem _ (mem_univ _))
        simp only [flag,y,dite_eq_left h,ite_eq_left hi,ite_eq_left h]
      simp only [flag,y,dite_eq_right h]
    · funext i
      simp only [restrictClean,y,dite_eq_left i.property]
  · intro y hy
    have he : (∏ i ∈ fixedSlots H x, y i)=fixedPart H x :=
      prod_congr rfl fun i hi => (flag_spec hx hy i).2 (mem_filter.mp hi).2
    rw [slot_split H x y,he,mul_assoc,mul_comm (slotProduct _)]

theorem sum_flags (D : ι → ℕ) (H R : Poly) (V : Poly → ℝ) {L : ℝ}
    (h : ∀ x ∈ slots D, |∑ z ∈ unitSlots (restrictClean H x D) H,
      V (fixedPart H x * R * slotProduct z)| ≤ L) :
    |∑ y ∈ slots D, V (slotProduct y * R)| ≤ ((flags H D).card : ℝ) * L := by
  have ht : ∀ y ∈ slots D, flag H y ∈ flags H D := fun y hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to ht,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf => ?_)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  exact (congrArg abs (flag_sum hx H R V)).le.trans (h x hx)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Multiplying by a short squarefree factor does not prevent a shift
through the cube of the recurrence. In the finite residue ring, we
lift such a shift to multiplication by a unit.
-/

section
variable {R : Type*} [CommRing R] [Finite R]

theorem stable_power (t : R) : ∃ n : ℕ, 0 < n ∧ t^n*t^n=t^n := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (t ^ ·)
  wlog h : i < j generalizing i j
  · exact this j i hne.symm he.symm (by omega)
  let a := j-i
  have ha : 0 < a := by unfold a;omega
  have hx : t^i*t^a = t^i := by rw [← pow_add,Nat.add_sub_of_le h.le,← he]
  have ht (k : ℕ) : t^i*t^(a*k) = t^i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,pow_add,← mul_assoc,ih,hx]
  let n := a*(i+1)
  have hn : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_mul_of_pos_left _ ha)
  refine ⟨n,by omega,?_⟩
  calc
    t^n*t^n = t^(n-i)*(t^i*t^n) := by rw [← mul_assoc,← pow_add t (n-i),Nat.sub_add_cancel hn.le]
    _ = t^n := by rw [show t^i*t^n=t^i from ht _,← pow_add,Nat.sub_add_cancel hn.le]

theorem unit_lift {x y : R} (h : x ∣ y) (h' : y ∣ x) : ∃ u : Rˣ, x*u.val = y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := h'
  let t := a*b
  have hx : x*t=x := by unfold t;rw [← mul_assoc,← hb]
  obtain ⟨n,hn,he⟩ := stable_power t
  have hh : x*t^n=x := by
    clear he hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,hx]
  let e := t^n
  let c := b*t^(n-1)
  have hc : a*c=e := by
    change a*(b*t^(n-1))=t^n
    rw [← mul_assoc,← show t = a*b from rfl,← pow_succ',Nat.sub_add_cancel hn]
  have hi : e*e=e := he
  have hu : (e*a+(1-e))*(e*c+(1-e))=1 := by
    calc
      _ = e*e*(a*c)+(e-e*e)*(a+c)+(1-2*e+e*e) := by ring
      _ = 1 := by rw [hc,hi,hi];ring
  refine ⟨⟨_,_,hu,(mul_comm _ _).trans hu⟩,?_⟩
  change x*(e*a+(1-e)) = x*a
  rw [mul_add,← mul_assoc,mul_sub,mul_one,show x*e=x from hh,sub_self,add_zero]

theorem unit_add {x z : R} {n : ℕ} (h : x*z^n = 0) :
    ∃ u : Rˣ, x*u.val = x+x*z := by
  refine unit_lift (dvd_add (dvd_refl _) (dvd_mul_right _ _)) ⟨∑ i ∈ range n, (-z)^i,?_⟩
  have hh : x*(-z)^n = 0 := by rw [neg_pow,mul_left_comm,h,mul_zero]
  rw [show x+x*z = x*(1- -z) by ring,mul_assoc,mul_comm (1- -z),geom_sum_mul_neg,
    mul_sub,mul_one,hh,sub_zero]

end

variable {D T P A H C G : Poly}

theorem two_factors (hT : Squarefree T) (hP : Squarefree P) :
    GCDMonoid.gcd (D^𝓹) (T*P) ∣ D^2 := by
  have hl : GCDMonoid.gcd (D^𝓹) T ∣ D :=
    ((hT.squarefree_of_dvd (GCDMonoid.gcd_dvd_right _ _)).dvd_pow_iff_dvd char_pos.ne').mp
      (GCDMonoid.gcd_dvd_left _ _)
  have hr : GCDMonoid.gcd (D^𝓹) P ∣ D :=
    ((hP.squarefree_of_dvd (GCDMonoid.gcd_dvd_right _ _)).dvd_pow_iff_dvd char_pos.ne').mp
      (GCDMonoid.gcd_dvd_left _ _)
  rw [sq]
  exact (gcd_mul_dvd_mul_gcd _ _ _).trans (mul_dvd_mul hl hr)

theorem square_divisor (hT : Squarefree T) (hP : Squarefree P) (hA : A ∣ C*(T*P)) :
    GCDMonoid.gcd (C*D^𝓹) A ∣ C*D^2 := by
  have hh : GCDMonoid.gcd (C*D^𝓹) A ∣ GCDMonoid.gcd (C*D^𝓹) (C*(T*P)) :=
    GCDMonoid.dvd_gcd (GCDMonoid.gcd_dvd_left _ _) ((GCDMonoid.gcd_dvd_right _ _).trans hA)
  exact hh.trans ((gcd_mul_left' C (D^𝓹) (T*P)).dvd.trans
    (mul_dvd_mul_left _ (two_factors hT hP)))


theorem residue_dvd (h : GCDMonoid.gcd H A ∣ G) :
    AdjoinRoot.mk H A ∣ AdjoinRoot.mk H G := by
  have hg : EuclideanDomain.gcd H A ∣ G :=
    (GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _)).trans h
  apply Dvd.dvd.trans _ (map_dvd (AdjoinRoot.mk H) hg)
  rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,
    AdjoinRoot.mk_eq_zero.mpr (dvd_refl _),zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem residue_dvd_cell {B I Y : Poly} (hB : IsCoprime B Y) (hy : I ∣ G-Y) :
    AdjoinRoot.mk (B^2*I) Y ∣ AdjoinRoot.mk (B^2*I) G := by
  apply residue_dvd
  have hh : IsCoprime (B^2) (GCDMonoid.gcd (B^2*I) Y) :=
    (hB.pow_left (m := 2)).of_isCoprime_of_dvd_right (GCDMonoid.gcd_dvd_right _ _)
  have hd := hh.symm.dvd_of_dvd_mul_left (GCDMonoid.gcd_dvd_left (B^2*I) Y)
  simpa only [sub_add_cancel] using dvd_add (hd.trans hy) (GCDMonoid.gcd_dvd_right (B^2*I) Y)

theorem cube_unit {t : Poly} [Finite (AdjoinRoot (C*D^𝓹))]
    (h : AdjoinRoot.mk (C*D^𝓹) A ∣ AdjoinRoot.mk (C*D^𝓹) (C*D^2)) :
    ∃ u : (AdjoinRoot (C*D^𝓹))ˣ, AdjoinRoot.mk (C*D^𝓹) A * u.val =
      AdjoinRoot.mk (C*D^𝓹) (A+C*D^3*t) := by
  let m := AdjoinRoot.mk (C*D^𝓹)
  obtain ⟨a,ha⟩ := h
  let z := a*m D*m t
  have he : m A*z = m (C*D^3*t) := by
    unfold z
    rw [← mul_assoc,← mul_assoc,← show m (C*D^2)=m A*a from ha,
      show C*D^3*t=C*D^2*D*t by ring,map_mul m (C*D^2*D),map_mul m (C*D^2)]
  suffices hs : m A*z^(𝓹+1)=0 by
    rw [map_add,← he]
    exact unit_add hs
  rw [pow_succ,← mul_assoc,mul_right_comm,he]
  unfold z
  rw [mul_pow, mul_pow,← map_pow,← mul_assoc (m _),← mul_assoc (m _),mul_right_comm (m _) (a^𝓹),
    ← map_mul,show C*D^3*t*D^𝓹=C*D^𝓹*(D^3*t) by ring,map_mul m (C*D^𝓹),
    show m (C*D^𝓹)=0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl]
  simp

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Counting the group elements reaching a given (possibly nonunit)
residue and leading coefficient string.
-/

open FqMonicThree.Jet

variable {A H P Y Z B I D C : Poly} {J j s n : ℕ}

def asDigit (u : Hayes H J) : BoxData H J := (u.1.val,u.2)

def reach [Fintype (Hayes H J)] (A Y : Poly) : Finset (Hayes H J) :=
  univ.filter fun u => digits H J A * asDigit u = digits H J Y

def multiplicity (H : Poly) (J : ℕ) [Fintype (Hayes H J)] (A Y : Poly) : ℕ :=
  (reach (H := H) (J := J) A Y).card

section
variable [Fintype (Hayes H J)]

theorem mem_reach {u : Hayes H J} :
    u ∈ reach A Y ↔ digits H J A * asDigit u = digits H J Y := by
  simp [reach]

theorem reach_unit {v : (AdjoinRoot H)ˣ}
    (he : AdjoinRoot.mk H Y * v.val = AdjoinRoot.mk H Z) (J : ℕ)
    [Fintype (Hayes H J)] :
    multiplicity H J A Y = multiplicity H J A Z := by
  let t : Hayes H J := (v,(high J Y)⁻¹ * high J Z)
  have ht : digits H J Y * asDigit t = digits H J Z := by
    apply Prod.ext
    · exact he
    · change high J Y * ((high J Y)⁻¹ * high J Z) = high J Z
      simp
  unfold multiplicity
  apply card_bij (fun u _ => u*t)
  · intro u hu
    rw [mem_reach,show asDigit (u*t)=asDigit u*asDigit t from rfl,← mul_assoc,
      mem_reach.mp hu,ht]
  · intro u _ v _ hv
    exact mul_right_cancel hv
  · intro u hu
    refine ⟨u*t⁻¹,?_,by simp⟩
    rw [mem_reach,show asDigit (u*t⁻¹)=asDigit u*asDigit t⁻¹ from rfl,← mul_assoc,
      mem_reach.mp hu,← ht,mul_assoc,← show asDigit (t*t⁻¹)=asDigit t*asDigit t⁻¹ from rfl,
      mul_inv_cancel,show asDigit (1 : Hayes H J) = 1 from rfl,mul_one]

theorem reach_bound (hm : H.Monic) (ha : A ≠ 0) (Y : Poly) :
    multiplicity H J A Y ≤ 𝓺^A.natDegree := by
  let R := reach (H := H) (J := J) A Y
  let rep (u : Hayes H J) := AdjoinRoot.modByMonicHom hm u.1.val
  have hr (u) : rep u ∈ vectors H.natDegree := by
    unfold rep
    obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective u.1.val
    rw [← hf,AdjoinRoot.modByMonicHom_mk,mem_vectors]
    exact (degree_modByMonic_lt f hm).trans_le degree_le_natDegree
  have hr' (u) : AdjoinRoot.mk H (rep u) = u.1.val := AdjoinRoot.mk_leftInverse hm _
  have hf (u) (hu : u ∈ R) : AdjoinRoot.mk H (A*rep u) = AdjoinRoot.mk H Y := by
    rw [map_mul,hr']
    exact congrArg Prod.fst (mem_reach.mp hu)
  change R.card ≤ _
  by_cases h : R.Nonempty
  · obtain ⟨v,hv⟩ := h
    have hd (u) (hu : u ∈ R) : H ∣ A*(rep u-rep v) := by
      rw [mul_sub,← AdjoinRoot.mk_eq_mk,hf u hu,hf v hv]
    choose! q hq using hd
    rw [← card_vectors]
    apply card_le_card_of_injOn q
    · intro u hu
      change q u ∈ vectors A.natDegree
      rw [← vector_mul hm.ne_zero,← hq u hu,add_comm H.natDegree,vector_mul ha]
      exact vector_sub (hr u) (hr v)
    · intro u hu w hw he
      have hrep : rep u-rep v = rep w-rep v :=
        mul_left_cancel₀ ha (by rw [hq u hu,hq w hw,he])
      apply Prod.ext
      · apply Units.ext
        rw [← hr',← hr',sub_left_inj.mp hrep]
      · apply mul_left_cancel (a := high J A)
        exact congrArg Prod.snd ((mem_reach.mp hu).trans (mem_reach.mp hw).symm)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
end


theorem finite_residue (hm : H.Monic) : Finite (AdjoinRoot H) :=
  (Nat.card_pos_iff.mp (by rw [Crt.rc hm];positivity)).2

theorem reach_cell [Fintype (Hayes (B^2*I) J)]
    (hm : (B^2*I).Monic) (hy : IsCoprime B Y) (hz : IsCoprime B Z)
    (he : I ∣ Z-Y) :
    multiplicity (B^2*I) J A Y = multiplicity (B^2*I) J A Z := by
  let _ := finite_residue hm
  have he' : I ∣ Y-Z := by rw [← neg_sub]; exact dvd_neg.mpr he
  obtain ⟨v,hv⟩ := unit_lift (residue_dvd_cell hy he) (residue_dvd_cell hz he')
  exact reach_unit hv _

theorem reach_cube [Fintype (Hayes (C*D^𝓹) J)]
    (hm : (C*D^𝓹).Monic) (ha : GCDMonoid.gcd (C*D^𝓹) A ∣ C*D^2)
    (Y t : Poly) :
    multiplicity (C*D^𝓹) J A Y = multiplicity (C*D^𝓹) J A (Y+C*D^3*t) := by
  let _ := finite_residue hm
  suffices h : ∀ Z w, multiplicity (C*D^𝓹) J A Z ≤
      multiplicity (C*D^𝓹) J A (Z+C*D^3*w) by
    have he := h (Y+C*D^3*t) (-t)
    rw [show Y+C*D^3*t+C*D^3*(-t)=Y by ring] at he
    exact le_antisymm (h _ _) he
  intro Z w
  by_cases h : (reach (H := C*D^𝓹) (J := J) A Z).Nonempty
  · obtain ⟨v,hv⟩ := h
    have hz : AdjoinRoot.mk (C*D^𝓹) A * v.1.val = AdjoinRoot.mk (C*D^𝓹) Z :=
      congrArg Prod.fst (mem_reach.mp hv)
    have hd : AdjoinRoot.mk (C*D^𝓹) Z ∣ AdjoinRoot.mk (C*D^𝓹) A :=
      ⟨(v.1⁻¹).val,by rw [← hz,mul_assoc,Units.mul_inv,mul_one]⟩
    obtain ⟨u,hu⟩ := cube_unit (t := w) (hd.trans (residue_dvd ha))
    exact (reach_unit hu J).le
  · unfold multiplicity
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

variable {V : Poly → ℝ} {φ : BoxData H J → ℝ}

def orbit (A : Poly) (φ : BoxData H J → ℝ) (u : Hayes H J) :=
  φ (digits H J A * asDigit u)

theorem reach_sum [Fintype (Hayes H J)] (hm : H.Monic) (hn : J+H.natDegree+s=n)
    (hv : ∀ Y ∈ monics n, V Y = φ (digits H J Y)) (A : Poly) :
    (∑ Y ∈ monics n, (multiplicity H J A Y : ℝ)*V Y) =
      (𝓺:ℝ)^s * ∑ u : Hayes H J, orbit A φ u := by
  calc
    _ = ∑ Y ∈ monics n, ∑ u : Hayes H J,
        if digits H J A * asDigit u = digits H J Y then V Y else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]
      have hb : (monics n).filter (fun Y => digits H J A * asDigit u = digits H J Y) =
          box n (digits H J A * asDigit u) := filter_congr (fun _ _ => eq_comm)
      rw [hb]
      trans ∑ _Y ∈ box n (digits H J A * asDigit u), orbit A φ u
      · refine sum_congr rfl fun Y hY => ?_
        rw [hv Y (mem_filter.mp hY).1,(mem_box.mp hY).2]
        rfl
      rw [sum_const,nsmul_eq_mul,box_card hm (by omega),
        show n-J-H.natDegree=s by omega,Nat.cast_pow]

theorem orbit_energy [Fintype (Hayes H J)] (hm : H.Monic) (hn : J+H.natDegree+s=n)
    (hv : ∀ Y ∈ monics n, V Y = φ (digits H J Y)) (ha : A ≠ 0) :
    (𝓺:ℝ)^s * (∑ u : Hayes H J, (orbit A φ u)^2) ≤
      (𝓺:ℝ)^A.natDegree * ∑ Y ∈ monics n, V Y ^ 2 := by
  have h := reach_sum (V := fun Y => V Y^2) (φ := fun x => φ x^2) hm hn
    (fun Y hY => congrArg (· ^ 2) (hv Y hY)) A
  unfold orbit at *
  rw [← h,mul_sum]
  exact sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast reach_bound (J := J) hm ha Y) (sq_nonneg _)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Uniform averaging on a progression of monic polynomials. Translation
preserves the underlying degree and leading coefficient.
-/

variable {C H G Z : Poly} {s J n k : ℕ} {V W : Poly → ℝ}

theorem translate_monics (ht : Z ∈ vectors n)
    {R : Type*} [AddCommMonoid R] (F : Poly → R) :
    ∑ x ∈ monics n, F (x+Z) = ∑ x ∈ monics n, F x := by
  have ha (x) (hx : x ∈ monics n) : x+Z ∈ monics n :=
    mem_monics.mpr (monicAt_add (mem_monics.mp hx) (mem_vectors.mp ht))
  refine sum_bij (fun x _ => x+Z) ha (fun _ _ _ _ e => add_right_cancel e) ?_ (fun _ _ => rfl)
  intro x hx
  refine ⟨x-Z,mem_monics.mpr ?_,sub_add_cancel _ _⟩
  rw [sub_eq_add_neg]
  exact monicAt_add (mem_monics.mp hx) (by rw [degree_neg];exact mem_vectors.mp ht)

def mean (H : Poly) (s : ℕ) (W : Poly → ℝ) (Y : Poly) :=
  ((𝓺:ℝ)^s)⁻¹ * ∑ t ∈ vectors s, W (Y+H*t)

def steady (H : Poly) (s : ℕ) (V : Poly → ℝ) :=
  ∀ t ∈ vectors s, ∀ Y : Poly, V (Y+H*t) = V Y

theorem steady_mean (H : Poly) (s : ℕ) (W : Poly → ℝ) : steady H s (mean H s W) := by
  intro t ht Y
  unfold mean
  congr 1
  simpa only [mul_add,add_assoc,add_comm (H*t)] using
    sum_shift ht (fun Z => W (Y+H*Z))

theorem mean_fixed (hv : steady H s V) : mean H s V = V := by
  funext Y
  rw [mean,sum_congr rfl (fun t ht => hv t ht Y),sum_const,nsmul_eq_mul,card_vectors,
    Nat.cast_pow,inv_mul_cancel_left₀ (by positivity)]

theorem mean_comm (H G : Poly) (s k : ℕ) (W : Poly → ℝ) :
    mean H s (mean G k W) = mean G k (mean H s W) := by
  funext Y
  unfold mean
  simp only [← mul_sum]
  rw [mul_left_comm,sum_comm]
  congr 2
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => congrArg W (add_right_comm _ _ _)

theorem mean_sub (H : Poly) (s : ℕ) (V W : Poly → ℝ) :
    mean H s (V-W) = mean H s V - mean H s W := by
  funext Y
  simp only [Pi.sub_apply,mean,sum_sub_distrib,mul_sub]

theorem mean_nonneg (hv : ∀ Y, 0 ≤ V Y) (H : Poly) (s : ℕ) (Y : Poly) :
    0 ≤ mean H s V Y :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => hv _)

theorem mean_le {a : ℝ} (hv : ∀ Y, V Y ≤ a) (H : Poly) (s : ℕ) (Y : Poly) :
    mean H s V Y ≤ a := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := vectors s) fun t _ => hv (Y+H*t))
    (by positivity : 0 ≤ ((𝓺:ℝ)^s)⁻¹)).trans
  rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,inv_mul_cancel_left₀ (by positivity)]

theorem mean_pair (hH : H ≠ 0) (hk : H.natDegree+s ≤ n) (hv : steady H s V)
    (W : Poly → ℝ) :
    (∑ Y ∈ monics n, V Y * mean H s W Y) = ∑ Y ∈ monics n, V Y * W Y := by
  simp only [mean,mul_left_comm (V _) (((𝓺:ℝ)^s)⁻¹),← mul_sum]
  conv_lhs =>
    arg 2
    simp only [mul_sum]
    rw [sum_comm]
  have he (t) (ht : t ∈ vectors s) : (∑ Y ∈ monics n, V Y * W (Y+H*t)) =
      ∑ Y ∈ monics n, V Y * W Y := by
    have hg := vectors_le ((vector_mul hH).mpr ht) hk
    simpa only [hv t ht] using translate_monics hg (fun Y => V Y * W Y)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,
    inv_mul_cancel_left₀ (by positivity)]

theorem mean_mass (hH : H ≠ 0) (hk : H.natDegree+s ≤ n) (W : Poly → ℝ) :
    (∑ Y ∈ monics n, mean H s W Y) = ∑ Y ∈ monics n, W Y := by
  simpa only [one_mul] using mean_pair (V := fun _ => 1) hH hk (fun _ _ _ => rfl) W

theorem steady_digits (hm : H.Monic) (hn : J+H.natDegree+s=n) (hv : steady H s V) :
    ∃ φ : BoxData H J → ℝ, ∀ Y ∈ monics n, V Y = φ (digits H J Y) := by
  have hb (d : BoxData H J) : (box n d).Nonempty :=
    card_pos.mp (by rw [box_card hm (by omega)];positivity)
  choose T hT using hb
  refine ⟨fun d => V (T d),fun Y hY => ?_⟩
  let Z := T (digits H J Y)
  obtain ⟨hz,he⟩ := mem_box.mp (hT (digits H J Y))
  obtain ⟨⟨t,ht⟩,hd⟩ := (digits_eq hz (mem_monics.mp hY) (by omega)).mp he
  rw [ht,small_mul_iff hm.ne_zero (by omega),show n-J-H.natDegree=s by omega] at hd
  have h : Y+H*t=Z := by rw [← ht,add_sub_cancel]
  change V Y = V Z
  rw [← h,hv t (mem_vectors.mpr hd)]

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Tests cancelling the principal character, with allowance for two
squarefree factors in the nonunit part.
-/
open FqMonicThree.Jet FqMonicThree.RayApprox

variable {B I H A D P C T : Poly} {j J n s k : ℕ} {V : Poly → ℝ}

structure Test (I H : Poly) (J n s : ℕ) (V : Poly → ℝ) : Prop where
  monic : H.Monic
  length : J+H.natDegree+s=n
  flat : steady H s V
  cancel : ∀ [Fintype (Hayes H J)], ∀ (A T P : Poly),
    A ∣ I*(T*P) → Squarefree T → Squarefree P →
    (∑ Y ∈ monics n, (multiplicity H J A Y : ℝ) * V Y) = 0

theorem test_cell (hm : (B^2*I).Monic) (hn : j+(B^2*I).natDegree+s=n)
    (hv : steady (B^2*I) s V)
    (hb : ∀ Y ∈ monics n, V Y ≠ 0 → IsCoprime B Y)
    (hi : ∀ Y ∈ monics n, ∀ Z ∈ monics n, V Y ≠ 0 → V Z ≠ 0 → I ∣ Z-Y)
    (hz : (∑ Y ∈ monics n, V Y)=0) :
    Test I (B^2*I) j n s V := by
  refine ⟨hm,hn,hv,?_⟩
  intro _ A _ _ _ _ _
  by_cases h : ∃ Z ∈ monics n, V Z ≠ 0
  · obtain ⟨Z,hZ,hz'⟩ := h
    trans (multiplicity (B^2*I) j A Z : ℝ) * ∑ Y ∈ monics n, V Y
    · rw [mul_sum]
      refine sum_congr rfl fun Y hY => ?_
      by_cases h : V Y = 0
      · simp only [h,mul_zero]
      rw [reach_cell hm (hb Y hY h) (hb Z hZ hz') (hi Y hY Z hZ h hz')]
    rw [hz,mul_zero]
  · push Not at h
    exact sum_eq_zero fun Y hY => by rw [h Y hY,mul_zero]

theorem test_cube (hm : (C*D^𝓹).Monic) (hn : J+(C*D^𝓹).natDegree+s=n)
    (hi : I ∣ C) (hk : (C*D^3).natDegree+k ≤ n)
    (hv : steady (C*D^𝓹) s V) (hz : ∀ Y, mean (C*D^3) k V Y = 0) :
    Test I (C*D^𝓹) J n s V := by
  refine ⟨hm,hn,hv,?_⟩
  intro _ A T P ha ht hp
  have hd : GCDMonoid.gcd (C*D^𝓹) A ∣ C*D^2 :=
    square_divisor ht hp (ha.trans (mul_dvd_mul_right hi _))
  have h : steady (C*D^3) k (fun Y => (multiplicity (C*D^𝓹) J A Y : ℝ)) :=
    fun t _ Y => congrArg Nat.cast (reach_cube hm hd Y t).symm
  have hc : C ≠ 0 := left_ne_zero_of_mul hm.ne_zero
  have hD : D ≠ 0 := by
    intro he
    have h := right_ne_zero_of_mul hm.ne_zero
    exact h (by rw [he,zero_pow char_pos.ne'])
  rw [← mean_pair (mul_ne_zero hc (pow_ne_zero _ hD)) hk h V]
  exact sum_eq_zero fun Y _ => by rw [hz,mul_zero]

theorem Test.orbits [Fintype (Hayes H J)]
    (hv : Test I H J n s V) (ha : A.Monic) (hd : A ∣ I*(T*P))
    (ht : Squarefree T) (hp : Squarefree P) :
    ∃ φ : BoxData H J → ℝ, (∀ Y ∈ monics n, V Y = φ (digits H J Y)) ∧
      (∑ u : Hayes H J, orbit A φ u) = 0 ∧
      (𝓺:ℝ)^s * (∑ u : Hayes H J, (orbit A φ u)^2) ≤
        (𝓺:ℝ)^A.natDegree * ∑ Y ∈ monics n, V Y ^ 2 := by
  obtain ⟨φ,hφ⟩ := steady_digits hv.monic hv.length hv.flat
  refine ⟨φ,hφ,?_,orbit_energy hv.monic hv.length hφ ha.ne_zero⟩
  have he := reach_sum hv.monic hv.length hφ A
  rw [hv.cancel A T P hd ht hp] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

theorem digits_mul (ha : A.Monic) (hp : P.Monic) :
    digits H J (A*P) = digits H J A * digits H J P := by
  apply Prod.ext
  · exact map_mul (AdjoinRoot.mk H) _ _
  · exact high_mul J ha hp

theorem orbit_onRay (φ : BoxData H J → ℝ) (ha : A.Monic) (hp : P.Monic) :
    onRay (MonoidHom.id (Hayes H J)) (fun u => (orbit A φ u : ℂ)) P =
      if IsCoprime P H then (φ (digits H J (A*P)) : ℂ) else 0 := by
  by_cases hc : IsCoprime P H
  · rw [ite_eq_left hc,onRay,dite_eq_left ⟨hp,hc⟩,MonoidHom.id_apply,orbit,digits_mul ha hp]
    have he : asDigit (mixedRayAt (𝓚) J H ⟨P,hp,hc⟩) = digits H J P := by
      apply Prod.ext
      · rfl
      · change reciprocalAt (𝓚) J P hp = high J P
        rw [high,dite_eq_left hp]
    rw [he]
  · rw [ite_eq_right hc,onRay,dite_eq_right (fun h => hc h.2)]

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
A square-root bound for the sum of a test over any collection of
unit slots, multiplied by a fixed admissible polynomial.
-/

open FqMonicThree.Jet FqMonicThree.RayApprox

variable {I H A T P : Poly} {n s J : ℕ} {V : Poly → ℝ}

def scatter (n s : ℕ) (V : Poly → ℝ) :=
  Real.sqrt ((𝓺:ℝ)^(n-s) * ∑ Y ∈ monics n, V Y^2)

theorem scatter_nonneg (n s : ℕ) (V : Poly → ℝ) : 0 ≤ scatter n s V :=
  Real.sqrt_nonneg _

theorem scatter_bound {a b : ℕ} {E : ℝ} (hn : a+b=n) (hs : s ≤ n)
    (h : (𝓺:ℝ)^s * E ≤ (𝓺:ℝ)^a * ∑ Y ∈ monics n, V Y ^ 2) :
    Real.sqrt ((𝓺:ℝ)^b) * Real.sqrt E ≤ scatter n s V := by
  rw [scatter,← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((mul_le_mul_iff_right₀ (by positivity : 0 < (𝓺:ℝ)^s)).mp ?_)
  rw [mul_left_comm,← mul_assoc ((𝓺:ℝ)^s),← pow_add,Nat.add_sub_of_le hs]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (𝓺:ℝ)^b)).trans_eq ?_
  rw [← mul_assoc,← pow_add,add_comm b,hn]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Test.units (hv : Test I H J n s V) (ha : A.Monic) (hd : A ∣ I*(T*P))
    (ht : Squarefree T) (hp : Squarefree P) (D : ι → ℕ)
    (hd' : ∀ i, 0 < D i) (hn : A.natDegree+(∑ i, D i)=n) :
    |∑ x ∈ unitSlots D H, V (A * slotProduct x)| ≤
      ((H.natDegree:ℝ)+J+2)^Fintype.card ι * scatter n s V := by
  let _ := residueUnitsFintype H hv.monic
  obtain ⟨φ,hφ,hz,he⟩ := hv.orbits ha hd ht hp
  let F (u : Hayes H J) := (orbit A φ u : ℂ)
  have hF : (∑ u, F u) = 0 := by
    unfold F
    rw [← Complex.ofReal_sum,hz,Complex.ofReal_zero]
  have hsum : (∑ x ∈ slots D, onRay (MonoidHom.id (Hayes H J)) F (slotProduct x)) =
      ((∑ x ∈ unitSlots D H, V (A*slotProduct x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum,unitSlots,sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have hm := slot_degree hx
    have hg : A*slotProduct x ∈ monics n := mem_monics.mpr
      ⟨ha.mul hm.1,by rw [natDegree_mul ha.ne_zero hm.1.ne_zero,hm.2,hn]⟩
    unfold F
    rw [orbit_onRay _ ha hm.1,hφ _ hg]
  have hr := slot_projection hv.monic (MonoidHom.id (Hayes H J)) Function.surjective_id D hd' F
  rw [hsum,hF,mul_zero,zero_div,sub_zero,Complex.norm_real,Real.norm_eq_abs] at hr
  refine hr.trans ?_
  simp only [F,Complex.norm_real,Real.norm_eq_abs,sq_abs,slotError,mul_assoc]
  have hl := hv.length
  exact mul_le_mul_of_nonneg_left (scatter_bound hn (by omega) he)
    (by positivity)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The projection estimate over the complete family of admissible
smooth samples. A residual polynomial may have the multiplicities
forced by the prescribed residue.
-/
open Windows

variable {B H I R : Poly} {m t J s n U : ℕ} {D : Fin m → ℕ} {V : Poly → ℝ}

def residual (I : Poly) (d : ℕ) :=
  (monics d).filter fun R => ∃ T : Poly, Squarefree T ∧ R ∣ I*T

theorem residual_pool (I : Poly) : residualPool (residual I) := fun _ => filter_subset _ _

def draws (I : Poly) (m t n : ℕ) := sample m t n (residual I)

theorem draw_sub (I : Poly) (hf : Fit m t n) : draws I m t n ⊆ monics n :=
  sample_sub hf (residual_pool _)

theorem draw_smooth (hf : Fit m t n) (hr : R ∈ draws I m t n) :
    smoothAt (cap m t) R := (sample_property hf (residual_pool I) hr).2

theorem Test.profile (hv : Test I H J n s V) (hf : Fit m t n)
    (hd : D ∈ profiles m t) (hr : R ∈ residual I (rest n D)) :
    |∑ y ∈ slots D, V (slotProduct y * R)| ≤
      ((n:ℝ)+2)^(2*m) * scatter n s V := by
  obtain ⟨hr,T,ht,hdv⟩ := mem_filter.mp hr
  obtain ⟨hm,he⟩ := mem_monics.mp hr
  have hlen := hv.length
  have hb : (H.natDegree:ℝ)+J+2 ≤ n+2 := by exact_mod_cast (by omega :
    H.natDegree+J+2 ≤ n+2)
  have hw (x : Fin m → Poly) (hx : x ∈ slots D) :
      |∑ z ∈ unitSlots (restrictClean H x D) H, V (fixedPart H x * R * slotProduct z)| ≤
        ((n:ℝ)+2)^m * scatter n s V := by
    obtain ⟨hp,hep⟩ := clean_degrees H D hx
    have hdiv : fixedPart H x * R ∣ I*(T*fixedPart H x) := by
      rw [← mul_assoc I,mul_comm (I*T)]
      exact mul_dvd_mul_left _ hdv
    have hpos (i : Clean H x) : 0 < restrictClean H x D i :=
      lt_of_lt_of_le (by have := hf.positive;positivity) (slot_lengths hd i.val).1
    have hl : (fixedPart H x * R).natDegree + (∑ i, restrictClean H x D i) = n := by
      rw [natDegree_mul hp.ne_zero hm.ne_zero,he]
      have := (remainder hf hd).2.2
      omega
    have hc : Fintype.card (Clean H x) ≤ m := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (fun i : Clean H x => i.val) Subtype.val_injective
    refine (hv.units (hp.mul hm) hdiv ht (square_slots hd hx _) _ hpos hl).trans ?_
    apply mul_le_mul_of_nonneg_right _ (scatter_nonneg _ _ _)
    exact (pow_le_pow_left₀ (by positivity) hb _).trans
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n+2)) hc)
  refine (sum_flags D H R V hw).trans ?_
  rw [two_mul,pow_add,mul_assoc (((n:ℝ)+2)^m)]
  have hcount : ((flags H D).card : ℝ) ≤ ((n:ℝ)+2)^m := by
    have h := flags_count hv.monic D
    rw [Fintype.card_fin] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : H.natDegree+1 ≤ n+2) _)
  exact mul_le_mul_of_nonneg_right hcount
    (mul_nonneg (by positivity) (scatter_nonneg _ _ _))

def samplePrice (m t n : ℕ) := t^m * 𝓺^(3*(m+1)*t) * (n+2)^(2*m)

theorem Test.sample (hv : Test I H J n s V) (hf : Fit m t n) :
    |∑ Y ∈ draws I m t n, V Y| ≤ (samplePrice m t n : ℝ) * scatter n s V := by
  rw [draws,sample_sum hf (residual_pool I)]
  let D₀ := ((n:ℝ)+2)^(2*m) * scatter n s V
  have h₀ : 0 ≤ D₀ := mul_nonneg (by positivity) (scatter_nonneg _ _ _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (D) (hd : D ∈ profiles m t) :
      |∑ R ∈ residual I (rest n D), ∑ y ∈ slots D, V (slotProduct y * R)| ≤
        (𝓺:ℝ)^(3*(m+1)*t) * D₀ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ hr => hv.profile hf hd hr).trans ?_)
    have hc := card_le_card (residual_pool I (rest n D))
    rw [card_monics] at hc
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.trans (Nat.pow_le_pow_right order_pos (remainder hf hd).2.1)) h₀
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,profiles_card]
  simp only [D₀,samplePrice,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,mul_assoc]

theorem Test.energy (hv : Test I H J n s V) (hf : Fit m t n)
    (hV : (∑ Y ∈ monics n, V Y^2) = ∑ Y ∈ draws I m t n, V Y)
    (hU : (samplePrice m t n)^2 ≤ 𝓺^U) :
    (∑ Y ∈ monics n, V Y^2) ≤ (𝓺:ℝ)^(n-s+U) := by
  let E := ∑ Y ∈ monics n, V Y^2
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have h := hv.sample hf
  rw [← hV,abs_of_nonneg he] at h
  change E ≤ _
  rcases he.eq_or_lt with hz|hp
  · rw [← hz];positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sq]
  refine (pow_le_pow_left₀ he h 2).trans ?_
  rw [mul_pow,scatter,Real.sq_sqrt (mul_nonneg (by positivity) he),← mul_assoc,
    mul_comm ((samplePrice m t n : ℝ)^2),pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hU) (by positivity)) he

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Take the empirical mean separately in each prescribed extra class.
The centering term is constant along shifts through the full modulus.
-/

open Windows

variable {I B H Y Z : Poly} {n s k j m t : ℕ} {u : BoxData I j}
    {W V : Poly → ℝ}

def outer (B : Poly) (n : ℕ) (u : BoxData I j) :=
  (box n u).filter fun y => IsCoprime B y

def inner (B : Poly) (m t n : ℕ) (u : BoxData I j) :=
  (outer B n u).filter (· ∈ draws I m t n)

def rate (B : Poly) (m t n : ℕ) (u : BoxData I j) : ℝ :=
  ((inner B m t n u).card:ℝ)/(outer B n u).card

def raw (B : Poly) (m t n : ℕ) (u : BoxData I j) (Y : Poly) : ℝ :=
  if Y ∈ inner B m t n u then 1 else 0

def baseline (B : Poly) (m t n : ℕ) (u : BoxData I j) (Y : Poly) : ℝ :=
  if Y ∈ outer B n u then rate B m t n u else 0

theorem mem_outer : Y ∈ outer B n u ↔ monicAt n Y ∧ digits I j Y = u ∧ IsCoprime B Y := by
  rw [outer,mem_filter,mem_box,and_assoc]

theorem outer_sub (B : Poly) (n : ℕ) (u : BoxData I j) : outer B n u ⊆ monics n :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem inner_sub (B : Poly) (m t n : ℕ) (u : BoxData I j) :
    inner B m t n u ⊆ outer B n u := filter_subset _ _

theorem rate_range (B : Poly) (m t n : ℕ) (u : BoxData I j) :
    0 ≤ rate B m t n u ∧ rate B m t n u ≤ 1 := by
  unfold rate
  refine ⟨by positivity,?_⟩
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (inner_sub B m t n u)) (by positivity)

theorem raw_range (B : Poly) (m t n : ℕ) (u : BoxData I j) (Y : Poly) :
    0 ≤ raw B m t n u Y ∧ raw B m t n u Y ≤ 1 := by
  unfold raw
  split <;> simp

theorem base_range (B : Poly) (m t n : ℕ) (u : BoxData I j) (Y : Poly) :
    0 ≤ baseline B m t n u Y ∧ baseline B m t n u Y ≤ 1 := by
  unfold baseline
  split
  · exact rate_range _ _ _ _ _
  simp

theorem base_mass (B : Poly) (m t n : ℕ) (u : BoxData I j) :
    (∑ Y ∈ monics n, (raw B m t n u - baseline B m t n u) Y) = 0 := by
  simp only [Pi.sub_apply,raw,baseline,sum_sub_distrib]
  rw [← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr ((inner_sub _ _ _ _ _).trans (outer_sub _ _ _)),
    inter_eq_right.mpr (outer_sub _ _ _),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hc := card_le_card (inner_sub B m t n u)
  by_cases h : (outer B n u).card = 0
  · rw [h,Nat.eq_zero_of_le_zero (hc.trans_eq h),Nat.cast_zero,zero_mul,sub_zero]
  rw [rate,mul_div_cancel₀ _ (by exact_mod_cast h),sub_self]

theorem outer_change (hy : Y ∈ outer B n u) (hz : monicAt n Z)
    (he : digits I j Y = digits I j Z) (hd : B ∣ Y-Z) : Z ∈ outer B n u := by
  obtain ⟨_,hu,hb⟩ := mem_outer.mp hy
  exact mem_outer.mpr ⟨hz,he.symm.trans hu,(isCoprime_transfer hb.symm hd).symm⟩

theorem outer_shift (hy : Y ∈ outer B n u) (hj : j ≤ n)
    (hd : B^2*I ∣ Z) (hz : Z ∈ vectors (n-j)) : Y+Z ∈ outer B n u := by
  have hm := (mem_outer.mp hy).1
  have hm' := monicAt_add hm (mem_vectors.mp (vectors_le hz (Nat.sub_le _ _)))
  have hi : I ∣ Z := (dvd_mul_left _ _).trans hd
  have hb : B ∣ Z := (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _).trans hd
  refine outer_change hy hm' ?_ ?_
  · symm
    rw [digits_eq hm' hm hj,add_sub_cancel_left]
    exact ⟨hi,mem_vectors.mp hz⟩
  rw [show Y-(Y+Z) = -Z by ring]
  exact dvd_neg.mpr hb

def Supported (B : Poly) (n : ℕ) (u : BoxData I j) (W : Poly → ℝ) :=
  ∀ Y, W Y ≠ 0 → Y ∈ outer B n u

theorem Supported.sub (hw : Supported B n u W) (hv : Supported B n u V) :
    Supported B n u (W-V) := by
  intro Y hn
  by_cases h : W Y = 0
  · exact hv Y (by intro e;exact hn (by rw [Pi.sub_apply,h,e,sub_zero]))
  exact hw Y h

theorem raw_support (B : Poly) (m t n : ℕ) (u : BoxData I j) :
    Supported B n u (raw B m t n u) := by
  intro Y h
  exact inner_sub B m t n u (by by_contra hn;exact h (ite_eq_right hn))

theorem base_support (B : Poly) (m t n : ℕ) (u : BoxData I j) :
    Supported B n u (baseline B m t n u) := by
  intro Y h
  by_contra hn
  exact h (ite_eq_right hn)

theorem Supported.mean (hw : Supported B n u W) (hh : H ≠ 0) (hd : B^2*I ∣ H)
    (hl : j+H.natDegree+s ≤ n) : Supported B n u (mean H s W) := by
  intro Y hy
  by_contra hn
  apply hy
  rw [Wide.mean,sum_eq_zero,mul_zero]
  intro t ht
  by_contra h
  have hz : -(H*t) ∈ vectors (n-j) := by
    rw [mem_vectors,degree_neg]
    exact mem_vectors.mp (vectors_le ((vector_mul hh).mpr ht) (by omega))
  have h₀ := outer_shift (hw _ h) (by omega) (dvd_neg.mpr (dvd_mul_of_dvd_left hd t)) hz
  rw [show Y+H*t+ -(H*t)=Y by ring] at h₀
  exact hn h₀

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The energy of the projected weight is its correlation with the
original sample. This identity avoids a pointwise equidistribution
requirement for a large modulus.
-/

open Windows

variable {B H I G D : Poly} {n s j k J m t U r : ℕ}
    {u : BoxData I j} {W V : Poly → ℝ}

theorem Supported.pair (hv : Supported B n u V) (hf : Fit m t n) :
    (∑ Y ∈ monics n, V Y * raw B m t n u Y) = ∑ Y ∈ draws I m t n, V Y := by
  calc
    _ = ∑ Y ∈ monics n, if Y ∈ draws I m t n then V Y else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      by_cases h : V Y = 0
      · simp [h]
      simp [raw,inner,hv Y h]
    _ = _ := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (draw_sub I hf)]

theorem Supported.pair_base (hv : Supported B n u V)
    (h : (∑ Y ∈ monics n, V Y) = 0) (m t : ℕ) :
    (∑ Y ∈ monics n, V Y * baseline B m t n u Y) = 0 := by
  trans (∑ Y ∈ monics n, V Y) * rate B m t n u
  · rw [sum_mul]
    refine sum_congr rfl fun Y _ => ?_
    by_cases h₀ : V Y = 0
    · rw [h₀,zero_mul,zero_mul]
    rw [baseline,ite_eq_left (hv Y h₀)]
  rw [h,zero_mul]

theorem pair_steady (hG : G ≠ 0) (hk : G.natDegree+k ≤ n)
    (hv : ∀ y, mean G k V y = 0) (W : Poly → ℝ) :
    (∑ Y ∈ monics n, V Y * mean G k W Y) = 0 := by
  rw [sum_congr rfl (fun Y _ => mul_comm (V Y) _),
    ← mean_pair hG hk (steady_mean G k W) V]
  exact sum_eq_zero fun Y _ => by rw [hv,mul_zero]

theorem projected_corr (hH : H ≠ 0) (hl : H.natDegree+s ≤ n)
    (he : V = mean H s (raw B m t n u - W))
    (hv : Supported B n u V) (hf : Fit m t n)
    (hw : (∑ Y ∈ monics n, V Y * W Y) = 0) :
    (∑ Y ∈ monics n, V Y^2) = ∑ Y ∈ draws I m t n, V Y := by
  have hs : steady H s V := he.symm ▸ steady_mean _ _ _
  have h := mean_pair hH hl hs (raw B m t n u - W)
  rw [← he] at h
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,hw,sub_zero] at h
  simpa only [sq] using h.trans (hv.pair hf)

def centered (B : Poly) (m t n : ℕ) (u : BoxData I j) :=
  raw B m t n u - baseline B m t n u

def deviation (G : Poly) (r : ℕ) (W : Poly → ℝ) := W-mean G r W

theorem deviation_vanish (G H : Poly) (r s : ℕ) (W : Poly → ℝ) (Y : Poly) :
    mean G r (mean H s (deviation G r W)) Y = 0 := by
  rw [mean_comm,deviation,mean_sub G r,mean_fixed (steady_mean G r W),sub_self]
  simp [mean]

def energyOK (B : Poly) (n s U : ℕ) (V : Poly → ℝ) : Prop :=
  (∀ Y, V Y ≠ 0 → IsCoprime B Y) ∧
  (∑ Y ∈ monics n, V Y^2) ≤ (𝓺:ℝ)^(n-s+U)

theorem centered_ok (hm : (B^2*I).Monic) (hn : j+(B^2*I).natDegree+k=n)
    (hf : Fit m t n) (hU : samplePrice m t n ^ 2 ≤ 𝓺^U) (u : BoxData I j) :
    energyOK B n k U (mean (B^2*I) k (centered B m t n u)) := by
  let V := mean (B^2*I) k (centered B m t n u)
  have hv : Supported B n u V :=
    ((raw_support B m t n u).sub (base_support _ _ _ _ _)).mean hm.ne_zero dvd_rfl hn.le
  have hz : (∑ Y ∈ monics n, V Y) = 0 := by
    unfold V
    rw [mean_mass hm.ne_zero (by omega)]
    exact base_mass _ _ _ _ _
  have hc (Y) (h : V Y ≠ 0) := (mem_outer.mp (hv Y h)).2
  have ht : Test I (B^2*I) j n k V := by
    refine test_cell hm hn (steady_mean _ _ _) (fun Y _ h => (hc Y h).2) ?_ hz
    intro Y hY Z hZ hy hz
    exact ((digits_eq (I := I) (j := j) (mem_monics.mp hZ) (mem_monics.mp hY)
      (by omega)).mp ((hc Z hz).1.trans (hc Y hy).1.symm)).1
  exact ⟨fun Y h => (hc Y h).2,ht.energy hf (projected_corr hm.ne_zero
    (s := k) (by omega) rfl hv hf (hv.pair_base hz m t)) hU⟩

theorem deviation_ok (hH : (B^2*I*D^𝓹).Monic) (hG : (B^2*I*D^3).Monic)
    (hn : J+(B^2*I*D^𝓹).natDegree+s=n) (hj : j ≤ J)
    (hk : j+(B^2*I*D^3).natDegree+r ≤ n) (hf : Fit m t n)
    (hU : samplePrice m t n ^ 2 ≤ 𝓺^U) (u : BoxData I j) :
    energyOK B n s U (mean (B^2*I*D^𝓹) s (deviation (B^2*I*D^3) r (raw B m t n u))) := by
  let G := B^2*I*D^3
  let H := B^2*I*D^𝓹
  let R := raw B m t n u
  let V := mean H s (deviation G r R)
  have hv : Supported B n u V := by
    have h := raw_support B m t n u
    exact (h.sub (h.mean hG.ne_zero (dvd_mul_right _ _) hk)).mean
      hH.ne_zero (dvd_mul_right _ _) (by unfold H;omega)
  have hl : G.natDegree+r ≤ n := by unfold G;omega
  have hz : ∀ y, mean G r V y = 0 := deviation_vanish _ _ _ _ _
  have ht : Test I H J n s V :=
    test_cube hH hn (dvd_mul_left _ _) hl (steady_mean _ _ _) hz
  refine ⟨fun Y h => (mem_outer.mp (hv Y h)).2.2,ht.energy hf ?_ hU⟩
  exact projected_corr hH.ne_zero (s := s) (by omega) rfl hv hf
    (pair_steady hG.ne_zero hl hz R)

end
end OddGoldbach.Critical.Wide

end

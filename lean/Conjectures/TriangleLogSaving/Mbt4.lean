import Mathlib
open Finset
noncomputable section
namespace CubeMix
variable {d : ℕ}
abbrev X (d : ℕ) := Fin d → Bool
abbrev P (d : ℕ) := Equiv.Perm (X d)
def add (x y : X d) : X d := fun i => xor (x i) (y i)
def flip (x : X d) : P d where
  toFun := add x
  invFun := add x
  left_inv y := by ext i; simp [add]
  right_inv y := by ext i; simp [add]

def sign (b : Bool) : ℝ := if b then -1 else 1
def ch (A : Finset (Fin d)) (x : X d) : ℝ := ∏ i ∈ A, sign (x i)
def unit (i : Fin d) : X d := fun j => decide (j=i)
def mask (A : Finset (Fin d)) (x : X d) := decide (ch A x = -1)
lemma sgn (x y : Bool) : sign (xor x y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]
lemma sinj : Function.Injective sign := by
  intro x y h
  cases x <;> cases y <;> norm_num [sign] at *
lemma ch_add (A : Finset (Fin d)) (x y : X d) :
    ch A (add x y) = ch A x * ch A y := by simp [ch,add,sgn,prod_mul_distrib]
lemma ch_sq (A : Finset (Fin d)) (x : X d) : ch A x * ch A x = 1 := by
  unfold ch
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => by unfold sign; split <;> norm_num
lemma ch_unit (A : Finset (Fin d)) (i : Fin d) :
    ch A (unit i) = if i ∈ A then -1 else 1 := by
  simp [ch,sign,unit,prod_ite_eq']
lemma maskval (A : Finset (Fin d)) (x : X d) : sign (mask A x) = ch A x := by
  rcases eq_or_ne (ch A x) (-1) with h|h
  · simp [sign,mask,h]
  · have ha : ch A x = 1 := by
      rcases mul_eq_zero.mp (show (ch A x - 1)*(ch A x+1) = 0 by nlinarith [ch_sq A x]) with l|l
      · linarith
      · exact False.elim (h (by linarith))
    norm_num [sign,mask,ha]

def adjust (z : X d) (b : Bool) : X d := fun i => b && z i
lemma adj (A : Finset (Fin d)) (z : X d) (b : Bool) :
    ch A (adjust z b) = if b then ch A z else 1 := by
  cases b <;> simp [adjust,ch,sign]

def shear (C : Finset (Fin d)) (z : X d) (x : X d) :=
  add x (adjust z (mask C x))

lemma shear_sq {C : Finset (Fin d)} {z : X d} (hz : ch C z = 1) :
    Function.Involutive (shear C z) := by
  intro x
  have he : mask C (shear C z x) = mask C x := by
    apply sinj
    rw [maskval,maskval,shear,ch_add,adj,hz]
    simp
  change add (shear C z x) (adjust z (mask C (shear C z x))) = x
  rw [he]
  ext i
  simp [shear,add]

def twist (C : Finset (Fin d)) (z : X d) (hz : ch C z = 1) : P d where
  toFun := shear C z
  invFun := shear C z
  left_inv := shear_sq hz
  right_inv := shear_sq hz

def Good (f : P d) := (∀ x y, f (add x y) = add (f x) (f y)) ∧
  (∀ x, ch univ (f x) = ch univ x)
lemma compose {f g : P d} (hf : Good f) (hg : Good g) : Good (f.trans g) :=
  ⟨fun x y => by simp only [Equiv.trans_apply,hf.1,hg.1],
    fun x => by simp only [Equiv.trans_apply,hg.2,hf.2]⟩

lemma twistgood {C : Finset (Fin d)} {z : X d} (hz : ch C z = 1)
    (he : ch univ z = 1) : Good (twist C z hz) := by
  constructor
  · intro x y
    have hm : mask C (add x y) = xor (mask C x) (mask C y) := by
      apply sinj;rw [sgn,maskval,maskval,maskval,ch_add]
    change shear C z (add x y) = add (shear C z x) (shear C z y)
    unfold shear
    rw [hm]
    ext i
    simp only [add,adjust]
    cases x i <;> cases y i <;> cases z i <;> cases mask C x <;> cases mask C y <;> rfl
  · intro x
    change ch univ (shear C z x) = _
    simp [shear,ch_add,adj,he]

lemma ch_ext {A B : Finset (Fin d)} (h : ∀ x, ch A x = ch B x) : A = B := by
  ext i
  have he := h (unit i)
  rw [ch_unit,ch_unit] at he
  split_ifs at he <;> simp_all <;> norm_num at *

def pool (d : ℕ) : Finset (P d) := by classical exact univ.filter Good
def bad (A B : Finset (Fin d)) : Finset (P d) := by
  classical exact (pool d).filter fun f => ∀ x, ch A x = ch B (f x)
lemma pool_mem (f : P d) : f ∈ pool d ↔ Good f := by classical simp [pool]
lemma bad_mem {A B : Finset (Fin d)} {f : P d} :
    f ∈ bad A B ↔ Good f ∧ ∀ x, ch A x = ch B (f x) := by
  classical simp [bad,pool]

abbrev S (d : ℕ) := Finset (Fin d)

lemma badbound {A B : S d} (ha : A.card < d) (hpos : 0 < A.card + B.card) :
    2^(d-2) * (bad A B).card ≤ (pool d).card := by
  classical
  by_cases hA : A = ∅
  · have hb : bad A B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      have he := (bad_mem.mp hf).2
      have h : A = B := by
        apply ch_ext
        intro y
        obtain ⟨x,rfl⟩ := f.surjective y
        rw [← he,hA]
        simp [ch]
      rw [← h,hA] at hpos
      simp at hpos
    simp [hb]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hA
  obtain ⟨j,hj⟩ := exists_mem_notMem_of_card_lt_card (show A.card < (univ : S d).card by simpa)
  have hij : i ≠ j := by rintro rfl; exact hj.2 hi
  let z := add (unit i) (unit j)
  have hz : ch univ z = 1 := by norm_num [z,ch_add,ch_unit]
  have hza : ch A z = -1 := by simp [z,ch_add,ch_unit,hi,hj.2]
  let I := (univ : S d) \ {i,j}
  have hi' : I.card = d-2 := by simp [I,card_sdiff_of_subset,hij]
  have hs (C : S d) (hC : C ∈ I.powerset) : ch C z = 1 := by
    have ht := mem_powerset.mp hC
    have h1 : i ∉ C := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
    have h2 : j ∉ C := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
    simp [z,ch_add,ch_unit,h1,h2]
  let g := fun C : S d => if h : C ∈ I.powerset then twist C z (hs C h) else Equiv.refl _
  have gp (C : S d) (hC : C ∈ I.powerset) : Good (g C) := by
    simp only [g,dite_eq_left hC];exact twistgood _ hz
  have twist_e (C : S d) (hC : C ∈ I.powerset) (x : X d) :
      ch A (g C x) = ch A x * ch C x := by
    simp only [g,dite_eq_left hC]
    change ch A (shear C z x) = _
    rw [shear,ch_add,adj,hza,← maskval C x]
    rfl
  have h : (I.powerset ×ˢ bad A B).card ≤ (pool d).card := by
    apply card_le_card_of_injOn (fun t => (g t.1).trans t.2)
    · rintro ⟨C,f⟩ h
      obtain ⟨hC,hf⟩ := mem_product.mp h
      exact (pool_mem _).mpr (compose (gp C hC) (bad_mem.mp hf).1)
    · rintro ⟨C,f⟩ h ⟨D,e⟩ h' he
      obtain ⟨hC,hf⟩ := mem_product.mp h
      obtain ⟨hD,he'⟩ := mem_product.mp h'
      change (g C).trans f = (g D).trans e at he
      have hc : C = D := by
        apply ch_ext
        intro x
        have hv := congrArg (fun h : P d => ch B (h x)) he
        simp only [Equiv.trans_apply,← (bad_mem.mp hf).2,← (bad_mem.mp he').2,
          twist_e C hC,twist_e D hD] at hv
        exact mul_left_cancel₀ (show ch A x ≠ 0 by
          intro h0; have := ch_sq A x; simp [h0] at this) hv
      subst D
      have hfe : f = e := by
        ext x
        obtain ⟨y,rfl⟩ := (g C).surjective x
        exact congrFun (DFunLike.congr_fun he y) _
      rw [hfe]
  simpa only [card_product,card_powerset,hi'] using h

def tests (d : ℕ) := (univ : Finset (S d × S d)).filter fun p =>
  0 < p.1.card+p.2.card ∧ p.1.card+p.2.card ≤ d/10

lemma volume (hd : 30 ≤ d) : (tests d).card < 2^(d-2) := by
  let F := fun A : S d => (1/4:ℝ)^A.card
  have hs : ∑ A : S d, F A = (5/4:ℝ)^d := by
    have h := prod_one_add (f:=fun _ : Fin d => (1/4:ℝ)) univ
    rw [show (univ : S d).powerset = univ by ext; simp] at h
    simpa only [F,prod_const,card_univ,Fintype.card_fin,show (1:ℝ)+1/4 = 5/4 by norm_num] using h.symm
  have hsum : ((tests d).card:ℝ) ≤ (4:ℝ)^(d/10)*((5/4)^d*(5/4)^d) := by
    rw [← hs, sum_mul_sum, ← sum_product' univ univ (fun A B => F A * F B)]
    rw [univ_product_univ,mul_sum]
    have hd' := sum_le_sum_of_subset_of_nonneg (subset_univ (tests d))
      (f:=fun p : S d × S d => (4:ℝ)^(d/10)*(F p.1*F p.2))
      (by intros; unfold F; positivity)
    refine le_trans ?_ hd'
    rw [show ((tests d).card:ℝ) = ∑ _ ∈ tests d, (1:ℝ) by simp]
    apply sum_le_sum
    intro p hp
    have hk := (mem_filter.mp hp).2.2
    unfold F
    rw [← pow_add,one_div_pow,← div_eq_mul_one_div]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hk)
  have hpow : (4:ℝ)^(d/10) ≤ (6/5:ℝ)^d := calc
    _ ≤ ((6/5:ℝ)^10)^(d/10) := by gcongr;norm_num
    _ ≤ _ := by rw [← pow_mul];exact pow_le_pow_right₀ (by norm_num) (by omega)
  have haux : (15/16:ℝ)^d < 1/4 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by norm_num)
  have hr : ((tests d).card:ℝ) < (2:ℝ)^(d-2) := by
    calc
      _ ≤ (6/5:ℝ)^d*((5/4)^d*(5/4)^d) := hsum.trans (by gcongr)
      _ = (15/16:ℝ)^d*2^d := by rw [← mul_pow,← mul_pow,← mul_pow];norm_num
      _ < (1/4:ℝ)*2^d := by gcongr
      _ = _ := by rw [pow_sub₀ _ (by norm_num) (by omega)]; ring
  exact_mod_cast hr

lemma existence (hd : 30 ≤ d) : ∃ f : P d, Good f ∧
    ∀ A B : S d, 0 < A.card+B.card → A.card+B.card ≤ d/10 →
      ∃ x, ch A x ≠ ch B (f x) := by
  classical
  have hid : Equiv.refl (X d) ∈ pool d := (pool_mem _).mpr ⟨fun _ _ => rfl,fun _ => rfl⟩
  let U := (tests d).biUnion fun p => bad p.1 p.2
  have hcard : U.card < (pool d).card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(d-2))
    calc
      _ ≤ 2^(d-2) * (∑ p ∈ tests d, (bad p.1 p.2).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _p ∈ tests d, (pool d).card := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have h := (mem_filter.mp hp).2
        exact badbound (by omega) h.1
      _ = (tests d).card*(pool d).card := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right (volume hd) (card_pos.mpr ⟨_,hid⟩)
  obtain ⟨f,hf,hf'⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨f,(pool_mem f).mp hf,?_⟩
  intro A B hp he
  by_contra! hall
  exact hf' (mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,hp,he⟩,
    bad_mem.mpr ⟨(pool_mem f).mp hf,hall⟩⟩)

lemma vanish {f : P d} (hf : Good f) (A B : S d) {t : X d} (ht : ch A t ≠ ch B (f t)) :
    ∑ x : X d, ch A x * ch B (f x) = 0 := by
  have hs : ch A t * ch B (f t) = -1 := by
    have h := ch_sq A t
    have h' := ch_sq B (f t)
    have hm : (ch A t - ch B (f t))*(ch A t + ch B (f t)) = 0 := by nlinarith
    have hl := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ht)
    nlinarith
  let F := fun x => ch A x * ch B (f x)
  have he (x : X d) : F (flip t x) = -F x := by
    change ch A (add t x)*ch B (f (add t x)) = _
    rw [hf.1,ch_add,ch_add,mul_mul_mul_comm,hs,neg_one_mul]
  have h := Equiv.sum_comp (flip t) F
  simp_rw [he, sum_neg_distrib] at h
  change ∑ x, F x = 0
  linarith

lemma expansion (A : S d) (u x : X d) :
    (∑ I ∈ A.powerset, ch I u * ch I x) =
    if ∀ i ∈ A, x i = u i then (2:ℝ)^A.card else 0 := by
  simp only [ch,← prod_mul_distrib,← prod_one_add]
  split_ifs with h
  · rw [← prod_const]
    refine prod_congr rfl (fun i hi => ?_)
    rw [h i hi]
    cases u i <;> norm_num [sign]
  · push Not at h
    obtain ⟨i,hi,hx⟩ := h
    apply prod_eq_zero hi
    cases he : x i <;> cases he' : u i <;> simp_all [sign]

def Flat (f : P d) : Prop :=
  ∀ A B : S d, A.card+B.card ≤ d/10 →
    ∀ u v : X d, (univ.filter fun x : X d =>
      (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, f x j = v j)).card =
      2^(d-(A.card+B.card))

lemma flat_of {f : P d} (hf : Good f)
    (ht : ∀ A B : S d, 0 < A.card+B.card → A.card+B.card ≤ d/10 →
      ∃ x, ch A x ≠ ch B (f x)) : Flat f := by
  classical
  intro A B hk u v
  let K := fun x : X d => (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, f x j = v j)
  let H := fun (t : S d × S d) (x : X d) => (ch t.1 u * ch t.1 x)*(ch t.2 v * ch t.2 (f x))
  let R := A.powerset ×ˢ B.powerset
  have h1 (x : X d) : (∑ t ∈ R, H t x) = if K x then (2:ℝ)^(A.card+B.card) else 0 := by
    unfold H R
    rw [sum_product]
    change (∑ I ∈ A.powerset, ∑ J ∈ B.powerset, (ch I u * ch I x) * (ch J v * ch J (f x))) = _
    rw [← sum_mul_sum,expansion,expansion,pow_add]
    unfold K
    by_cases e : ∀ i ∈ A, x i = u i
    · by_cases e' : ∀ i ∈ B, f x i = v i
      · rw [ite_eq_left e,ite_eq_left e',ite_eq_left ⟨e,e'⟩]
      · rw [ite_eq_right e',mul_zero,ite_eq_right (fun h => e' h.2)]
    · rw [ite_eq_right e,zero_mul,ite_eq_right (fun h => e h.1)]
  have h2 (t : S d × S d) (ht' : t ∈ R) :
      (∑ x : X d, H t x) = if t = (∅,∅) then (2:ℝ)^d else 0 := by
    obtain ⟨I,J⟩ := t
    by_cases he : (I,J) = ((∅,∅) : S d × S d)
    · simp only [Prod.mk.injEq] at he
      simp [he.1,he.2,H,ch,X]
    rw [ite_eq_right he]
    obtain ⟨hI,hJ⟩ := mem_product.mp ht'
    have hle := card_le_card (mem_powerset.mp hI)
    have hle' := card_le_card (mem_powerset.mp hJ)
    change I.card ≤ A.card at hle
    change J.card ≤ B.card at hle'
    have hpo : 0 < I.card+J.card := by
      by_contra! h
      exact he (Prod.ext (card_eq_zero.mp (by omega : I.card=0))
        (card_eq_zero.mp (by omega : J.card=0)))
    obtain ⟨x,hx⟩ := ht I J hpo (by omega)
    calc
      _ = ch I u * ch J v * ∑ y : X d, ch I y * ch J (f y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [vanish hf I J hx,mul_zero]
  have e : ((univ.filter K).card:ℝ)*2^(A.card+B.card) = 2^d := by
    calc
      _ = ∑ x : X d, ∑ t ∈ R, H t x := by
        simp_rw [h1]
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm,sum_congr rfl h2]
        simp [R]
  have hh : (univ.filter K).card * 2^(A.card+B.card) = 2^d := by exact_mod_cast e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^(A.card+B.card) by positivity)
  rw [← pow_add,Nat.sub_add_cancel (show A.card+B.card ≤ d by omega)]
  exact hh

lemma flatflip {f : P d} (hf : Flat f) (z : X d) : Flat (f.trans (flip z)) := by
  intro A B hk u v
  have h := hf A B hk u (add z v)
  convert h using 2
  refine filter_congr fun x _ => ?_
  simp only [Equiv.trans_apply]
  apply and_congr_right
  intro _
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  change xor (z j) (f x j) = v j ↔ f x j = xor (z j) (v j)
  cases z j <;> cases f x j <;> cases v j <;> decide

def parity (x : X d) := (univ.filter fun i => x i = true).card % 2

lemma chpar (x : X d) : ch univ x = (-1:ℝ)^(parity x) := by
  unfold ch sign parity
  rw [← prod_filter,prod_const]
  set k := (univ.filter fun i => x i = true).card
  calc
    _ = (-1:ℝ)^(k % 2 + 2*(k/2)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul];norm_num

lemma parEq (x y : X d) (he : ch univ x = ch univ y) : parity x = parity y := by
  rw [chpar,chpar] at he
  have hx : parity x < 2 := Nat.mod_lt _ (by decide)
  have hy : parity y < 2 := Nat.mod_lt _ (by decide)
  interval_cases parity x <;> interval_cases parity y <;> norm_num at *

end CubeMix
open CubeMix
theorem Conjectures.TriangleLogSaving.Mbt4 : (
open scoped Classical in
∃ d₀ : ℕ, 10 ≤ d₀ ∧ ∀ d ≥ d₀,
let par := fun x : Fin d → Bool => (Finset.univ.filter fun i => x i = true).card % 2
let flat := fun f : Equiv.Perm (Fin d → Bool) =>
 ∀ A B : Finset (Fin d), A.card+B.card ≤ d/10 →
 ∀ u v : Fin d → Bool,
 (Finset.univ.filter fun x : Fin d → Bool =>
  (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, f x j = v j)).card = 2^(d-(A.card+B.card))
∃ f g : Equiv.Perm (Fin d → Bool), flat f ∧ flat g ∧
 (∀ x, par (f x) = par x) ∧ (∀ x, par (g x) ≠ par x)
) := by
  refine ⟨30,by decide,?_⟩
  intro d hd par flat
  obtain ⟨f,hf,h⟩ := existence hd
  have hh := flat_of hf h
  let i : Fin d := ⟨0,by omega⟩
  refine ⟨f,f.trans (flip (unit i)),hh,flatflip hh _,fun x => parEq _ _ (hf.2 x),?_⟩
  intro x hx
  change parity (add (unit i) (f x)) = parity x at hx
  have he : ch univ (add (unit i) (f x)) = ch univ x := by rw [chpar,chpar,hx]
  rw [ch_add,ch_unit,hf.2,ite_eq_left (mem_univ _)] at he
  nlinarith [ch_sq univ x]

end

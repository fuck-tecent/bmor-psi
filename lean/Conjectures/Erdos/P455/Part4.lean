import Conjectures.Erdos.P455.Part3
/- Adapted for v4.36 from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
Superquadratic growth of sequences of primes with nondecreasing gaps,
H0W4RD-dev/erdos-455-proof at 2d9c4cfe3adc4c772cda22c89b4123e03001fd2a. -/

/-!
# A simultaneous sieve for many functions

Trim the chosen primes just above the required weight. Count one root
for each eligible function at each prime. Disjointness suffices to
add these contributions, even if more roots exist.
-/

namespace Bounty

open Finset Bounty.Cycle SieveCRT Brun
namespace Sieve

noncomputable section
open Classical

variable {A : Lists} {F : Finset ℕ} {X : Finset ℕ} {Z n R h : ℕ}

theorem trim (A : Lists) (hf : primes F) (hl : (R:ℝ) ≤ mass A F) :
    ∃ G ⊆ F, (R:ℝ) ≤ mass A G ∧ mass A G ≤ R+1 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hl,by simp [mass];positivity⟩
  | @insert p F hp ih =>
    by_cases h : (R:ℝ) ≤ mass A F
    · obtain ⟨G,hG,h₁,h₂⟩ := ih (fun _ h' => hf _ (mem_insert_of_mem h')) h
      exact ⟨G,hG.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert p F,Subset.rfl,hl,?_⟩
      rw [show mass A (insert p F) = rate A p + mass A F from sum_insert hp]
      linarith [rate_le A (hf p (mem_insert_self _ _))]

theorem transfer (A : Lists) (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    (hn : 2^R*(1+Z*Z)^h ≤ n)
    (hl : (R:ℝ) ≤ mass A F) (hu : 8*(R+1) ≤ h)
    (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, avoid A F t) :
    2^R*#X ≤ 3*n := by
  obtain ⟨G,hg,h₁,h₂⟩ := trim A hf hl
  have hf' : primes G := fun _ hp => hf _ (hg hp)
  have hz' : ∀ p ∈ G, p ≤ Z := fun _ hp => hz _ (hg hp)
  have hcard : #G ≤ Z := by
    have hh : G ⊆ Icc 1 Z := fun p hp => mem_Icc.mpr ⟨(hf' _ hp).pos,hz' p hp⟩
    exact (card_le_card hh).trans (by simp)
  have hu' : 8*mass A G ≤ h := by
    have hu'' : (8:ℝ)*(R+1) ≤ h := by exact_mod_cast hu
    linarith
  have hh := no_hits A n hf' hz' h₁ hu' hx (fun t ht p hp => ha t ht p (hg hp))
  have hs : 2^R*(1+Z*#G)^h ≤ n := by
    refine le_trans ?_ hn
    gcongr
  omega

def total (F : Finset ℕ) := ∑ p ∈ F, (p:ℝ)⁻¹

theorem weighted {T : Finset ℕ} {M : ℕ} (Q : ℕ → ℕ → Prop)
    (hs : ∀ p ∈ F, #{a ∈ T | Q a p} ≤ #(A p))
    (hw : ∀ a ∈ T, (M:ℝ) ≤ total {p ∈ F | Q a p}) :
    (↑(#T*M):ℝ) ≤ mass A F := by
  have ht := sum_le_sum hw
  simp only [total,sum_filter,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  rw [Nat.cast_mul]
  refine ht.trans (sum_le_sum fun p hp => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,rate,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs p hp)) (by positivity)

def classes (f : ℕ → ℕ → ℤ) (T : Finset ℕ) : Lists := fun p =>
  ((range p).filter (fun t => ∃ a ∈ T, (f a t:ZMod p) = 0)).image Nat.cast

theorem no_class {t p : ℕ} {f : ℕ → ℕ → ℤ} {T : Finset ℕ}
    (hf : ∀ a ∈ T, ∀ u v : ℕ, (u:ZMod p) = v →
      (f a u:ZMod p) = f a v)
    (ht : ∀ a ∈ T, (f a t:ZMod p) ≠ 0) : (t:ZMod p) ∉ classes f T p := by
  intro h
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  obtain ⟨a,ha,he'⟩ := (mem_filter.mp hu).2
  exact ht _ ha ((hf _ ha u t he).symm.trans he')

theorem many_classes {f : ℕ → ℕ → ℤ} {T U : Finset ℕ} {p : ℕ}
    (hu : U ⊆ T)
    (he : ∀ a ∈ U, ∃ t < p, (f a t:ZMod p) = 0)
    (hd : ∀ a ∈ U, ∀ b ∈ U, ∀ t : ℕ, (f a t:ZMod p) = 0 →
      (f b t:ZMod p) = 0 → a = b) : #U ≤ #(classes f T p) := by
  choose! t ht hroot using he
  apply card_le_card_of_injOn (fun a => (t a:ZMod p))
  · intro a ha
    exact mem_image.mpr ⟨t a,mem_filter.mpr ⟨mem_range.mpr (ht _ ha),a,hu ha,hroot _ ha⟩,rfl⟩
  · intro a ha b hb hab
    have heq := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hab).eq_of_lt_of_lt (ht _ ha) (ht _ hb)
    exact hd _ ha _ hb (t a) (hroot _ ha) (by rw [heq];exact hroot _ hb)

theorem sift_many {f : ℕ → ℕ → ℤ} {T : Finset ℕ} {M : ℕ} (Q : ℕ → ℕ → Prop)
    (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    (hn : 2^(#T*M)*(1+Z*Z)^h ≤ n) (hu : 8*(#T*M+1) ≤ h)
    (hw : ∀ a ∈ T, (M:ℝ) ≤ total {p ∈ F | Q a p})
    (he : ∀ p ∈ F, ∀ a ∈ T, Q a p → ∃ t < p, (f a t:ZMod p) = 0)
    (hd : ∀ p ∈ F, ∀ a ∈ T, ∀ b ∈ T, ∀ t : ℕ, (f a t:ZMod p) = 0 →
      (f b t:ZMod p) = 0 → a = b)
    (hc : ∀ p ∈ F, ∀ a ∈ T, ∀ u v : ℕ, (u:ZMod p) = v → (f a u:ZMod p) = f a v)
    (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, ∀ p ∈ F, ∀ a ∈ T, (f a t:ZMod p) ≠ 0) :
    2^(#T*M)*#X ≤ 3*n := by
  apply transfer (classes f T) hf hz hn (weighted Q _ hw) hu hx
    (fun t ht p hp => no_class (hc p hp) (ha t ht p hp))
  intro p hp
  apply many_classes (filter_subset _ _)
  · intro a h
    exact he p hp a (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro a h₁ b h₂
    exact hd p hp a (mem_filter.mp h₁).1 b (mem_filter.mp h₂).1

end

end Sieve
end Bounty

/-!
# Sifting linked quadratic values

The resultants separate distinct linear coefficients unless the
discriminant is a square. In this exception primality forces one of
two linear factors into a short interval.
-/

namespace Bounty

open Finset Bounty.Cycle Sieve
namespace Quadratics

noncomputable section
open Classical

structure Family where
  A : ℤ
  B : ℕ → ℤ
  C : ℕ → ℤ

def value (f : Family) (i t : ℕ) :=
  f.A*(t:ℤ)^2 + f.B i*t + f.C i

def disc (f : Family) (i : ℕ) :=
  (f.B i)^2 - 4*f.A*f.C i

def resultant (f : Family) (i j : ℕ) :=
  f.A*(f.C i-f.C j)^2 - f.B i*(f.B i-f.B j)*(f.C i-f.C j) + f.C i*(f.B i-f.B j)^2

def split (f : Family) (i p : ℕ) := IsSquare (disc f i : ZMod p)

variable {f : Family} {i j t p u : ℕ} {T : Finset ℕ}

theorem congruent (h : (t:ZMod p) = u) :
    (value f i t:ZMod p) = value f i u := by
  simp only [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]

theorem resultant_ne (hs : ¬ IsSquare (disc f i)) (hb : f.B i ≠ f.B j) :
    resultant f i j ≠ 0 := by
  intro h
  have he : disc f i * (f.B i - f.B j)^2 =
      (f.B i * (f.B i-f.B j) - 2*f.A*(f.C i-f.C j))^2 := by
    unfold disc
    unfold resultant at h
    linear_combination -4*f.A*h
  apply hs
  rw [← Rat.isSquare_intCast_iff,isSquare_iff_exists_sq]
  let b := f.B i - f.B j
  let c := f.B i * (f.B i-f.B j) - 2*f.A*(f.C i-f.C j)
  have hn : (b:ℚ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hb)
  refine ⟨(c:ℚ)/b,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 hn)]
  exact_mod_cast he

theorem common (h₁ : (value f i t : ZMod p) = 0) (h₂ : (value f j t : ZMod p) = 0) :
    (resultant f i j : ZMod p) = 0 := by
  simp only [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h₁ h₂
  unfold resultant
  push_cast
  have he : (f.C i:ZMod p) - f.C j = -((f.B i:ZMod p)-f.B j) * t := by
    linear_combination h₁ - h₂
  rw [he]
  linear_combination ((f.B i:ZMod p)-f.B j)^2*h₁

theorem root (hp : p.Prime) (ha : ((2*f.A:ℤ):ZMod p) ≠ 0) (hs : split f i p) :
    ∃ t < p, (value f i t : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,h⟩ := hs
  let r : ZMod p := (s-f.B i)/((2*f.A:ℤ):ZMod p)
  refine ⟨r.val,r.val_lt,?_⟩
  have he : ((2*f.A:ℤ):ZMod p)*r + f.B i = s := by
    rw [show r = _ from rfl,mul_div_cancel₀ _ ha,sub_add_cancel]
  have hv : (((2*f.A:ℤ):ZMod p)*r + f.B i)^2 - (disc f i:ZMod p) = 0 := by
    rw [he,h,sq,sub_self]
  have h₁ : (2:ZMod p) * f.A ≠ 0 := by simpa using ha
  have h₂ : (2:ZMod p) ≠ 0 := left_ne_zero_of_mul h₁
  apply mul_left_cancel₀ (mul_ne_zero h₂ h₁)
  unfold value
  unfold disc at hv
  push_cast at hv ⊢
  rw [ZMod.natCast_zmod_val,mul_zero]
  linear_combination hv

def ban (f : Family) (D : ℕ) (T : Finset ℕ) :=
  2*f.A*(D:ℤ) * ∏ i ∈ T, ∏ j ∈ T, if i = j then 1 else resultant f i j

def Realizes (f : Family) (D Z : ℕ) (T X : Finset ℕ) :=
  ∀ t ∈ X, ∀ i ∈ T, ∃ q : ℕ, q.Prime ∧ Z < q ∧ value f i t = D*(q:ℤ)

variable {D Z : ℕ} {F X : Finset ℕ}

theorem ban_ne (ha : f.A ≠ 0) (hd : 0 < D)
    (hs : ∀ i ∈ T, ¬ IsSquare (disc f i)) (hb : Set.InjOn f.B ↑T) :
    ban f D T ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) (by exact_mod_cast hd.ne'))
  apply prod_ne_zero_iff.mpr
  intro i hi
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  split
  · exact one_ne_zero
  · next h => exact resultant_ne (hs i hi) (fun he => h (hb hi hj he))

theorem ban_info (hp : p.Prime) (hb : (ban f D T : ZMod p) ≠ 0) :
    ((2*f.A:ℤ):ZMod p) ≠ 0 ∧ (D:ZMod p) ≠ 0 ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (resultant f i j : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ban,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at hb
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hb),
    right_ne_zero_of_mul (left_ne_zero_of_mul hb),?_⟩
  have hv := right_ne_zero_of_mul hb
  simp only [Int.cast_prod,prod_ne_zero_iff] at hv
  intro i hi j hj he
  simpa only [ite_eq_right he] using hv i hi j hj

theorem avoids (hr : Realizes f D Z T X) (hp : p.Prime) (hz : p ≤ Z)
    (hb : (ban f D T:ZMod p) ≠ 0) (ht : t ∈ X) (hi : i ∈ T) :
    (value f i t : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hh,hv⟩ := hr t ht i hi
  rw [hv,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  apply mul_ne_zero (ban_info hp hb).2.1
  intro he
  have hd : p ∣ q := Nat.modEq_zero_iff_dvd.mp
    ((ZMod.natCast_eq_natCast_iff q 0 p).mp (by simpa using he))
  exact (show p ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

theorem sift_family {M n h : ℕ} (hr : Realizes f D Z T X)
    (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z) (hb : ∀ p ∈ F, (ban f D T:ZMod p) ≠ 0)
    (hw : ∀ i ∈ T, (M:ℝ) ≤ total {p ∈ F | split f i p})
    (hn : 2^(#T*M)*(1+Z*Z)^h ≤ n) (hu : 8*(#T*M+1) ≤ h)
    (hx : ∀ t ∈ X, t < n) :
    2^(#T*M)*#X ≤ 3*n := by
  refine sift_many (f := value f) (split f) hf hz hn hu hw ?_ ?_
    (fun _ _ _ _ _ _ he => congruent he) hx
    (fun _ ht p hp _ hi => avoids hr (hf p hp) (hz p hp) (hb p hp) ht hi)
  · exact fun p hp _ _ hs => root (hf p hp) (ban_info (hf p hp) (hb p hp)).1 hs
  · intro p hp i hi j hj t h₁ h₂
    by_contra he
    exact (ban_info (hf p hp) (hb p hp)).2.2 i hi j hj he (common h₁ h₂)

theorem small_factor {q : ℕ} {u v W : ℤ} (hq : q.Prime) (hw : W ≠ 0)
    (he : u*v = W*q) : u.natAbs ≤ W.natAbs ∨ v.natAbs ≤ W.natAbs := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have hd : (q:ℤ) ∣ u*v := he.symm ▸ dvd_mul_left _ _
  have hsmall (x y : ℤ) (hxy : x*y = W*q) (hy : (q:ℤ) ∣ y) : x.natAbs ≤ W.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hw)
    apply Int.natAbs_dvd_natAbs.mpr
    obtain ⟨a,rfl⟩ := hy
    refine ⟨a, mul_right_cancel₀ hp.ne_zero ?_⟩
    rw [← hxy]
    ring
  rcases hp.dvd_or_dvd hd with hu|hv
  · exact Or.inr (hsmall v u ((mul_comm _ _).trans he) hu)
  · exact Or.inl (hsmall u v he hv)

theorem linear_small {X : Finset ℕ} {A B : ℤ} {R : ℕ} (ha : A ≠ 0)
    (h : ∀ t ∈ X, (A*t+B).natAbs ≤ R) : #X ≤ 2*R+1 := by
  have he : #(Icc (-(R:ℤ)) R) = 2*R+1 := by rw [Int.card_Icc];omega
  rw [← he]
  apply card_le_card_of_injOn (fun t : ℕ => A*t+B)
  · intro t ht
    have hh := h t ht
    exact mem_Icc.mpr (by dsimp;omega)
  · intro a _ b _ he'
    exact Nat.cast_injective (mul_left_cancel₀ ha (add_right_cancel he'))

theorem reducible (hr : Realizes f D Z T X) (ha : f.A ≠ 0) (hd : 0 < D)
    (hi : i ∈ T) (hs : IsSquare (disc f i)) : #X ≤ 16*f.A.natAbs*D+2 := by
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
  let W := 4*f.A*D
  let L := fun t : ℕ => 2*f.A*(t:ℤ)+f.B i
  have hw : W ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) (by exact_mod_cast hd.ne')
  have hf (t : ℕ) (ht : t ∈ X) :
      (L t-s).natAbs ≤ W.natAbs ∨ (L t+s).natAbs ≤ W.natAbs := by
    obtain ⟨q,hq,_,he⟩ := hr t ht i hi
    apply small_factor hq hw
    unfold L W
    unfold disc at hs
    unfold value at he
    linear_combination hs + 4*f.A*he
  have ha' : 2*f.A ≠ 0 := mul_ne_zero (by decide) ha
  let P := fun t => (L t-s).natAbs ≤ W.natAbs
  have h₁ : #(X.filter P) ≤ 2*W.natAbs+1 := by
    apply linear_small (B := f.B i-s) ha'
    intro t ht
    rw [← add_sub_assoc]
    exact (mem_filter.mp ht).2
  have h₂ : #{t ∈ X | ¬P t} ≤ 2*W.natAbs+1 := by
    apply linear_small (B := f.B i+s) ha'
    intro t ht
    rw [← add_assoc]
    exact (hf t (mem_filter.mp ht).1).resolve_left (mem_filter.mp ht).2
  rw [← card_filter_add_card_filter_not P]
  have he : W.natAbs = 4*f.A.natAbs*D := by
    simp [W,Int.natAbs_mul]
  linarith only [h₁,h₂,he]

structure Box (f : Family) (D : ℕ) (T : Finset ℕ) (b : ℕ) : Prop where
  large : 1 ≤ b
  scale : D ≤ 2^b
  lead : f.A.natAbs ≤ 2^b
  mid : ∀ i ∈ T, (f.B i).natAbs ≤ 2^b
  small : ∀ i ∈ T, (f.C i).natAbs ≤ 2^b

variable {b : ℕ}

theorem disc_bound (h : Box f D T b) (hi : i ∈ T) : (disc f i).natAbs ≤ 2^(5*b) := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.pow_le_pow_left (h.mid _ hi) 2)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.lead) (h.small _ hi))).trans ?_
  change (2^b)^2+4*2^b*2^b ≤ _
  calc
    _ ≤ 2^3*(2^b)^2 := by nlinarith
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := h.large;omega)

theorem resultant_bound (h : Box f D T b) (hi : i ∈ T) (hj : j ∈ T) :
    (resultant f i j).natAbs ≤ 2^(7*b) := by
  have hB := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h.mid _ hi) (h.mid _ hj))
  have hC := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h.small _ hi) (h.small _ hj))
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul h.lead (Nat.pow_le_pow_left hC _))
    (Nat.mul_le_mul (Nat.mul_le_mul (h.mid _ hi) hB) hC))
    (Nat.mul_le_mul (h.small _ hi) (Nat.pow_le_pow_left hB _))).trans ?_
  calc
    _ ≤ 2^4*(2^b)^3 := by linarith [Nat.zero_le ((2^b)^3)]
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := h.large;omega)

theorem ban_bound (h : Box f D T b) :
    (ban f D T).natAbs ≤ 2^(3*b+7*b*#T*#T) := by
  have hh : (2*f.A*(D:ℤ)).natAbs ≤ 2^(3*b) := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    have hp : (2:ℤ).natAbs ≤ 2^b :=
      Nat.le_self_pow (by have := h.large;omega) _
    refine (Nat.mul_le_mul (Nat.mul_le_mul hp h.lead) h.scale).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [ban,Int.natAbs_mul,pow_add]
  refine Nat.mul_le_mul hh ?_
  rw [← Int.natAbsHom_apply,map_prod,pow_mul]
  apply prod_le_pow_card
  intro i hi
  rw [map_prod,pow_mul]
  apply prod_le_pow_card
  intro j hj
  split
  · rw [map_one]
    exact Nat.one_le_pow _ _ (by decide)
  · exact resultant_bound h hi hj

end

end Quadratics
end Bounty

/-!
# Parameters for the finite sieve

SplitMass is a uniform lower bound on the harmonic mass of splitting
primes after removal of the divisors of any given nonzero integer.
Both the discriminant and the integer may be much larger than the
sifting limit.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction Quadratics
namespace SieveSizes

noncomputable section
open Classical

def small (a : ℕ) := a/2048
def ceiling (a : ℕ) := 2^(2^(5*small a))
def length (a : ℕ) := 2^(a-a/64)
def order (a : ℕ) := 2^(a-a/128)
def hop (a : ℕ) := 8*amp a
def chunk (a H : ℕ) := 2^(length a*(H+20))
def bits (a K : ℕ) := 2^((K+10)*a)

def usable (a : ℕ) (B : ℤ) := {p ∈ Nat.primesLE (ceiling a) | (B:ZMod p) ≠ 0}
def splitters (a : ℕ) (B Δ : ℤ) := {p ∈ usable a B | IsSquare (Δ:ZMod p)}
def Abundant (a M K : ℕ) :=
  ∀ B Δ : ℤ, B ≠ 0 → Δ ≠ 0 → B.natAbs ≤ 2^(2^(K*a)) → Δ.natAbs ≤ 2^(2^(K*a)) →
    (M:ℝ) ≤ Sieve.total (splitters a B Δ)
def SplitMass := ∀ M K : ℕ, ∀ᶠ a in atTop, Abundant a M K

variable {a H K : ℕ}

theorem dominates (ha : 1000000 ≤ a) : 2000*a ≤ 2^(small a) := by
  unfold small
  have := Scales.j_dom (by omega : 60 ≤ a/2048)
  omega

theorem long (ha : 1000000 ≤ a) : 2000*a ≤ length a := by
  refine (dominates ha).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold small
  omega

theorem room (ha : 1000000 ≤ a) (hh : H ≤ a) :
    8*(length a*(H+20)+1) ≤ order a := by
  have hl : 0 < length a := by unfold length; positivity
  have h₁ : 8*(H+20)+8 ≤ 2^(small a) := by have := dominates ha;omega
  refine le_trans ?_ ((Nat.mul_le_mul_left (length a) h₁).trans ?_)
  · nlinarith
  · rw [length,← pow_add,order]
    exact Nat.pow_le_pow_right (by decide) (by unfold small;omega)

theorem spare (ha : 1000000 ≤ a) : 8*order a*2^(5*small a) ≤ 2^a := by
  rw [show (8:ℕ) = 2^3 by decide,order,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold small;omega)

theorem chunk_pos (a H : ℕ) : 0 < chunk a H := by unfold chunk; positivity

theorem volume (ha : 1000000 ≤ a) (hh : H ≤ a) :
    chunk a H * (1+ceiling a*ceiling a)^order a ≤ width a := by
  let b := 2^(5*small a)
  have h : 1+ceiling a*ceiling a ≤ 2^(3*b) := by
    have ht : 1 ≤ 2^(2*b) := Nat.one_le_pow _ _ (by decide)
    have hb : 0 < b := by unfold b;positivity
    change 1+2^b*2^b ≤ _
    rw [← pow_add,← two_mul]
    refine le_trans (by omega : 1+2^(2*b) ≤ 2^(2*b)*2^1) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans ?_
  rw [chunk,← pow_mul,← pow_add,width]
  apply Nat.pow_le_pow_right (by decide)
  have hr := room ha hh
  have hs : 8*order a*b ≤ 2^a := spare ha
  have hb : 0 < b := by unfold b;positivity
  nlinarith

theorem lots (ha : 1000000 ≤ a) (hh : H ≤ a) : (chunk a H)^16 ≤ width a := by
  rw [chunk,← pow_mul,width]
  apply Nat.pow_le_pow_right (by decide)
  have hr := room ha hh
  have hs := spare ha
  have hb : 0 < 2^(5*small a) := by positivity
  nlinarith

theorem compression (ha : 1000000 ≤ a) : hop a + 1 ≤ 2^(length a) := by
  have hx : 2^(a-a/32)*2^1 ≤ length a := by
    rw [← pow_add,length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl := long ha
  have hp : 0 < amp a := by unfold amp;positivity
  refine le_trans (by unfold hop;omega : hop a+1 ≤ 2^4*amp a) ?_
  rw [amp,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem count (ha : 1000000 ≤ a) (hh : H ≤ a) :
    16*amp a*((hop a+1)*((H*(hop a)^2+1)*2^((H+1)*length a))) ≤ chunk a H := by
  have hc := compression ha
  have hl := long ha
  have hg : H+1 ≤ 2^(length a) :=
    le_trans (by omega : H+1 ≤ length a) Nat.lt_two_pow_self.le
  have hs : H*(hop a)^2+1 ≤ 2^(length a*3) := by
    have hp : 0 < hop a := by unfold hop amp;positivity
    calc
      _ ≤ (H+1)*(hop a)^2 := by nlinarith
      _ ≤ _ := by
        rw [pow_mul,pow_succ' _ 2]
        exact Nat.mul_le_mul hg (Nat.pow_le_pow_left (by omega) _)
  have hu : amp a ≤ 2^(length a) := by unfold hop at hc;omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2^4)) hu)
    (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hs))).trans ?_
  simp only [← pow_add,chunk]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem hop_le (ha : 1000000 ≤ a) : hop a ≤ chunk a H := by
  refine le_trans (Nat.le_of_succ_le (compression ha)) ?_
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem chunk_le (ha : 1000000 ≤ a) (hh : H ≤ a) : chunk a H ≤ width a :=
  (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans (lots ha hh)

theorem ceiling_lt (ha : 1000000 ≤ a) : ceiling a < width a :=
  Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by decide) (by unfold small;omega))

theorem length_le (a : ℕ) : length a ≤ width a :=
  Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)

theorem h_le (ha : 1000000 ≤ a) (hh : H ≤ a) : H ≤ chunk a H := by
  have hl := long ha
  exact le_trans (by omega : H ≤ length a)
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < H+20)).trans Nat.lt_two_pow_self.le)

theorem run_le (ha : 1000000 ≤ a) (hk : K ≤ a) :
    2*Scales.Y (env a K) ≤ chunk a H := by
  have he := envelope (by omega : 1200 ≤ a) hk
  have hl : 2^(a-a/16) ≤ length a := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := long ha
  rw [Scales.Y,← pow_succ',chunk]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 100 * env a K + 1 ≤ length a) (Nat.le_mul_of_pos_right _ (by omega))

theorem bit_fit (ha : 1000000 ≤ a) :
    3*bits a K + 7*bits a K*length a*length a ≤ 2^((K+13)*a) ∧
    5*bits a K ≤ 2^((K+13)*a) := by
  have hl : length a ≤ 2^a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hlo : 1 ≤ length a := Nat.one_le_pow _ _ (by decide)
  have hx : 10*bits a K*length a*length a ≤ 2^((K+13)*a) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (by norm_num : 10 ≤ 2^4)) hl) hl).trans ?_
    rw [bits,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hb : bits a K ≤ bits a K * length a * length a :=
    (Nat.le_mul_of_pos_right _ hlo).trans (Nat.le_mul_of_pos_right _ hlo)
  constructor <;> linarith

theorem squared {A D x : ℕ} (ha : 1000000 ≤ a) (hh : H ≤ a)
    (hA : A ≤ (chunk a H)^3) (hD : D ≤ (chunk a H)^3) (hx : x ≤ 16*A*D+2) :
    chunk a H * x ≤ 3*width a := by
  let m := chunk a H
  have hp : 2 ≤ m := Nat.le_self_pow
    (by have := long ha;exact (Nat.mul_pos (by omega) (by omega)).ne') _
  have ht : 18 ≤ m^5 :=
    (by decide : 18 ≤ 2^5).trans (Nat.pow_le_pow_left hp _)
  have hl : x ≤ m^11 := by
    calc
      _ ≤ 16*m^3*m^3+2 := hx.trans
        (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hD) 2)
      _ ≤ 18*m^6 := by linarith [Nat.one_le_pow 6 m (by omega)]
      _ ≤ m^5*m^6 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  change m * m^11 ≤ _
  rw [← pow_succ']
  exact ((Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 11+1 ≤ 16)).trans
    (lots ha hh)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem apply_sieve {f : Family} {D : ℕ} {X : Finset ℕ}
    (ha : 1000000 ≤ a) (hh : H ≤ a) (hs : Abundant a (H+20) (K+13))
    (hr : Realizes f D (ceiling a) (range (length a)) X)
    (hi : Set.InjOn f.B ↑(range (length a))) (hd : 0 < D) (hn : f.A ≠ 0)
    (hD : D ≤ (chunk a H)^3) (hA : f.A.natAbs ≤ (chunk a H)^3)
    (hb : Box f D (range (length a)) (bits a K)) (hx : ∀ t ∈ X, t < width a) :
    chunk a H * #X ≤ 3*width a := by
  let T := range (length a)
  by_cases he : ∀ i ∈ T, ¬ IsSquare (disc f i)
  · let B := ban f D T
    have hne : B ≠ 0 := ban_ne hn hd he hi
    have hbit := bit_fit (K := K) ha
    have hm : B.natAbs ≤ 2^(2^((K+13)*a)) := by
      exact (ban_bound hb).trans (Nat.pow_le_pow_right (by decide)
        (by rw [card_range]; exact hbit.1))
    have hw (i : ℕ) (h : i ∈ T) :
        ((H+20:ℕ):ℝ) ≤ Sieve.total {p ∈ usable a B | Quadratics.split f i p} :=
      hs B (disc f i) hne (fun ez => he i h (by rw [ez];exact IsSquare.zero)) hm
        ((disc_bound hb h).trans (Nat.pow_le_pow_right (by decide) hbit.2))
    have hl : 2^(#T*(H+20))*(1+ceiling a*ceiling a)^order a ≤ width a := by
      rw [show #T = length a from card_range _]
      exact volume ha hh
    have hu : 8*(#T*(H+20)+1) ≤ order a := by
      rw [show #T = length a from card_range _]
      exact room ha hh
    have hp (p : ℕ) (h : p ∈ usable a B) := Nat.mem_primesLE.mp (mem_filter.mp h).1
    have h := sift_family hr (F := usable a B) (fun _ h => (hp _ h).2)
      (fun _ h => (hp _ h).1) (fun _ h => (mem_filter.mp h).2) hw hl hu hx
    simpa only [card_range,chunk] using h
  · push Not at he
    obtain ⟨i,hi',hs'⟩ := he
    exact squared ha hh hA hD (reducible hr hn hd hi' hs')

end

end SieveSizes
end Bounty

/-!
# Recording short patterns of differences

A monotone list of nonnegative slopes can be encoded by a subset:
add each position to the corresponding slope. Two applications of a
spacing argument reduce concentration on a quadratic to hits with the
same local data and two close anchors.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction ConvexPrimes Paths SieveSizes
namespace Records

noncomputable section
open Classical

variable {q : ℕ → ℕ} {W s a H K t i u r : ℕ} {X : Finset ℕ}

def near (X : Finset ℕ) (s t : ℕ) := ∃ d : ℕ, 0 < d ∧ d ≤ s ∧ t+d ∈ X

theorem spacing (hw : ∀ t ∈ X, t < W) (hs : ∀ t ∈ X, ¬ near X s t) :
    s * #X ≤ W+s := by
  have he : s * #X = #(range s ×ˢ X) := by rw [card_product,card_range]
  rw [he,← card_range (W+s)]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1+x.2)
  · rintro ⟨c,t⟩ h
    have hc := mem_range.mp (mem_product.mp h).1
    have ht := hw t (mem_product.mp h).2
    apply mem_range.mpr
    dsimp at *
    omega
  · rintro ⟨c,t⟩ h ⟨b,u⟩ g e
    obtain ⟨hc,ht⟩ := mem_product.mp h
    obtain ⟨hb,hu⟩ := mem_product.mp g
    rw [mem_range] at hb hc
    dsimp at *
    rcases lt_trichotomy t u with h'|h'|h'
    · exact (hs t ht ⟨u-t,by omega,by omega,by rwa [Nat.add_sub_of_le h'.le]⟩).elim
    · congr 1
      omega
    · exact (hs u hu ⟨t-u,by omega,by omega,by rwa [Nat.add_sub_of_le h'.le]⟩).elim

def code (q : ℕ → ℕ) (i j : ℕ) := j + Slope q i j

def word (q : ℕ → ℕ) (i a : ℕ) := (range (SieveSizes.length a)).image (code q i)

theorem code_strict (h : Valid q) (i : ℕ) : StrictMono (code q i) := by
  intro x y he
  have hx := h.gap_mono (Nat.add_le_add_left he.le i)
  unfold code Slope
  omega

theorem word_mem (w : Piece q i a H K X) (ht : t ∈ X) :
    word q (i+t) a ∈ (range ((H+1)*SieveSizes.length a)).powerset := by
  apply mem_powerset.mpr
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hh := mem_range.mp hj
  have hl := w.slow t ht j (hh.le.trans (SieveSizes.length_le _))
  have hu := Nat.mul_le_mul_left H hh.le
  rw [mem_range,code]
  nlinarith

theorem decode {j : ℕ} (h : Valid q) (he : word q t a = word q u a)
    (hj : j < SieveSizes.length a) : Slope q t j = Slope q u j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hf : code q t j ∈ word q u a := by
      rw [← he]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    have hg : code q u j ∈ word q t a := by
      rw [he]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    obtain ⟨x,hx,ex⟩ := mem_image.mp hf
    obtain ⟨y,hy,ey⟩ := mem_image.mp hg
    have h₁ : j ≤ x := by
      by_contra! hl
      have hs := ih x hl (mem_range.mp hx)
      have hlt := code_strict h t hl
      unfold code at ex hlt
      omega
    have h₂ : j ≤ y := by
      by_contra! hl
      have hs := ih y hl (mem_range.mp hy)
      have hlt := code_strict h u hl
      unfold code at ey hlt
      omega
    have eq := le_antisymm (((code_strict h t).monotone h₂).trans ey.le)
      (((code_strict h u).monotone h₁).trans ex.le)
    exact Nat.add_left_cancel eq

theorem decode_height {j : ℕ} (h : Valid q) (he : word q t a = word q u a)
    (hj : j ≤ SieveSizes.length a) : Height q t j = Height q u j := by
  induction j with
  | zero => simp [Height]
  | succ j ih =>
    rw [height_add h,height_add h,ih (by omega),decode h he (by omega)]
    have hz (v : ℕ) : Height q v 1 = 0 := by simp [Height,h.step v]
    rw [hz,hz]

def quad (A B C : ℚ) (t : ℕ) : ℚ := A*t^2+B*t+C

theorem get_quad (h : Valid q) (P : Polynomial ℚ) (hd : P.natDegree ≤ 2)
    (hg : ∀ t ∈ X, Polys.graph P (fun t => (Height q i t:ℤ)) t) :
    ∃ A B C : ℚ, ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t := by
  refine ⟨P.coeff 2, P.coeff 1 + gap q i, P.coeff 0 + q i, ?_⟩
  intro t ht
  have he := hg t ht
  unfold Polys.graph at he
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 from Nat.lt_succ_of_le hd)] at he
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,Int.cast_natCast] at he
  rw [height_formula h,quad]
  push_cast
  linear_combination -he

abbrev Entry := ℕ × ℕ × Finset ℕ

def records (a H : ℕ) : Finset Entry :=
  range (hop a+1) ×ˢ range (H*(hop a)^2+1) ×ˢ (range ((H+1)*SieveSizes.length a)).powerset

def tracks (q : ℕ → ℕ) (i a : ℕ) (X : Finset ℕ) (t : ℕ) (v : Entry) :=
  0 < v.1 ∧ t+v.1 ∈ X ∧ Height q (i+t) v.1 = v.2.1 ∧ word q (i+t) a = v.2.2

theorem data (h : Valid q) (w : Piece q i a H K X) (ht : t ∈ X)
    (hn : near X (hop a) t) : ∃ v ∈ records a H, tracks q i a X t v := by
  obtain ⟨d,hd,hb,he⟩ := hn
  refine ⟨(d, Height q (i+t) d, word q (i+t) a),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),word_mem w ht⟩⟩,
    hd,he,rfl,rfl⟩
  have h₁ := w.inside (t+d) he
  exact (height_le h _ _).trans ((Nat.mul_le_mul hb ((w.slow _ ht d (by omega)).trans
    (Nat.mul_le_mul_left H hb))).trans (by ring_nf;exact le_rfl))

/-- A common step and height, matching future heights, and two close anchors. -/
structure Links (q : ℕ → ℕ) (i a H : ℕ) (X : Finset ℕ)
    (s r u d : ℕ) (A B C : ℚ) : Prop where
  pos : 0 < s
  step : s ≤ hop a
  rise : r ≤ H*(hop a)^2
  start : u ∈ X
  next : u+d ∈ X
  diff : 0 < d
  short : d ≤ chunk a H
  point : ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t
  forward : ∀ t ∈ X, (q (i+(t+s)):ℚ) = quad A B C (t+s)
  height : ∀ t ∈ X, Height q (i+t) s = r
  match_height : ∀ t ∈ X, ∀ j < SieveSizes.length a, Height q (i+t) j = Height q (i+u) j

def LinkedBound (a H K : ℕ) := ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ),
  Valid q → Piece q i a H K X → ∀ (s r u d : ℕ) (A B C : ℚ),
    Links q i a H X s r u d A B C → chunk a H * #X ≤ 3*width a

theorem per_record (ha : 1000000 ≤ a) (hh : H ≤ a) (hl : LinkedBound a H K)
    (h : Valid q) (w : Piece q i a H K X) {A B C : ℚ}
    (hg : ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t)
    {v : Entry} (hv : v ∈ records a H) {U : Finset ℕ} (hu : U ⊆ X)
    (ht : ∀ t ∈ U, tracks q i a X t v) :
    chunk a H * #U ≤ 3*width a := by
  have wu := w.sub hu
  by_cases he : ∃ u ∈ U, near U (chunk a H) u
  · obtain ⟨u,hum,d,hd,hd',hn⟩ := he
    obtain ⟨hs,hr,_⟩ := show v.1 < hop a+1 ∧ v.2.1 < H*(hop a)^2+1 ∧
        v.2.2 ∈ (range ((H+1)*SieveSizes.length a)).powerset from by
      simpa only [records,mem_product,mem_range] using hv
    apply hl q i U h wu v.1 v.2.1 u d A B C
    refine ⟨(ht _ hum).1,Nat.le_of_lt_succ hs,Nat.le_of_lt_succ hr,hum,hn,hd,hd',
      fun t h' => hg t (hu h'),fun t h' => hg _ (ht _ h').2.1,
      fun t h' => (ht t h').2.2.1,?_⟩
    intro t h' j hj
    exact decode_height h ((ht _ h').2.2.2.trans (ht _ hum).2.2.2.symm) hj.le
  · push Not at he
    have hh' := chunk_le ha hh
    exact (spacing wu.inside he).trans (by omega)

theorem thin (ha : 1000000 ≤ a) (hh : H ≤ a) (hl : LinkedBound a H K) :
    ThinGraphs a H K := by
  intro q i X h w P hd hg
  obtain ⟨A,B,C,hg'⟩ := get_quad h P hd hg
  let good := near X (hop a)
  let U := X.filter good
  let V := X.filter (fun t => ¬ good t)
  have he : #U + #V = #X := card_filter_add_card_filter_not good
  have hv : 8*amp a*#V ≤ 2*width a := by
    have hs : ∀ t ∈ V, ¬ near V (hop a) t := by
      intro t ht hn
      obtain ⟨d,hd,hb,hv⟩ := hn
      exact (mem_filter.mp ht).2 ⟨d,hd,hb,(mem_filter.mp hv).1⟩
    have hn : hop a ≤ width a := (hop_le (H := H) ha).trans (chunk_le ha hh)
    exact (spacing (w.sub (filter_subset _ _)).inside hs).trans (by omega)
  let M := 3*width a/chunk a H
  have hp := chunk_pos a H
  have hm : M*chunk a H ≤ 3*width a := Nat.div_mul_le_self _ _
  have hu : #U ≤ #(records a H)*M := by
    apply CurveCover.cover_bound (tracks q i a X)
    · intro t ht
      exact data h w (mem_filter.mp ht).1 (mem_filter.mp ht).2
    · intro v hv' Y hy ht
      rw [Nat.le_div_iff_mul_le hp, mul_comm]
      exact per_record ha hh hl h w hg' hv' (hy.trans (filter_subset _ _)) ht
  have hc : 16*amp a*#(records a H) ≤ chunk a H := by
    simpa only [records,card_product,card_range,card_powerset] using count ha hh
  have hu' : 16*amp a*#U ≤ 3*width a := by
    calc
      _ ≤ 16*amp a*(#(records a H)*M) := Nat.mul_le_mul_left _ hu
      _ ≤ chunk a H*M := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hc
      _ ≤ _ := (mul_comm _ _).le.trans hm
  rw [← he,mul_add]
  linarith

end

end Records
end Bounty

/-!
# Reduction to harmonic mass of splitting primes

Two secants determine the leading coefficient after multiplication by
twice the product of their lengths. Every shifted prime in a common
word consequently contributes a different linear coefficient. Zero
slope increase is handled directly by divisibility along progressions.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction ConvexPrimes Paths SieveSizes Records
namespace Linked

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a H K i u t s r d j : ℕ} {X : Finset ℕ} {A B C : ℚ}

theorem secant (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (s:ℚ)*gap q (i+t) + r = 2*A*s*t + A*s^2+B*s := by
  have he := L.forward t ht
  rw [← add_assoc,height_formula h,L.height _ ht] at he
  push_cast at he
  rw [L.point _ ht] at he
  unfold quad at he
  push_cast at he
  linear_combination he

theorem affine (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (gap q (i+t):ℚ) = gap q (i+u) + 2*A*((t:ℚ)-u) := by
  apply mul_left_cancel₀ (show (s:ℚ) ≠ 0 by exact_mod_cast L.pos.ne')
  linear_combination secant h L ht - secant h L L.start

theorem slope (h : Valid q) (L : Links q i a H X s r u d A B C) :
    (Slope q (i+u) d:ℚ) = 2*A*d := by
  have he := affine h L L.next
  rw [← add_assoc,slope_formula h] at he
  push_cast at he
  linear_combination he

theorem base (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (s:ℚ) * ((q (i+t):ℚ)-q (i+u)) =
      s*A*((t:ℚ)-u)^2+(s*(gap q (i+u):ℚ)+r-A*s^2)*((t:ℚ)-u) := by
  rw [L.point _ ht,L.point _ L.start]
  unfold quad
  linear_combination -((t:ℚ)-u)*secant h L L.start

theorem shifted (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X)
    (hj : j < SieveSizes.length a) :
    (s:ℚ)*((q (i+t+j):ℚ)-q (i+u+j)) =
      s*A*((t:ℚ)-u)^2 + (s*(gap q (i+u):ℚ)+r-A*s^2+2*s*A*j)*((t:ℚ)-u) := by
  rw [height_formula h (i+t) j, height_formula h (i+u) j, L.match_height t ht j hj]
  push_cast
  linear_combination base h L ht + (s:ℚ)*j*affine h L ht

def scale (s d : ℕ) := 2*s*d

def cross (s d r g k j : ℕ) : ℤ :=
  2*(s:ℤ)*d*g + 2*d*r - (s:ℤ)^2*k + 2*s*k*j

def family (q : ℕ → ℕ) (i u s d r k : ℕ) : Quadratics.Family where
  A := (s:ℤ)*k
  B j := cross s d r (gap q (i+u)) k j - 2*(s:ℤ)*k*u
  C j := (scale s d:ℤ)*q (i+u+j) + s*k*(u:ℤ)^2 - cross s d r (gap q (i+u)) k j*u

theorem identity (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X)
    (hj : j < SieveSizes.length a) :
    Quadratics.value (family q i u s d r (Slope q (i+u) d)) j t =
      (scale s d:ℤ)*q (i+t+j) := by
  apply (Int.cast_injective (α := ℚ))
  simp only [Quadratics.value,family,scale,cross]
  push_cast
  rw [slope h L]
  linear_combination -2*(d:ℚ)*shifted h L ht hj

theorem distinct {k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    Function.Injective (family q i u s d r k).B := by
  intro x y he
  have hn : 2*(s:ℤ)*k ≠ 0 := by positivity
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ hn
  simp only [family,cross] at he
  linear_combination he

theorem realized (h : Valid q) (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) :
    Quadratics.Realizes (family q i u s d r (Slope q (i+u) d)) (scale s d)
      (ceiling a) (range (SieveSizes.length a)) X := by
  intro t ht j hj
  refine ⟨q (i+t+j), (h.2 _).1, ?_, identity h L ht (mem_range.mp hj)⟩
  exact (ceiling_lt ha).trans_le (w.large.trans
    ((by omega : i ≤ i+t+j).trans (h.1.id_le _)))

theorem sizes (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) (hh : H ≤ a) :
    0 < scale s d ∧ scale s d ≤ (chunk a H)^3 ∧
    Slope q (i+u) d ≤ (chunk a H)^2 ∧
    s*Slope q (i+u) d ≤ (chunk a H)^3 ∧ r ≤ (chunk a H)^3 := by
  have hs := L.step.trans (hop_le (H := H) ha)
  have hd := L.short
  have hh' := h_le ha hh
  have hu := w.inside _ L.next
  have hk := (w.slow _ L.start d (by omega)).trans (Nat.mul_le_mul hh' hd)
  rw [← sq] at hk
  have h₂ : 2 ≤ chunk a H := by
    have ht : 0 < amp a := by unfold amp;positivity
    exact (show 2 ≤ hop a by unfold hop;omega).trans (hop_le ha)
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) L.pos) L.diff, ?_, hk, ?_, ?_⟩
  · rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₂ hs) hd
  · rw [pow_succ']
    exact Nat.mul_le_mul hs hk
  · rw [pow_succ']
    exact L.rise.trans (Nat.mul_le_mul hh' (Nat.pow_le_pow_left (hop_le ha) _))

theorem cross_size {Q k g : ℕ} (hq : 0 < Q)
    (hs : s ≤ Q) (hd : d ≤ Q) (hr : r ≤ Q)
    (hg : g ≤ Q) (hk : k ≤ Q) (hj : j ≤ Q) :
    (cross s d r g k j).natAbs ≤ 8*Q^3 := by
  unfold cross
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right
    (Int.natAbs_sub_le _ _) _).trans ((Nat.add_le_add_right
      (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _).trans ?_))
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 from rfl]
  calc
    _ ≤ 2*Q*Q*Q+2*Q*Q+Q^2*Q+2*Q*Q*Q := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (Q^2) hq]

theorem big {Q : ℕ} (hQ : Q = 2^(2^(env a K))) (ha : 1000000 ≤ a) :
    16*Q^4 ≤ 2^(bits a K) := by
  rw [hQ,show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hv : 1 ≤ 2^(env a K) := Nat.one_le_pow _ _ (by decide)
  refine le_trans (by omega : 4+2^(env a K)*4 ≤ 2^(env a K)*2^3) ?_
  rw [← pow_add,bits,env]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem box (h : Valid q) (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) (hh : H ≤ a) :
    Quadratics.Box (family q i u s d r (Slope q (i+u) d)) (scale s d)
      (range (SieveSizes.length a)) (bits a K) := by
  let Q := 2^(2^(env a K))
  have hq : 0 < Q := by unfold Q;positivity
  have h₀ : width a ≤ Q := by
    unfold width Q env
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hu := w.inside _ L.start
  have hu' := hu.le.trans h₀
  have h₁ : q (i+2*width a) ≤ Q :=
    w.upper.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (by rw [← env_ge];omega)))
  have hg : gap q (i+u) ≤ Q :=
    (Nat.sub_le _ _).trans ((h.1.monotone (by omega : i+u+1 ≤ i+2*width a)).trans h₁)
  have hqj (j : ℕ) (hj : j < SieveSizes.length a) : q (i+u+j) ≤ Q :=
    (h.1.monotone (by have := SieveSizes.length_le a;omega : i+u+j ≤ i+2*width a)).trans h₁
  obtain ⟨_,hD,hk,hm,hr⟩ := sizes L w ha hh
  have hp := chunk_pos a H
  have h₃ : (chunk a H)^3 ≤ Q :=
    (Nat.pow_le_pow_right hp (by decide : 3 ≤ 16)).trans ((lots ha hh).trans h₀)
  have hl := (chunk_le ha hh).trans h₀
  have hs := L.step.trans ((hop_le ha).trans hl)
  have hd := L.short.trans hl
  have hk' := hk.trans ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans h₃)
  have hc (j : ℕ) (hj : j ∈ range (SieveSizes.length a)) :=
    cross_size hq hs hd (hr.trans h₃) hg hk'
      ((mem_range.mp hj).le.trans ((SieveSizes.length_le a).trans h₀))
  have hq₄ : 16*Q^4 ≤ 2^(bits a K) := big rfl ha
  have hmax := h₃.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) Q).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hq₄))
  refine ⟨Nat.one_le_pow _ _ (by decide),hD.trans hmax,?_,?_,?_⟩
  · simpa only [family, Int.natAbs_mul,Int.natAbs_natCast] using hm.trans hmax
  · intro j hj
    apply le_trans _ hq₄
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 from rfl]
    refine (Nat.add_le_add (hc j hj)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hk') hu')).trans ?_
    linarith only [Nat.zero_le (Q^4),Nat.pow_le_pow_right hq (by decide : 3 ≤ 4)]
  · intro j hj
    apply le_trans _ hq₄
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans ?_)
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    refine (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (hD.trans h₃) (hqj j (mem_range.mp hj)))
      (Nat.mul_le_mul (Nat.mul_le_mul hs hk') (Nat.pow_le_pow_left hu' 2)))
      (Nat.mul_le_mul (hc j hj) hu')).trans ?_
    linarith only [Nat.zero_le (Q^4),Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)]

open Bounty.Cycle Scales

theorem constant_run (h : Valid q) (w : Piece q i a H K X)
    (ha : 1000000 ≤ a) (hk : K ≤ a) (hu : u ∈ X)
    (he : ∀ t ∈ X, gap q (i+t) = gap q (i+u)) : #X ≤ chunk a H := by
  let j := env a K
  have hj : 0 < j := Nat.mul_pos (by omega) (by omega)
  let v := gap q (i+u)
  have hv : 0 < v := h.gap_pos _
  have hv' : v ≤ 2^(2^(K*a)) :=
    (Nat.sub_le _ _).trans ((h.1.monotone
      (by have := w.inside _ hu;omega : i+u+1 ≤ i+2*width a)).trans w.upper)
  have hc : #X ≤ reps q (i+width a) v := by
    apply card_le_card_of_injOn (fun t : ℕ => i+t)
    · exact fun t ht => mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (w.inside _ ht) _),
        he t ht⟩
    · exact fun _ _ _ _ h => Nat.add_left_cancel h
  by_contra! hh
  have hd : modulus (S j) ∣ v := by
    rw [← Nat.modEq_zero_iff_dvd,crt _ (new_primes j)]
    intro p hp
    rw [Nat.modEq_zero_iff_dvd]
    apply h.dvd_of_run (n := i+width a) (new_primes j _ hp)
    exact (Nat.mul_le_mul_left 2 ((S_iff _ _).mp hp).2.1).trans
      ((run_le ha hk).trans (hh.le.trans hc))
  have hm := (mass j hj).trans (Real.log_le_log (by exact_mod_cast mod_pos (new_primes j))
    (Nat.cast_le.mpr ((Nat.le_of_dvd hv hd).trans hv')))
  have hy : 4*2^(K*a) ≤ Y j := by
    rw [show (4:ℕ) = 2^2 from rfl,← pow_add,Y]
    apply Nat.pow_le_pow_right (by decide)
    rw [show j = K*a+2*a from (env_ge a K).symm]
    omega
  have hx : 4*(2:ℝ)^(K*a) ≤ Y j := by exact_mod_cast hy
  push_cast at hm
  rw [Real.log_pow] at hm
  push_cast at hm
  linarith [mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by positivity : (0:ℝ) < 2^(K*a))]

theorem linked (ha : 1000000 ≤ a) (hk : K ≤ a) (hh : H ≤ a)
    (hm : Abundant a (H+20) (K+13)) : LinkedBound a H K := by
  intro q i X h w s r u d A B C L
  obtain ⟨hp,hD,_,hA,_⟩ := sizes L w ha hh
  by_cases hc : Slope q (i+u) d = 0
  · have he : A = 0 := by
      have he := slope h L
      rw [hc,Nat.cast_zero] at he
      have hd : (d:ℚ) ≠ 0 := by exact_mod_cast L.diff.ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hd)).resolve_left (by decide)
    have hg (t : ℕ) (ht : t ∈ X) : gap q (i+t) = gap q (i+u) := by
      have ht' := affine h L ht
      rw [he,mul_zero,zero_mul,add_zero] at ht'
      exact_mod_cast ht'
    have hl := constant_run h w ha hk L.start hg
    refine (Nat.mul_le_mul_left _ hl).trans ?_
    rw [← sq]
    exact ((Nat.pow_le_pow_right (chunk_pos a H) (by decide : 2 ≤ 16)).trans
      (lots ha hh)).trans (Nat.le_mul_of_pos_left _ (by decide))
  · apply apply_sieve ha hh hm (realized h L w ha)
      ((distinct L.pos (Nat.pos_of_ne_zero hc)).injOn) hp _ hD _
      (box h L w ha hh) w.inside
    · change (s:ℤ)*Slope q (i+u) d ≠ 0
      exact mul_ne_zero (by exact_mod_cast L.pos.ne') (by exact_mod_cast hc)
    · simpa only [family,Int.natAbs_mul,Int.natAbs_natCast] using hA

theorem graphs (hs : SplitMass) : GraphBound := by
  intro H K _ _
  filter_upwards [hs (H+20) (K+13), eventually_ge_atTop H, eventually_ge_atTop K,
    eventually_ge_atTop (1000000:ℕ)] with a hm hh hk ha
  exact thin ha hh (linked ha hk hh hm)

theorem target_of_splitting (hs : SplitMass) : Bounty.Statement :=
  target_of_graphs (graphs hs)

end

end Linked
end Bounty

/-!
# Bounds in the half-plane of conditional convergence

The initial sums of a nonprincipal character are periodic and bounded
by its modulus. The Mellin transform of this step function continues
the absolutely convergent Dirichlet series into the right half-plane.
-/

namespace Bounty

open Finset Filter Asymptotics MeasureTheory
open scoped Topology DirichletCharacter
namespace CharSums

noncomputable section
open Classical

variable {m : ℕ} (χ : DirichletCharacter ℂ m) {z : ℂ}

def part (n : ℕ) := ∑ i ∈ Icc 1 n, χ i

theorem part_range (n : ℕ) : part χ n = ∑ i ∈ range n, χ (1+i) := by
  have he : Icc 1 n = Ico 1 (n+1) := by
    ext k
    simp
  rw [part,he,sum_Ico_eq_sum_range]
  simp

theorem trivial (n : ℕ) : ‖part χ n‖ ≤ n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i (_ : i ∈ Icc 1 n) => χ.norm_le_one i)).trans ?_)
  simp [Nat.card_Icc]

variable [NeZero m] {χ}

theorem complete (hn : χ ≠ 1) : part χ m = 0 := by
  rw [part_range,← MulChar.sum_eq_zero_of_ne_one hn]
  refine sum_bij (fun i _ => 1+(i:ZMod m)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (add_left_cancel he)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro x _
    exact ⟨(x-1).val, mem_range.mpr (ZMod.val_lt _), by simp⟩

theorem period (hn : χ ≠ 1) (n : ℕ) : part χ (m+n) = part χ n := by
  rw [part_range, sum_range_add,← part_range,complete hn,zero_add,part_range]
  simp

theorem bounded (hn : χ ≠ 1) (n : ℕ) : ‖part χ n‖ ≤ m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < m
    · exact (trivial _ _).trans (by exact_mod_cast hs.le)
    · have hm : 0 < m := NeZero.pos _
      have he := period hn (n-m)
      rw [Nat.add_sub_of_le (by omega)] at he
      rw [he]
      exact ih _ (by omega)

def step (χ : DirichletCharacter ℂ m) :=
  (Set.Ioi (1:ℝ)).indicator (fun x : ℝ => part χ ⌊x⌋₊)

theorem step_bound (hn : χ ≠ 1) (x : ℝ) : ‖step χ x‖ ≤ m := by
  unfold step
  by_cases he : x ∈ Set.Ioi (1:ℝ)
  · rw [Set.indicator_of_mem he]
    exact bounded hn _
  · rw [Set.indicator_of_notMem he,norm_zero]
    positivity

theorem locally (hn : χ ≠ 1) : LocallyIntegrableOn (step χ) (Set.Ioi 0) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k _ hk
  have hm : Measurable (step χ) :=
    ((Measurable.of_discrete (f := part χ)).comp
      (measurable_id (α := ℝ)).nat_floor).indicator (measurableSet_Ioi (a := (1:ℝ)))
  exact IntegrableOn.of_bound hk.measure_lt_top hm.aestronglyMeasurable _
    (Eventually.of_forall (step_bound hn))

theorem regular (hn : χ ≠ 1) (hz : 0 < z.re) :
    DifferentiableAt ℂ (mellin (step χ)) (-z) := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re-1) (locally hn)
  · exact isBigO_iff.mpr ⟨(m:ℝ), Eventually.of_forall fun t => by
      simpa using step_bound hn t⟩
  · simpa
  · refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht
    have he : t ∉ Set.Ioi (1:ℝ) := not_lt.mpr (Set.mem_Iio.mp ht).le
    simp [step,he]
  · linarith

omit [NeZero m] in
theorem integral (χ : DirichletCharacter ℂ m) (z : ℂ) :
    mellin (step χ) (-z) =
      ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  have hi : Set.Ioi (0:ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 := Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi zero_le_one)
  let f := fun t : ℝ => part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1))
  change _ = ∫ t in Set.Ioi (1:ℝ), f t
  rw [← hi,← setIntegral_indicator measurableSet_Ioi,mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases ht : t ∈ Set.Ioi (1:ℝ)
  · simp [step,f,ht,smul_eq_mul,mul_comm,sub_eq_add_neg,add_comm]
  · simp [step,ht]

theorem agrees (hn : χ ≠ 1) (hz : 1 < z.re) :
    DirichletCharacter.LFunction χ z = z * mellin (step χ) (-z) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz,integral]
  exact LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith)
    (χ.LSeriesSummable_of_one_lt_re hz)
    (isBigO_iff.mpr ⟨(m:ℝ), Eventually.of_forall fun n => by simpa [part] using bounded hn n⟩)

theorem continuation (hn : χ ≠ 1) (hz : 0 < z.re) :
    DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  let U : Set ℂ := {s | 0 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hf := (DirichletCharacter.differentiable_LFunction hn).differentiableOn.analyticOnNhd ho
  have hg : DifferentiableOn ℂ (fun s : ℂ => s * mellin (step χ) (-s)) U :=
    fun s hs => (differentiableAt_id.mul
      ((regular hn hs).comp s differentiableAt_id.neg)).differentiableWithinAt
  have he : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2:ℂ)]
      fun s => s * mellin (step χ) (-s) := by
    have ht : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change (1:ℝ)<(2:ℂ).re;norm_num)
    exact eventually_of_mem ht fun _ hs => agrees hn hs
  rw [← integral]
  exact hf.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd ho)
    hc.isPreconnected (by change (0:ℝ)<(2:ℂ).re;norm_num) he hz

theorem at_right (χ : DirichletCharacter ℂ m) (hz : 1 < z.re) :
    DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact LSeries_eq_mul_integral _ zero_le_one hz (χ.LSeriesSummable_of_one_lt_re hz)
    (isBigO_of_le _ fun n => by simpa [part] using trivial χ n)

theorem growth (hn : χ ≠ 1 ∨ 1 < z.re) {δ B e : ℝ} (hd : 0 < δ) (he : 0 ≤ e)
    (hz : e+δ ≤ z.re) (hb : 0 ≤ B)
    (hp : ∀ t : ℝ, 1 < t → ‖part χ ⌊t⌋₊‖ ≤ B*t^e) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * (B * δ⁻¹) := by
  have ho : DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) :=
    hn.elim (fun h => continuation h (by linarith)) (at_right χ)
  rw [ho,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hf : -δ-1 < -1 := by linarith
  have hg := (integrableOn_Ioi_rpow_of_lt hf (by norm_num : (0:ℝ)<1)).const_mul B
  refine le_trans (norm_integral_le_of_norm_le hg ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have ht₀ : 0 < t := by linarith
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
    calc
      _ ≤ B*t^e*t^(-(z+1)).re := by gcongr;exact hp t ht'
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_add ht₀]
        apply mul_le_mul_of_nonneg_left _ hb
        apply Real.rpow_le_rpow_of_exponent_le ht'.le
        simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
        linarith
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt hf (by norm_num : (0:ℝ) < 1),
      Real.one_rpow,sub_add_cancel,neg_div_neg_eq,one_div]

theorem outer (hn : χ ≠ 1) (hz : (1:ℝ)/2 ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * ((m:ℝ) * 2) := by
  simpa using growth (Or.inl hn) (δ := 1/2) (e := 0) (B := m) (by norm_num) le_rfl
    (by linarith) (by positivity) (fun t _ => by simpa using bounded hn ⌊t⌋₊)

theorem inner (χ : DirichletCharacter ℂ m) {δ : ℝ} (hd : 0 < δ) (hz : 1+δ ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * δ⁻¹ := by
  simpa using growth (χ := χ) (Or.inr (by linarith : 1 < z.re)) (B := 1) hd zero_le_one hz zero_le_one (fun t ht => by
    simpa using (trivial χ ⌊t⌋₊).trans (Nat.floor_le (by linarith : 0 ≤ t)))

theorem two_le (χ : DirichletCharacter ℂ m) : ‖DirichletCharacter.LFunction χ 2‖ ≤ 2 := by
  simpa using inner χ (δ := 1) (z := 2) zero_lt_one (by norm_num)

theorem two_ge (χ : DirichletCharacter ℂ m) : 1/2 ≤ ‖DirichletCharacter.LFunction χ 2‖ := by
  have h := χ.norm_LFunction_product_ge_one (x := 1) zero_lt_one 0
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_zero,add_zero,one_add_one_eq_two,
    norm_mul,norm_pow] at h
  have ht : ‖DirichletCharacter.LFunctionTrivChar m 2‖ ≤ 2 :=
    two_le (1 : DirichletCharacter ℂ m)
  by_contra! hb
  have he := pow_lt_pow_left₀ hb (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)
  have hh := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 3)
      (by positivity)) (two_le (χ^2)) (norm_nonneg _) (by positivity))
  linarith

end

end CharSums
end Bounty

/-!
# Uniform variation of the logarithm of L

The choice of a small annulus depending on K is crucial. The
three-circles exponent can be made arbitrarily small, so that
conductor growth is absorbed by the short real displacement. The
Schwarz lemma then removes the remaining factor.
-/

namespace Bounty

open Set Filter Metric CharSums DirichletCharacter SieveSizes
open scoped Topology
namespace LogEst

noncomputable section
open Classical

/-- The four used results of the Dirichlet nonvanishing development.
An instance with no hypotheses is supplied by the final assembly. -/
structure Input : Prop where
  free {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hs : (7/8:ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) : LFunction χ s ≠ 0
  logarithm {L : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball c R))
    (h0 : ∀ z ∈ ball c R, L z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      EqOn (Complex.exp ∘ g) L (ball c R)
  bc {g : ℂ → ℂ} {c : ℂ} {r R M A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M) (hA : 0 ≤ A)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hRe : ∀ z ∈ ball c R, (g z).re ≤ M) (hc : ‖g c‖ ≤ A)
    {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖g z‖ ≤ 2 * M * r / (R - r) + A * (R + r) / (R - r)
  power {g : ℂ → ℂ} {c z : ℂ} {r ρ R S A B T : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hRS : R < S)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hg : DifferentiableOn ℂ g (ball c S))
    (ha : ∀ w ∈ closedBall c r, ‖g w‖ ≤ A)
    (hb : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B * T)
    (hz : z ∈ closedBall c ρ) :
    ‖g z‖ ≤ A * B * T ^ ((Real.log ρ - Real.log r) /
      (Real.log R - Real.log r))

def theta (δ : ℝ) :=
  (Real.log (1+δ) - Real.log (1-δ))/(Real.log (17/16)-Real.log (1-δ))

def Suitable (K : ℕ) (δ : ℝ) :=
  0 < δ ∧ δ < 1/16 ∧ theta δ < 1/(4096*((K:ℝ)+1))

theorem suitable (K : ℕ) : ∃ δ, Suitable K δ := by
  have hc : ContinuousAt theta 0 := by
    unfold theta
    have hd : Real.log (17/16) - Real.log (1-0) ≠ 0 := by
      simpa using (Real.log_pos (by norm_num : (1:ℝ)<17/16)).ne'
    fun_prop (disch := norm_num <;> assumption)
  have ht : theta 0 < 1/(4096*((K:ℝ)+1)) := by
    simp only [theta,add_zero,sub_zero,sub_self,zero_div]
    positivity
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), Suitable K δ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/16)),
      mem_nhdsWithin_of_mem_nhds (hc (Iio_mem_nhds ht))] with δ ha hb hh
    exact ⟨ha,hb,hh⟩
  exact he.exists

variable {K a m : ℕ} {δ : ℝ} [NeZero m] {χ : DirichletCharacter ℂ m} {g : ℂ → ℂ}

theorem exponent (ha : 4096 ≤ a) (hδ : Suitable K δ) :
    ((2:ℝ)^(K*a))^(theta δ) ≤ 2^(small a) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast _ (small a)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (mul_le_mul_of_nonneg_left hδ.2.2.le (by positivity : (0:ℝ) ≤ ↑(K*a))).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast (show K*a ≤ small a*(4096*(K+1)) by
    have hs : a ≤ small a * 4096 := by unfold small;omega
    nlinarith)

theorem in_disk {z : ℂ} {R : ℝ} (hz : z ∈ ball (2:ℂ) R) :
    2-R < z.re ∧ ‖z‖ < R+2 := by
  have he : ‖z-2‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
  have h₁ := Complex.abs_re_le_norm (z-2)
  have h₂ := norm_sub_norm_le z (2:ℂ)
  norm_num at h₁
  norm_num at h₂
  constructor <;> linarith [neg_le_abs (z.re-2)]

def logL (χ : DirichletCharacter ℂ m) (z : ℂ) : ℝ := Real.log ‖LFunction χ z‖

structure Branch (χ : DirichletCharacter ℂ m) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g (ball 2 (9/8))
  val : ∀ z ∈ ball (2:ℂ) (9/8), (g z).re = logL χ z - logL χ 2
  base : g 2 = 0

theorem branch (h : Input) (hn : χ ≠ 1) : ∃ g, Branch χ g := by
  have hf : ∀ z ∈ ball (2:ℂ) (9/8), LFunction χ z ≠ 0 := by
    intro z hz
    exact h.free χ (by linarith [(in_disk hz).1]) (fun he => hn he.1)
  obtain ⟨f,hd,he⟩ := h.logarithm (by norm_num : (0:ℝ)<9/8)
    (differentiable_LFunction hn).differentiableOn hf
  have hl (z : ℂ) (hz : z ∈ ball (2:ℂ) (9/8)) : logL χ z = (f z).re := by
    rw [logL,show LFunction χ z = Complex.exp (f z) from (he hz).symm,
      Complex.norm_exp,Real.log_exp]
  refine ⟨fun z => f z - f 2,hd.sub_const _,?_,sub_self _⟩
  intro z hz
  rw [Complex.sub_re,hl _ hz,hl _ (mem_ball_self (by norm_num))]

theorem lower (χ : DirichletCharacter ℂ m) : -1 ≤ logL χ 2 := by
  refine le_trans ?_ (Real.log_le_log (by norm_num) (two_ge χ))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith [Real.log_two_lt_d9]

theorem outer_re (h : Input) (hn : χ ≠ 1) (hg : Branch χ g)
    (hm : m ≤ 2^(2^(K*a))) {z : ℂ} (hz : z ∈ ball (2:ℂ) (9/8)) :
    (g z).re ≤ 10*(2:ℝ)^(K*a) := by
  obtain ⟨h₁,h₂⟩ := in_disk hz
  have hl := h.free χ (s := z) (by linarith) (fun he => hn he.1)
  have hu : ‖LFunction χ z‖ ≤ 8*m := by
    refine (outer hn (z := z) (by linarith)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : ‖z‖ ≤ 4) (Nat.cast_nonneg (α := ℝ) m)]
  have hm' : (m:ℝ) ≤ 2^(2^(K*a):ℕ) := by exact_mod_cast hm
  have hp : 0 < m := NeZero.pos _
  have hv := (Real.log_le_log (norm_pos_iff.mpr hl) hu).trans
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm' (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hv
  push_cast at hv
  rw [hg.val z hz]
  have hh := lower χ
  unfold logL at hh ⊢
  have ht : 1 ≤ (2:ℝ)^(K*a) := one_le_pow₀ (by norm_num)
  nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

def innerRe (δ : ℝ) := 4*(δ/2)⁻¹ + 1
def innerNorm (δ : ℝ) := 1 + 2*innerRe δ*(1-δ)/((1-δ/2)-(1-δ))

theorem inner_re (h : Input) (hn : χ ≠ 1) (hg : Branch χ g) (hd : Suitable K δ)
    {z : ℂ} (hz : z ∈ ball (2:ℂ) (1-δ/2)) : (g z).re ≤ innerRe δ := by
  obtain ⟨h₁,h₂⟩ := in_disk hz
  have hp := hd.1
  have hl := h.free χ (s := z) (by linarith) (fun he => hn he.1)
  have hu : ‖LFunction χ z‖ ≤ 4*(δ/2)⁻¹ :=
    (inner χ (by positivity) (z := z) (δ := δ/2) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hr := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hl)
  rw [hg.val z (ball_subset_ball (by linarith : 1-δ/2 ≤ 9/8) hz),innerRe]
  have hh := lower χ
  unfold logL at hh ⊢
  linarith

theorem innerNorm_ge (hd : Suitable K δ) : 1 ≤ innerNorm δ := by
  have hp := hd.1
  have hx := hd.2.1
  have hl : 0 < 1-δ := by linarith
  have hr : 0 < 1-δ/2-(1-δ) := by linarith
  rw [innerNorm,innerRe]
  exact le_add_of_nonneg_right (by positivity)

theorem control (h : Input) (hn : χ ≠ 1) (hg : Branch χ g)
    (ha : 4096 ≤ a) (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ)
    {z : ℂ} (hz : z ∈ closedBall (2:ℂ) (1+δ)) :
    ‖g z‖ ≤ innerNorm δ * 400 * (2:ℝ)^small a := by
  have hp := hd.1
  have hx := hd.2.1
  have hi := innerNorm_ge hd
  have hi' : 0 < innerRe δ := by unfold innerRe;positivity
  have ht : 1 ≤ (2:ℝ)^(K*a) := one_le_pow₀ (by norm_num)
  have hc : ‖g 2‖ ≤ 0 := by rw [hg.base,norm_zero]
  have ho (w : ℂ) (hw : w ∈ closedBall (2:ℂ) (17/16)) :
      ‖g w‖ ≤ 400*(2:ℝ)^(K*a) := by
    have hu := h.bc (by norm_num) (by norm_num) (by positivity) le_rfl hg.diff
      (fun z hz => outer_re h hn hg hm hz) hc hw
    norm_num at hu
    linarith
  have hr (w : ℂ) (hw : w ∈ closedBall (2:ℂ) (1-δ)) :
      ‖g w‖ ≤ innerNorm δ := by
    have hu := h.bc (by linarith) (by linarith) hi' le_rfl
      (hg.diff.mono (ball_subset_ball (by linarith : 1-δ/2 ≤ 9/8)))
      (fun z hz => inner_re h hn hg hd hz) hc hw
    unfold innerNorm
    simp only [zero_mul,zero_div,add_zero] at hu
    linarith
  refine (h.power (by linarith) (by linarith) (by linarith) (by norm_num)
    hi (by norm_num) ht hg.diff hr ho hz).trans ?_
  exact mul_le_mul_of_nonneg_left (exponent ha hd) (by positivity)

def pt (x : ℝ) : ℂ := 1 + (x:ℂ)

theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x-y| := by
  simp [pt,dist_eq_norm, ← Complex.ofReal_sub]

theorem dist_two {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) : dist (pt x) 2 ≤ 1 := by
  rw [show (2:ℂ) = pt 1 by norm_num [pt], dist_pt]
  exact abs_le.mpr (by constructor <;> linarith)

def allowance (δ : ℝ) := 2 * (innerNorm δ * 400) / δ

theorem variation (h : Input) (hn : χ ≠ 1)
    (ha : 4096 ≤ a) (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < δ)
    (hsize : y * 2^small a ≤ 1) :
    logL χ (pt y) - logL χ (pt x) ≤ allowance δ := by
  obtain ⟨g,hg⟩ := branch h hn
  have hp := hd.1
  have hx' := hd.2.1
  let W := innerNorm δ * 400 * (2:ℝ)^small a
  have hbase : dist (pt x) 2 ≤ 1 := dist_two hx (by linarith)
  have hsub : ball (pt x) δ ⊆ closedBall (2:ℂ) (1+δ) := by
    intro z hz
    have hu := mem_ball.mp hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z (pt x) 2])
  have ho := hsub.trans (closedBall_subset_ball (by linarith : 1+δ < 9/8))
  have hc (z : ℂ) (hz : z ∈ ball (pt x) δ) : ‖g z‖ ≤ W :=
    control h hn hg ha hm hd (hsub hz)
  have hb := hc (pt x) (mem_ball_self hp)
  have hmap : MapsTo g (ball (pt x) δ) (closedBall (g (pt x)) (2*W)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hc z hz])
  have hm' : pt y ∈ ball (pt x) δ := by
    rw [mem_ball,dist_pt,abs_of_nonneg (by linarith : 0 ≤ y-x)]
    linarith
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.diff.mono ho) hmap hm'
  rw [dist_pt,abs_of_nonneg (by linarith : 0 ≤ y-x),dist_eq_norm] at hs
  have hv := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hs)
  rw [Complex.sub_re,hg.val _ (ho hm'),hg.val _ (ho (mem_ball_self hp)),
    sub_sub_sub_cancel_right] at hv
  have hi := innerNorm_ge hd
  have hpos : 0 ≤ allowance δ := by unfold allowance;positivity
  refine hv.trans ?_
  calc
    _ = allowance δ * ((y-x)*2^small a) := by unfold W allowance;ring
    _ ≤ allowance δ * 1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (sub_le_self y hx) (by positivity)).trans hsize) hpos
    _ = _ := mul_one _

end

end LogEst
end Bounty

/-!
# Linear terms of the Euler products

The logarithm differs from its prime terms by a universal bounded
error. Pair a character with the trivial one modulo 1. The residue
of zeta supplies the gain. A principal character only increases the
difference of the two prime sums.
-/

namespace Bounty

open Filter Metric LogEst DirichletCharacter
open scoped Topology
namespace Euler

noncomputable section
open Classical

variable {m : ℕ} (χ : DirichletCharacter ℂ m) {x y : ℝ}

def weight (x : ℝ) (p : ℕ) := (p:ℝ)^(-(1+x))
def coeff (χ : DirichletCharacter ℂ m) (p : ℕ) : ℝ := (χ p).re
def first (χ : DirichletCharacter ℂ m) (x : ℝ) (p : Nat.Primes) :=
  coeff χ p * weight x p
def linear (χ : DirichletCharacter ℂ m) (x : ℝ) :=
  ∑' p : Nat.Primes, first χ x p
def err (p : Nat.Primes) := ((p:ℕ):ℝ)^(-(2:ℝ))
def totalErr : ℝ := ∑' p : Nat.Primes, err p
def plain : DirichletCharacter ℂ 1 := 1
def W (x : ℝ) := ∑' p : Nat.Primes, weight x p

theorem coeff_bound (p : ℕ) : |coeff χ p| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)

theorem plain_coeff (p : ℕ) : coeff plain p = 1 := by
  have he : (p:ZMod 1) = 1 := Subsingleton.elim _ _
  simp [coeff,he]

theorem weight_nn (x : ℝ) (p : ℕ) : 0 ≤ weight x p := by unfold weight;positivity

theorem prime_ge (p : Nat.Primes) : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le

theorem decreasing (h : x ≤ y) (p : Nat.Primes) : weight y p ≤ weight x p :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [prime_ge p]) (by linarith)

theorem w_le (hx : 0 ≤ x) (p : Nat.Primes) : weight x p ≤ ((p:ℕ):ℝ)⁻¹ := by
  refine (decreasing hx p).trans ?_
  rw [weight,add_zero,Real.rpow_neg (by positivity),Real.rpow_one]

theorem half (hx : 0 ≤ x) (p : Nat.Primes) : weight x p ≤ 1/2 := by
  exact (w_le hx p).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (prime_ge p))

theorem sq_le (hx : 0 ≤ x) (p : Nat.Primes) : (weight x p)^2 ≤ err p := by
  refine (pow_le_pow_left₀ (weight_nn _ _) (w_le hx p) 2).trans ?_
  rw [err,Real.rpow_neg (by positivity),Real.rpow_two, inv_pow]

theorem ws (hx : 0 < x) : Summable (fun p : Nat.Primes => weight x p) :=
  Nat.Primes.summable_rpow.mpr (by linarith : -(1+x) < -1)

theorem has_err : HasSum err totalErr :=
  (Nat.Primes.summable_rpow.mpr (by norm_num : -(2:ℝ) < -1)).hasSum

theorem has_first (hx : 0 < x) : HasSum (first χ x) (linear χ x) := by
  apply Summable.hasSum
  refine (ws hx).of_norm_bounded ?_
  intro p
  rw [first,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nn x _)]
  exact mul_le_of_le_one_left (weight_nn _ _) (coeff_bound χ _)

theorem plain_sum (x : ℝ) : linear plain x = W x := by simp [linear,first,plain_coeff,W]

def factor (x : ℝ) (p : Nat.Primes) : ℂ := χ (p:ℕ) * ((p:ℕ):ℂ)^(-pt x)

theorem factor_eq (x : ℝ) (p : Nat.Primes) :
    factor χ x p = χ (p:ℕ) * (weight x p:ℂ) := by
  rw [factor,weight,Complex.ofReal_cpow (by positivity),pt]
  push_cast
  rfl

theorem factor_re (x : ℝ) (p : Nat.Primes) : (factor χ x p).re = first χ x p := by
  rw [factor_eq,first,coeff]
  simp

theorem norm_factor (x : ℝ) (p : Nat.Primes) : ‖factor χ x p‖ ≤ weight x p := by
  rw [factor_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn x _)]
  exact mul_le_of_le_one_left (weight_nn _ _) (χ.norm_le_one _)

def term (x : ℝ) (p : Nat.Primes) := (-Complex.log (1-factor χ x p)).re

theorem point_error (hx : 0 < x) (p : Nat.Primes) :
    ‖term χ x p - first χ x p‖ ≤ err p := by
  let z := factor χ x p
  have h₁ : ‖-z‖ ≤ 1/2 := (norm_neg z).le.trans ((norm_factor χ x p).trans (half hx.le p))
  have h₂ := Complex.norm_log_one_add_sub_self_le (z := -z) (by linarith)
  have hi : (1-‖-z‖)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2 ≤ 1-‖-z‖)).trans (by norm_num)
  have ht : ‖Complex.log (1+-z) - -z‖ ≤ err p := by
    refine h₂.trans ?_
    have hz : ‖-z‖^2 ≤ err p := (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_neg z).le.trans (norm_factor χ x p)) 2).trans (sq_le hx.le p)
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖-z‖)]
  rw [term,← factor_re,Real.norm_eq_abs]
  have ha := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.neg_re,sub_neg_eq_add] at ha
  rw [Complex.neg_re,← neg_add',abs_neg]
  exact ha

def paired (x y : ℝ) (p : Nat.Primes) :=
  (1+coeff χ p) * (weight x p-weight y p)

def combined (x y : ℝ) := (W x-W y)+(linear χ x - linear χ y)

theorem has_paired (hx : 0 < x) (hy : 0 < y) :
    HasSum (paired χ x y) (combined χ x y) := by
  have h := (((ws hx).hasSum).sub (ws hy).hasSum).add ((has_first χ hx).sub (has_first χ hy))
  refine h.congr_fun ?_
  intro p
  unfold paired first
  ring

theorem principal (hx : 0 < x) (hy : x ≤ y) :
    0 ≤ linear (1:DirichletCharacter ℂ m) x - linear (1:DirichletCharacter ℂ m) y := by
  have h := (has_first (1:DirichletCharacter ℂ m) hx).sub
    (has_first (1:DirichletCharacter ℂ m) (hx.trans_le hy))
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro p
  rw [first,first,← mul_sub]
  apply mul_nonneg _ (sub_nonneg.mpr (decreasing hy p))
  unfold coeff
  by_cases hp : IsUnit ((p:ℕ):ZMod m)
  · rw [MulChar.one_apply hp,Complex.one_re]
    exact zero_le_one
  · rw [MulChar.map_nonunit _ hp,Complex.zero_re]

variable [NeZero m]

theorem has_term (hx : 0 < x) : HasSum (term χ x) (logL χ (pt x)) := by
  have hp : 1 < (pt x).re := by simp [pt,hx]
  rw [logL,LFunction_eq_LSeries _ hp,← LSeries_eulerProduct_exp_log χ hp,
    Complex.norm_exp,Real.log_exp]
  exact Complex.hasSum_re (χ.summable_neg_log_one_sub_mul_prime_cpow hp).hasSum

theorem accuracy (hx : 0 < x) : |logL χ (pt x) - linear χ x| ≤ totalErr :=
  ((has_term χ hx).sub (has_first χ hx)).norm_le_of_bounded has_err (point_error χ hx)

theorem gain {K a : ℕ} {δ : ℝ} (h : Input) (ha : 4096 ≤ a)
    (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < δ) (hsize : y * 2^SieveSizes.small a ≤ 1) :
    W x - W y - (allowance δ + 2*totalErr) ≤ combined χ x y := by
  unfold combined
  have hx' := abs_le.mp (accuracy χ hx)
  have hy' := abs_le.mp (accuracy χ (hx.trans_le hxy))
  by_cases hn : χ = 1
  · have hp := principal (m := m) hx hxy
    rw [← hn] at hp
    have hi := innerNorm_ge hd
    have hδ := hd.1
    have hu : 0 ≤ allowance δ := by unfold allowance;positivity
    linarith
  · have hv := variation h hn ha hm hd hx.le hxy hy hsize
    linarith

theorem pole : Tendsto (fun x : ℝ => Real.log x + logL plain (pt x))
    (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto pt (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous pt := by unfold pt;fun_prop
      simpa [pt] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := (0:ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hh : 0 < x := hx
      simp [pt,hh.ne']
  have he := (riemannZeta_residue_one.comp hm).norm.log (by simp)
  rw [norm_one,Real.log_one] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh : 0 < x := hx
  have hz := riemannZeta_ne_zero_of_one_lt_re (s := pt x) (by simp [pt,hh])
  simp only [Function.comp_apply,norm_mul,logL,LFunction_modOne_eq]
  rw [Real.log_mul (by simp [pt,hh.ne']) (norm_ne_zero_iff.mpr hz)]
  simp [pt,Real.norm_of_nonneg hh.le]

theorem w_bound : ∀ᶠ x in 𝓝[>] (0:ℝ), |W x + Real.log x| ≤ totalErr + 1 := by
  filter_upwards [self_mem_nhdsWithin, pole.eventually (Metric.ball_mem_nhds _ zero_lt_one)]
    with x hx ht
  have hp : 0 < x := hx
  rw [Real.dist_eq,sub_zero] at ht
  have ha := accuracy plain hp
  rw [plain_sum] at ha
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ha,abs_lt.mp ht])

end

end Euler
end Bounty

/-!
# Concentration between the two cutoffs

Compare each end of the prime sum with a constant multiple of a
convergent Euler sum. Only the residue of zeta at 1 is used.
-/

namespace Bounty

open Filter LogEst Euler
open scoped Topology
namespace Cutoff

noncomputable section
open Classical

def R (b : ℕ) := (2:ℝ)^b
def x (b : ℕ) := (R b ^ 4)⁻¹
def y (b : ℕ) := (R b ^ 3)⁻¹
def lower (b : ℕ) := 2^(2^(2*b))
def upper (b : ℕ) := 2^(2^(5*b))

variable {b : ℕ} {p : Nat.Primes}

theorem pos (b : ℕ) : 0 < R b := by unfold R;positivity
theorem ge (b : ℕ) : 1 ≤ R b := one_le_pow₀ (by norm_num)
theorem xpos (b : ℕ) : 0 < x b := by have := pos b;unfold x;positivity
theorem ypos (b : ℕ) : 0 < y b := by have := pos b;unfold y;positivity

theorem xy (b : ℕ) : x b ≤ y b :=
  inv_anti₀ (by have := pos b; positivity)
    (pow_le_pow_right₀ (ge b) (by decide : 3 ≤ 4))

theorem size (b : ℕ) : y b * 2^b ≤ 1 := by
  change (R b^3)⁻¹ * R b ≤ 1
  rw [inv_mul_le_iff₀ (by have := pos b;positivity),mul_one]
  exact (pow_one (R b)).symm.le.trans (pow_le_pow_right₀ (ge b) (by decide))

theorem log_lower (b : ℕ) : Real.log (lower b) = R b ^ 2 * Real.log 2 := by
  rw [lower]
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [R,← pow_mul,mul_comm b 2]

theorem log_upper (b : ℕ) : Real.log (upper b) = R b ^ 5 * Real.log 2 := by
  rw [upper]
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [R,← pow_mul,mul_comm b 5]

theorem shift (p : Nat.Primes) (u v : ℝ) :
    weight v p = weight u p * ((p:ℕ):ℝ)^(-(v-u)) := by
  have hp : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  rw [weight, weight,← Real.rpow_add hp]
  ring_nf

theorem bottom (hp : (p:ℕ) ≤ lower b) :
    weight (x b) p - weight (y b) p ≤ (R b)⁻¹ * weight (x b) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hl : Real.log (p:ℕ) ≤ R b ^ 2 := by
    have ht := Real.log_le_log hp' (Nat.cast_le.mpr hp)
    rw [log_lower] at ht
    exact ht.trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.log_two_lt_d9]))
  have hh : Real.log (p:ℕ) * (y b - x b) ≤ (R b)⁻¹ := by
    refine (mul_le_mul hl (sub_le_self (y b) (xpos b).le)
      (sub_nonneg.mpr (xy b)) (sq_nonneg _)).trans ?_
    have hr := pos b
    rw [y]
    exact le_of_eq (by field_simp)
  have hc := Real.add_one_le_exp (Real.log (p:ℕ) * (-(y b-x b)))
  have hv : 1 - ((p:ℕ):ℝ)^(-(y b-x b)) ≤ (R b)⁻¹ := by
    rw [Real.rpow_def_of_pos hp']
    linarith
  rw [shift p (x b) (y b)]
  linarith [mul_le_mul_of_nonneg_right hv (weight_nn (x b) p)]

theorem top (hb : 60 ≤ b) (hp : upper b ≤ (p:ℕ)) :
    weight (x b) p - weight (y b) p ≤ (R b)⁻¹ * weight (x b/2) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hl : R b ^ 5 * Real.log 2 ≤ Real.log (p:ℕ) :=
    (log_upper b).symm.le.trans (Real.log_le_log (by unfold upper;positivity) (Nat.cast_le.mpr hp))
  have hg : 2*(b:ℝ) ≤ R b := by
    unfold R
    exact_mod_cast (show 2*b ≤ 2^b by have := Scales.j_dom hb;omega)
  have hr := pos b
  have hx := xpos b
  have hpow : ((p:ℕ):ℝ)^(-(x b-x b/2)) ≤ (R b)⁻¹ := by
    rw [Real.rpow_def_of_pos hp',← Real.le_log_iff_exp_le (by positivity),Real.log_inv]
    have he : Real.log (R b) = b*Real.log 2 := Real.log_pow _ _
    have hs : (b:ℝ) * Real.log 2 ≤ Real.log (p:ℕ) * (x b/2) := by
      calc
        _ ≤ R b/2 * Real.log 2 := mul_le_mul_of_nonneg_right (by linarith)
          (Real.log_nonneg (by norm_num))
        _ = R b ^ 5 * Real.log 2 * (x b/2) := by unfold x;field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    linarith
  refine (sub_le_self _ (weight_nn _ _)).trans ?_
  rw [shift p (x b/2) (x b),mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (weight_nn _ _)

theorem limit_inv {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun b => (R b^k)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
  have h : Tendsto (fun b => R b^k) atTop atTop :=
    tendsto_atTop_mono (f := R)
      (fun b => (pow_one (R b)).symm.le.trans (pow_le_pow_right₀ (ge b) hk))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  exact tendsto_nhdsWithin_iff.mpr ⟨h.inv_tendsto_atTop,
    Eventually.of_forall fun b => Set.mem_Ioi.mpr (by have := pos b;positivity)⟩

theorem limit_x : Tendsto x atTop (𝓝[>] (0:ℝ)) := limit_inv (by decide)
theorem limit_y : Tendsto y atTop (𝓝[>] (0:ℝ)) := limit_inv (by decide)

theorem limit_half : Tendsto (fun b => x b/2) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
    fun b => Set.mem_Ioi.mpr (by have := xpos b;positivity)⟩
  have h := (tendsto_nhdsWithin_iff.mp limit_x).1.div_const 2
  simpa using h

theorem log_x (b : ℕ) : Real.log (x b) = -4*(b:ℝ)*Real.log 2 := by
  rw [x, Real.log_inv,Real.log_pow,R,Real.log_pow]
  push_cast
  ring

theorem log_y (b : ℕ) : Real.log (y b) = -3*(b:ℝ)*Real.log 2 := by
  rw [y, Real.log_inv,Real.log_pow,R,Real.log_pow]
  push_cast
  ring

structure Ready (b M : ℕ) (δ : ℝ) : Prop where
  big : 60 ≤ b
  small : y b < δ
  left : (R b)⁻¹ * W (x b) ≤ 1
  right : (R b)⁻¹ * W (x b/2) ≤ 1
  enough : 2*(M:ℝ)+6 ≤ W (x b) - W (y b) - (allowance δ + 2*totalErr)

theorem ready (M : ℕ) {δ : ℝ} (hd : 0 < δ) : ∀ᶠ b in atTop, Ready b M δ := by
  have h₁ : ∀ᶠ b : ℕ in atTop, totalErr+1 ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h₂ : ∀ᶠ b : ℕ in atTop,
      2*(2*(M:ℝ)+8+allowance δ+4*totalErr) ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h₃ : ∀ᶠ b in atTop, y b < δ :=
    (tendsto_nhdsWithin_iff.mp limit_y).1.eventually (gt_mem_nhds hd)
  filter_upwards [eventually_ge_atTop (60:ℕ),h₁,h₂,h₃,limit_x.eventually w_bound,
    limit_y.eventually w_bound,limit_half.eventually w_bound] with b hb he ha hy hx hw hh
  rw [log_x] at hx
  rw [log_y] at hw
  rw [Real.log_div (xpos b).ne' (by norm_num),log_x] at hh
  have hg : 16000000*(b:ℝ) ≤ R b := by unfold R;exact_mod_cast Scales.j_dom hb
  have hc : (60:ℝ) ≤ b := by exact_mod_cast hb
  have hhi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hlo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  refine ⟨hb,hy,?_,?_,?_⟩
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hx]
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hh,Real.log_two_lt_d9]
  · linarith [abs_le.mp hx,abs_le.mp hw]

theorem small_limit : Tendsto SieveSizes.small atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2048*b)] with a ha
  unfold SieveSizes.small
  omega

end

end Cutoff
end Bounty

/-!
# Uniform harmonic mass of splitting primes

The paired sum is zero at inert primes. The large divisors of B
contribute at most one because their number is at most the bit length
of B.
-/

namespace Bounty

open Finset Filter SieveSizes Euler Bounty.Cycle Cutoff LogEst
namespace PrimeMass

noncomputable section
open Classical

variable {a b m K M : ℕ} {B Δ : ℤ} {p : Nat.Primes} {χ : DirichletCharacter ℂ m}

def onSet (F : Finset ℕ) (p : Nat.Primes) : ℝ :=
  if (p:ℕ) ∈ F then ((p:ℕ):ℝ)⁻¹ else 0

theorem on_nonneg (F : Finset ℕ) (p : Nat.Primes) : 0 ≤ onSet F p := by
  unfold onSet
  split <;> positivity

theorem has_on {F : Finset ℕ} (h : primes F) : HasSum (onSet F) (Sieve.total F) := by
  let f := fun n : ℕ => if n ∈ F then (n:ℝ)⁻¹ else 0
  have he : Sieve.total F = ∑ n ∈ F, f n := by
    exact sum_congr rfl (fun n hn => (ite_eq_left hn).symm)
  rw [he]
  change HasSum (f ∘ (fun p : Nat.Primes => (p:ℕ))) _
  have hi : Function.Injective (fun p : Nat.Primes => (p:ℕ)) := Nat.Primes.coe_nat_injective
  refine (hi.hasSum_iff (f := f) ?_).mpr ?_
  · intro n hn
    exact ite_eq_right (fun hx => hn ⟨⟨n,h n hx⟩,rfl⟩)
  · exact hasSum_sum_of_ne_finset_zero (fun _ hn => ite_eq_right hn)

def bad (a : ℕ) (B : ℤ) := {p ∈ Nat.primesLE (ceiling a) |
  Cutoff.lower (small a) < p ∧ (B:ZMod p) = 0}

theorem bad_primes (a : ℕ) (B : ℤ) : primes (bad a B) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

theorem good_primes (a : ℕ) (B Δ : ℤ) : primes (splitters a B Δ) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

theorem bad_card (hB : B ≠ 0) (hh : B.natAbs ≤ 2^(2^(K*a))) : #(bad a B) ≤ 2^(K*a) := by
  have hd (p : ℕ) (hp : p ∈ bad a B) : p^(1:ℕ) ∣ B.natAbs := by
    rw [pow_one]
    have he : (B:ZMod p) = 0 := (mem_filter.mp hp).2.2
    simpa using (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp he))
  simpa using IntegralDet.combined_bound (f := fun _ => 1) (bad_primes a B)
    hd (Int.natAbs_pos.mpr hB) hh

theorem bad_cost (ha : 1000000 ≤ a) (hk : K ≤ a)
    (hB : B ≠ 0) (hh : B.natAbs ≤ 2^(2^(K*a))) : Sieve.total (bad a B) ≤ 1 := by
  let t := Cutoff.lower (small a)
  have hp : 0 < t := by unfold t Cutoff.lower;positivity
  have hc : #(bad a B) ≤ t := by
    refine (bad_card hB hh).trans (Nat.pow_le_pow_right (by decide) ?_)
    have hg := dominates ha
    rw [mul_comm 2,pow_mul,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have ht : (0:ℝ) < t := by positivity
  calc
    Sieve.total (bad a B) ≤ ∑ _ ∈ bad a B, (t:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp'
      exact inv_anti₀ ht (Nat.cast_le.mpr (mem_filter.mp hp').2.1.le)
    _ = #(bad a B) * (t:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1 := by rw [← div_eq_mul_inv,div_le_iff₀ ht,one_mul];exact_mod_cast hc

def Detects (χ : DirichletCharacter ℂ m) (Δ : ℤ) :=
  ∀ p : Nat.Primes, 2 < (p:ℕ) → ¬ IsSquare (Δ:ZMod (p:ℕ)) → coeff χ p = -1

def Characters := ∀ Δ : ℤ, Δ ≠ 0 →
  ∃ χ : DirichletCharacter ℂ (8*Δ.natAbs), Detects χ Δ

theorem middle (hd : Detects χ Δ)
    (hp : Cutoff.lower (small a) < (p:ℕ)) (hu : (p:ℕ) ≤ ceiling a)
    (he : coeff χ p ≠ -1) :
    (p:ℕ) ∈ bad a B ∨ (p:ℕ) ∈ splitters a B Δ := by
  have hp' := Nat.mem_primesLE.mpr ⟨hu,p.prop⟩
  by_cases hz : (B:ZMod (p:ℕ)) = 0
  · exact Or.inl (mem_filter.mpr ⟨hp',hp,hz⟩)
  · have h₂ : 2 ≤ Cutoff.lower (small a) := Nat.le_self_pow (by positivity) _
    exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hp',hz⟩,Classical.byContradiction fun hs =>
      he (hd p (h₂.trans_lt hp) hs)⟩)

theorem point (B : ℤ) (hd : Detects χ Δ) (ha : 60 ≤ small a) (p : Nat.Primes) :
    paired χ (x (small a)) (y (small a)) p ≤
      2 * (((R (small a))⁻¹*weight (x (small a)) p +
        (R (small a))⁻¹*weight (x (small a)/2) p) +
        onSet (bad a B) p + onSet (splitters a B Δ) p) := by
  let b := small a
  have hx := xpos b
  have hl : 0 ≤ (R b)⁻¹*weight (x b) p :=
    mul_nonneg (inv_nonneg.mpr (pos b).le) (weight_nn _ _)
  have hu : 0 ≤ (R b)⁻¹*weight (x b/2) p :=
    mul_nonneg (inv_nonneg.mpr (pos b).le) (weight_nn _ _)
  have h₁ := on_nonneg (bad a B) p
  have h₂ := on_nonneg (splitters a B Δ) p
  unfold paired
  change (1+coeff χ p) * (weight (x b) p - weight (y b) p) ≤
    2 * (((R b)⁻¹*weight (x b) p + (R b)⁻¹*weight (x b/2) p) +
        onSet (bad a B) p + onSet (splitters a B Δ) p)
  by_cases hc : coeff χ p = -1
  · rw [hc,add_neg_cancel,zero_mul]
    linarith
  refine (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp (coeff_bound χ p)).2] : 1 + coeff χ p ≤ 2)
    (sub_nonneg.mpr (decreasing (xy b) p))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hp : (p:ℕ) ≤ Cutoff.lower b
  · linarith [bottom hp]
  by_cases ht : (p:ℕ) ≤ upper b
  · have hw := (sub_le_self _ (weight_nn (y b) p)).trans (w_le hx.le p)
    rcases middle (B := B) hd (lt_of_not_ge hp) ht hc with he|he
    · rw [show onSet (bad a B) p = _ from ite_eq_left he]
      linarith
    · rw [show onSet (splitters a B Δ) p = _ from ite_eq_left he]
      linarith
  · linarith [top (b := b) ha (not_le.mp ht).le]

theorem upper_bound (B : ℤ) (hd : Detects χ Δ) (ha : 60 ≤ small a) :
    combined χ (x (small a)) (y (small a)) ≤
      2 * (((R (small a))⁻¹*W (x (small a)) +
        (R (small a))⁻¹*W (x (small a)/2)) +
        Sieve.total (bad a B) + Sieve.total (splitters a B Δ)) := by
  have hx := xpos (small a)
  have hy := ypos (small a)
  exact hasSum_le (point B hd ha) (has_paired χ hx hy)
    (((((ws hx).hasSum.mul_left _).add ((ws (half_pos hx)).hasSum.mul_left _)).add
      (has_on (bad_primes a B))).add (has_on (good_primes a B Δ)) |>.mul_left 2)

theorem conductor (ha : 1000000 ≤ a) (hd : Δ.natAbs ≤ 2^(2^(K*a))) :
    8*Δ.natAbs ≤ 2^(2^((K+1)*a)) := by
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  rw [show (8:ℕ)=2^3 from rfl, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : 1 ≤ 2^(K*a) := Nat.one_le_pow _ _ (by decide)
  have h₂ := Scales.j_dom (by omega : 60 ≤ a)
  rw [add_mul,one_mul,pow_add]
  nlinarith

theorem mass (h : Input) (hc : Characters) : SplitMass := by
  intro M K
  obtain ⟨δ,hδ⟩ := suitable (K+1)
  filter_upwards [eventually_ge_atTop (1000000:ℕ),eventually_ge_atTop K,
    small_limit.eventually (ready M hδ.1)] with a ha hk hr
  intro B Δ hB hΔ hb hd
  obtain ⟨χ,he⟩ := hc Δ hΔ
  have hn := Int.natAbs_pos.mpr hΔ
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  have hg := gain χ h (by omega) (conductor ha hd) hδ (xpos (small a)) (xy _)
    hr.small (size _)
  have hu := upper_bound B he hr.big
  have hv := bad_cost ha hk hB hb
  linarith only [hg,hu,hv,hr.left,hr.right,hr.enough]

theorem target_of_characters (h : Input) (hc : Characters) :
    Bounty.Statement :=
  Linked.target_of_splitting (mass h hc)

end

end PrimeMass
end Bounty

/-!
# Quadratic characters from Jacobi symbols

Use the periodicity theorem in the right argument of the Jacobi
symbol. Restrict to units modulo eight times the absolute value of
the discriminant, so that all representatives in use are odd.
-/

namespace Bounty

open PrimeMass Euler LogEst
namespace Symbol

noncomputable section
open Classical

variable {Δ : ℤ} {m n : ℕ}

theorem even_modulus (Δ : ℤ) : 2 ∣ 8*Δ.natAbs := dvd_mul_of_dvd_left (by decide) _

theorem odd (Δ : ℤ) (hn : n.Coprime (8*Δ.natAbs)) : Odd n :=
  (hn.of_dvd_right (even_modulus Δ)).odd_of_right

theorem reduce (Δ : ℤ) (hn : Odd n) :
    jacobiSym Δ (n % (8*Δ.natAbs)) = jacobiSym Δ n := by
  have ho : Odd (n % (8*Δ.natAbs)) := by
    rw [Nat.odd_iff,Nat.mod_mod_of_dvd _ (even_modulus Δ)]
    exact Nat.odd_iff.mp hn
  have hd : 4 * Δ.natAbs ∣ 8 * Δ.natAbs :=
    Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) _
  rw [jacobiSym.mod_right Δ ho,Nat.mod_mod_of_dvd _ hd]
  exact (jacobiSym.mod_right Δ hn).symm

theorem odd_val (h : Δ ≠ 0) {z : ZMod (8*Δ.natAbs)} (hz : IsUnit z) : Odd z.val := by
  have hp := Int.natAbs_pos.mpr h
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  exact odd Δ ((ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val]))

def val (Δ : ℤ) (z : ZMod (8*Δ.natAbs)) : ℂ :=
  if IsUnit z then (jacobiSym Δ z.val:ℂ) else 0

theorem val_one (h : Δ ≠ 0) : val Δ 1 = 1 := by
  have hp := Int.natAbs_pos.mpr h
  let _ : Fact (1 < 8*Δ.natAbs) := ⟨by omega⟩
  rw [val,ite_eq_left isUnit_one,ZMod.val_one,jacobiSym.one_right,Int.cast_one]

theorem val_mul (h : Δ ≠ 0) (z w : ZMod (8*Δ.natAbs)) :
    val Δ (z*w) = val Δ z * val Δ w := by
  by_cases hz : IsUnit z
  · by_cases hw : IsUnit w
    · have hs := odd_val h hz
      have ht := odd_val h hw
      rw [val,ite_eq_left (hz.mul hw),val,ite_eq_left hz,val,ite_eq_left hw,ZMod.val_mul,
        reduce Δ (hs.mul ht),jacobiSym.mul_right' Δ (by obtain ⟨_,he⟩ := hs;omega)
          (by obtain ⟨_,he⟩ := ht;omega),Int.cast_mul]
    · simp [val,IsUnit.mul_iff,hw]
  · simp [val,IsUnit.mul_iff,hz]

def character (h : Δ ≠ 0) : DirichletCharacter ℂ (8*Δ.natAbs) where
  toFun := val Δ
  map_one' := val_one h
  map_mul' := val_mul h
  map_nonunit' := fun _ hh => ite_eq_right hh

theorem char_value (h : Δ ≠ 0) (p : Nat.Primes) (hp : 2 < (p:ℕ))
    (hs : ¬ IsSquare (Δ:ZMod (p:ℕ))) : coeff (character h) p = -1 := by
  let _ : Fact (p:ℕ).Prime := ⟨p.prop⟩
  have hd : (p:ℕ).Coprime (8*Δ.natAbs) := by
    rw [p.prop.coprime_iff_not_dvd,p.prop.dvd_mul]
    rintro (hh|hh)
    · have ht := p.prop.dvd_of_dvd_pow (show (p:ℕ) ∣ 2^3 by exact hh)
      exact (not_lt_of_ge (Nat.le_of_dvd (by decide) ht)) hp
    · have he : ((p:ℕ):ℤ) ∣ Δ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact hh
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
      exact hs (by rw [hz];exact IsSquare.zero)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hd
  have hj := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hs
  change (val Δ (p:ℕ)).re = -1
  rw [val,ite_eq_left hu,ZMod.val_natCast,reduce Δ (p.prop.odd_of_ne_two hp.ne'),hj]
  norm_num

theorem characters : Characters := fun _ h => ⟨character h,char_value h⟩

theorem conclusion (h : Input) : Bounty.Statement :=
  target_of_characters h characters

end

end Symbol
end Bounty

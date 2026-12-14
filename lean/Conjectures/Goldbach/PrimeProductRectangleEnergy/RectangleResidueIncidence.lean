import Mathlib

open Finset
namespace RectangleResidueIncidence

variable (s : ℕ) [Fact s.Prime]

def active (T : Finset (ℤ × ℤ)) (R : Finset (ZMod s)) :=
  T.filter (fun i => ((i.1:ZMod s)*(i.2:ZMod s)) ∈ R)

def witnesses (A : Finset ℤ) (h : ℤ) :=
  (A ×ˢ A).filter (fun z => z.1-z.2=h)

def lifted (T : Finset (ℤ × ℤ)) (A : Finset ℤ) (R : Finset (ZMod s)) :=
  ((active s T R) ×ˢ (A ×ˢ A)).filter (fun z => z.2.1-z.2.2=z.1.2)

def embed (z : (ℤ × ℤ) × (ℤ × ℤ)) :
    (ZMod s × ZMod s) × (ZMod s × ZMod s) :=
  (((z.1.1:ZMod s)⁻¹,(z.2.1:ZMod s)),
    ((z.1.1:ZMod s)*(z.1.2:ZMod s),(z.2.2:ZMod s)))

def points (A B : Finset ℤ) : Finset (ZMod s × ZMod s) :=
  (B.image (fun p : ℤ => (p:ZMod s)⁻¹)) ×ˢ (A.image (fun p : ℤ => (p:ZMod s)))

def lines (A : Finset ℤ) (R : Finset (ZMod s)) : Finset (ZMod s × ZMod s) :=
  R ×ˢ (A.image (fun p : ℤ => (p:ZMod s)))

def inc (A B : Finset ℤ) (R : Finset (ZMod s)) :=
  ((points s A B) ×ˢ (lines s A R)).filter (fun z => z.1.2=z.2.1*z.1.1+z.2.2)


theorem marked_injection (T : Finset (ℤ × ℤ)) (A B : Finset ℤ) (R : Finset (ZMod s))
    (hP : ∀ z∈T, z.1∈B) (h0 : ∀ p∈B,(p:ZMod s) ≠ 0)
    (ha : Set.InjOn (fun x : ℤ => (x:ZMod s)) (↑A : Set ℤ))
    (hb : Set.InjOn (fun x : ℤ => (x:ZMod s)) (↑B : Set ℤ)) :
    (lifted s T A R).card ≤ (inc s A B R).card := by
  apply Finset.card_le_card_of_injOn (embed s)
  · intro z hz
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hT,hA⟩ := Finset.mem_product.mp hp
    obtain ⟨hT,hr⟩ := Finset.mem_filter.mp hT
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hA
    have hzB := hP z.1 hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,hzB,rfl⟩,
        Finset.mem_image.mpr ⟨_,hx,rfl⟩⟩
    · exact Finset.mem_product.mpr ⟨hr,Finset.mem_image.mpr ⟨_,hy,rfl⟩⟩
    · have he' : (z.2.1:ZMod s)-(z.2.2:ZMod s)=(z.1.2:ZMod s) := by
        change z.2.1-z.2.2=z.1.2 at he
        rw [← Int.cast_sub,he]
      change (z.2.1:ZMod s)=((z.1.1:ZMod s)*(z.1.2:ZMod s))*(z.1.1:ZMod s)⁻¹+(z.2.2:ZMod s)
      rw [mul_right_comm, mul_inv_cancel₀ (h0 _ hzB),one_mul]
      exact sub_eq_iff_eq_add.mp he'
  · intro z hz w hw he
    obtain ⟨hzp,hze⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwp,hwe⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp (Finset.mem_product.mp hzp).2
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp (Finset.mem_product.mp hwp).2
    have hpz := hP _ (Finset.mem_filter.mp (Finset.mem_product.mp hzp).1).1
    have hpw := hP _ (Finset.mem_filter.mp (Finset.mem_product.mp hwp).1).1
    have eP : z.1.1 = w.1.1 := hb hpz hpw (inv_injective (congrArg (fun u => u.1.1) he))
    have eX : z.2.1 = w.2.1 := ha ha₁ hb₁ (congrArg (fun u => u.1.2) he)
    have eY : z.2.2 = w.2.2 := ha ha₂ hb₂ (congrArg (fun u => u.2.2) he)
    have eH : z.1.2 = w.1.2 := by
      change z.2.1-z.2.2=z.1.2 at hze
      change w.2.1-w.2.2=w.1.2 at hwe
      omega
    exact Prod.ext (Prod.ext eP eH) (Prod.ext eX eY)

theorem lift_card (T : Finset (ℤ × ℤ)) (A : Finset ℤ) (R : Finset (ZMod s)) :
    (lifted s T A R).card = ∑ t ∈ active s T R, (witnesses A t.2).card := by
  simp only [lifted,witnesses,Finset.card_filter,Finset.sum_product]

theorem layer_lower (T : Finset (ℤ × ℤ)) (A B : Finset ℤ) (R : Finset (ZMod s))
    (k : ℕ) (hP : ∀ z∈T, z.1∈B) (h0 : ∀ p∈B,(p:ZMod s) ≠ 0)
    (ha : Set.InjOn (fun x : ℤ => (x:ZMod s)) (↑A : Set ℤ))
    (hb : Set.InjOn (fun x : ℤ => (x:ZMod s)) (↑B : Set ℤ))
    (hk : ∀ i∈T,k≤(witnesses A i.2).card) :
    (active s T R).card*k ≤ (inc s A B R).card := by
  refine le_trans ?_ (marked_injection s T A B R hP h0 ha hb)
  rw [lift_card]
  calc
    _ = ∑ _t ∈ active s T R,k := by simp
    _ ≤ _ := Finset.sum_le_sum (fun t ht => hk t (Finset.mem_filter.mp ht).1)


theorem balance_branches {M C N m k W E T : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hbal : T^3*N^3*k^3=M^7*C)
    (h : (N*m)^6*k^3*T^2≤M^14*W*C*E ∨ N^3*m^6≤M^7*W*E*T) :
    N^12*k^3*m^18≤M^28*W^3*C*E^3 := by
  have hh : N^3*m^6≤M^7*W*E*T := by
    rcases h with hp|hq
    · apply le_of_mul_le_mul_right _ (by positivity : 0 < M^7*C)
      calc
        _ = ((N*m)^6*k^3*T^2)*T := by rw [←hbal]; ring
        _ ≤ (M^14*W*C*E)*T := mul_le_mul_of_nonneg_right hp hT
        _ = _ := by ring
    · exact hq
  have hpow := pow_le_pow_left₀ (by positivity : 0≤N^3*m^6) hh 3
  calc
    _ = (N^3*m^6)^3*(N^3*k^3) := by ring
    _ ≤ (M^7*W*E*T)^3*(N^3*k^3) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (M^21*W^3*E^3)*(T^3*N^3*k^3) := by ring
    _ = _ := by rw [hbal]; ring

theorem layer_new_exponent {e g u v n a b : ℝ}
    (hUV : u+v=2*g) (hu : u≤g)
    (hE : e≤1+n+a+b) (hA : n+3*a≤1+u)
    (hC : n+b≤(11-g)/2)
    (hNew : 12*n+3*a+18*b≤28+3*v+(11-g)/2+3*e) :
    18*e≤77+7*g := by linarith

theorem balance105 {e g : ℝ}
    (hProjective : e≤23/3-(2/3)*g)
    (hNew : 18*e≤77+7*g) : e≤105/19 := by linarith

theorem gap_and_epsilon :
    (105:ℚ)/19-(11/2)=1/38 ∧
      (2*((105:ℚ)/19-11/2))*(3/25)=3/475 := by norm_num

end RectangleResidueIncidence

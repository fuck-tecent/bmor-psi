import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.ScreenFibres

/-! Fine grid, lower count. At each third label z choose a separate gcd
class of the other labels. Working modulo z/g pays for the common divisor
g in the multiplicity of a dependent pair of lifts. -/

namespace Worst23
open Finset WnqmGoldbach19

def products (H : ℕ) (S : Finset ℕ) :=
  (Icc 1 H ×ˢ S).image fun p => p.1 * p.2

def pairs (z : ℕ) (P : Finset ℕ) :=
  (P ×ˢ P).filter fun p => p.2 < p.1 ∧ z ∣ p.1 - p.2

/-- The pigeonhole argument is local to the chosen third mark, so no
iteration or global selection of a common divisor is necessary. -/
theorem gcd_class (S : Finset ℕ) {z : ℕ} (hz : 0 < z) :
    ∃ g ∈ z.divisors, ∃ T ⊆ S, S.card ≤ z.divisors.card*T.card ∧
      ∀ s ∈ T, s.gcd z = g := by
  let f (s : ℕ) := s.gcd z
  let T (g : ℕ) := S.filter fun s => f s = g
  have hm (s : ℕ) (_ : s ∈ S) : f s ∈ z.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hz.ne'⟩
  obtain ⟨g,hg,hmax⟩ := exists_max_image z.divisors (fun g => (T g).card)
    ⟨z,Nat.mem_divisors.mpr ⟨dvd_refl _,hz.ne'⟩⟩
  refine ⟨g,hg,T g,filter_subset ..,?_,fun _ hs => (mem_filter.mp hs).2⟩
  calc
    _ = ∑ d ∈ z.divisors, (T d).card := card_eq_sum_card_fiberwise (f:=f) hm
    _ ≤ ∑ _d ∈ z.divisors, (T g).card := sum_le_sum hmax
    _ = _ := by simp

theorem products_size (H : ℕ) (S : Finset ℕ) {τ : ℕ}
    (hs : ∀ s ∈ S, 0 < s) (hb : ∀ n ∈ products H S, n.divisors.card ≤ τ) :
    H*S.card ≤ (products H S).card*τ := by
  let E := Icc 1 H ×ˢ S
  let f (p : ℕ × ℕ) := p.1*p.2
  have hm (p) (hp : p ∈ E) : f p ∈ products H S := mem_image_of_mem f hp
  have hn (n) (h : n ∈ products H S) : 0 < n := by
    obtain ⟨⟨a,s⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hs'⟩ := mem_product.mp hp
    exact Nat.mul_pos (mem_Icc.mp ha).1 (hs s hs')
  calc
    _ = E.card := by simp [E]
    _ = ∑ n ∈ products H S, (E.filter fun p => f p = n).card :=
      card_eq_sum_card_fiberwise (f:=f) hm
    _ ≤ ∑ _n ∈ products H S, τ := sum_le_sum fun n h =>
      (Boxes.screen_long_fibre E n (hn n h)).trans (hb n h)
    _ = _ := by simp

private theorem collision_sq (P : Finset ℕ) (q : ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ P, f x < q) :
    P.card^2 ≤ q * ((P ×ˢ P).filter fun p => f p.1 = f p.2).card := by
  let E := (P ×ˢ P).filter fun p => f p.1 = f p.2
  let V (i : ℕ) := P.filter fun x => f x = i
  have h1 : P.card = ∑ i ∈ range q, (V i).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun x hx => mem_range.mpr (hf x hx))
  have h2 : E.card = ∑ i ∈ range q, (V i).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=E) (t:=range q) (f:=fun p => f p.1)
      (fun p hp => mem_range.mpr (hf p.1 (mem_product.mp (mem_filter.mp hp).1).1))]
    refine sum_congr rfl fun i _ => ?_
    have he : (E.filter fun p => f p.1 = i) = V i ×ˢ V i := by
      ext p
      simp only [E,V,mem_filter,mem_product]
      grind
    rw [he,card_product,sq]
  have hc : ((∑ i ∈ range q, ((V i).card:ℝ)))^2 ≤
      ((range q).card:ℝ) * ∑ i ∈ range q, ((V i).card:ℝ)^2 := sq_sum_le_card_mul_sum_sq
  rw [card_range] at hc
  change P.card^2 ≤ q*E.card
  rw [h1,h2]
  exact_mod_cast hc

/-- No hidden diagonal: on `P` made of multiples of g, the comparison
uses `z/g` residue classes and counts only strictly decreasing pairs. -/
theorem pairs_lower {P : Finset ℕ} {g z : ℕ} (hz : 0 < z) (hg : g ∣ z)
    (hp : ∀ x ∈ P, g ∣ x) :
    P.card^2 ≤ (z/g) * (P.card + 2 * (pairs z P).card) := by
  let f (x : ℕ) := (x/g) % (z/g)
  have hq : 0 < z/g := Nat.div_pos (Nat.le_of_dvd hz hg) (Nat.pos_of_dvd_of_pos hg hz)
  have hmem {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (hlt : y < x) (he : f x = f y) :
      (x,y) ∈ pairs z P := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hlt,?_⟩
    have h := (Nat.modEq_iff_dvd' (Nat.div_le_div_right hlt.le (c:=g))).mp he.symm
    have h' := mul_dvd_mul_left g h
    rwa [Nat.mul_sub, Nat.mul_div_cancel' hg, Nat.mul_div_cancel' (hp _ hx),
      Nat.mul_div_cancel' (hp _ hy)] at h'
  have hsub : ((P ×ˢ P).filter fun p => f p.1 = f p.2) ⊆
      P.diag ∪ (pairs z P ∪ (pairs z P).image Prod.swap) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hm,he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    rcases lt_trichotomy y x with h|h|h
    · exact mem_union_right _ (mem_union_left _ (hmem hx hy h he))
    · exact mem_union_left _ (mem_diag.mpr ⟨hx,h.symm⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,x),hmem hy hx h he.symm,rfl⟩))
  apply (collision_sq P (z/g) f (fun _ _ => Nat.mod_lt _ hq)).trans
  apply Nat.mul_le_mul_left
  apply (card_le_card hsub).trans
  apply (card_union_le ..).trans
  rw [diag_card,two_mul]
  exact Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _

/-- Construct the coefficient on the modulus label. No coprimality of the
two factors representing either product is required. -/
theorem get_record {z H C : ℕ} {S : Finset ℕ} (hz : 0 < z)
    (hs : ∀ s ∈ S, s ≤ C*z) {p : ℕ × ℕ} (hp : p ∈ pairs z (products H S)) :
    ∃ a ∈ Icc 1 H, ∃ b ∈ Icc 1 H, ∃ s ∈ S, ∃ t ∈ S, ∃ f ∈ Icc 1 (C*H),
      p = (a*s,b*t) ∧ a*s = b*t+f*z := by
  rcases p with ⟨u,v⟩
  obtain ⟨huv,hlt,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨⟨a,s⟩,ha,hus⟩ := mem_image.mp hu
  obtain ⟨⟨b,t⟩,hb,hvt⟩ := mem_image.mp hv
  obtain ⟨ha,hs'⟩ := mem_product.mp ha
  obtain ⟨hb,ht⟩ := mem_product.mp hb
  change a*s = u at hus
  change b*t = v at hvt
  change v < u at hlt
  change z ∣ u-v at hd
  obtain ⟨f,hf⟩ := hd
  rw [mul_comm z] at hf
  have he : u = v+f*z := by omega
  have hfp : 0 < f := Nat.pos_of_ne_zero fun hn => by rw [hn,zero_mul] at he; omega
  have hbnd : f*z ≤ C*H*z := calc
    _ ≤ u := by omega
    _ = a*s := hus.symm
    _ ≤ H*(C*z) := Nat.mul_le_mul (mem_Icc.mp ha).2 (hs s hs')
    _ = _ := by ring
  refine ⟨a,ha,b,hb,s,hs',t,ht,f,mem_Icc.mpr ⟨hfp,Nat.le_of_mul_le_mul_right hbnd hz⟩,?_⟩
  rw [hus,hvt]
  exact ⟨rfl,he⟩


end Worst23

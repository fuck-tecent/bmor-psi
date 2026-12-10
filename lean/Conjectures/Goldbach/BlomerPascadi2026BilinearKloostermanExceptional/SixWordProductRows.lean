import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.RingPacketTransfer
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordRelations

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

def modulusHom {q d : ℕ} (h : d ∣ q) : SL(2,ZMod q) →* SL(2,ZMod d) := SpecialLinearGroup.map (ZMod.castHom h (ZMod d))

theorem modulus_hom_trans {c D d : ℕ} (h1 : D ∣ c) (h2 : d ∣ D) :
    (modulusHom h2).comp (modulusHom h1)=modulusHom (h2.trans h1) := by
  simp only [modulusHom,SpecialLinearGroup.map_comp_map,ZMod.castHom_comp]

noncomputable def reductionSection {c d : ℕ} (hd : d ∣ c) (u : (modulusHom hd).range) : SL(2,ZMod c) :=
  ((modulusHom hd).rangeRestrict_surjective u).choose

theorem reduction_section_spec {c d : ℕ} (hd : d ∣ c) (u : (modulusHom hd).range) :
    (modulusHom hd).rangeRestrict (reductionSection hd u)=u :=
  ((modulusHom hd).rangeRestrict_surjective u).choose_spec

theorem modulus_image_card {c d : ℕ} [NeZero d] (hd : d ∣ c) :
    Nat.card (modulusHom hd).range ≤ d^3*d.divisors.card :=
  (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun g => g∈(modulusHom hd).range))).trans (special_linear_card d)

theorem reduction_kernel_rank {r e d : ℕ} [NeZero r] [NeZero e] [NeZero d]
    [Fintype (RingLine (ZMod (r*(e*d))))] [DecidableEq (RingLine (ZMod (r*(e*d))))]
    (hc : r.Coprime (e*d)) (hed : e ∣ d) (hd : d ∣ r*(e*d)) [(Fintype ((modulusHom hd).rangeRestrict.ker))] :
    (flatCoefficients (fun h : (modulusHom hd).rangeRestrict.ker => ringMatrixAction (r*(e*d)) h.val)).rank ≤
      (r*r.divisors.card)^2*(e^2*e.divisors.card) := by
  classical
  let H := (modulusHom hd).rangeRestrict.ker
  let g (h : H) := h.val⁻¹
  have hg (h : H) : principalReduction e d (SpecialLinearGroup.map (largeReduction r (e*d)) (g h))=1 := by
    let h₁ : e*d ∣ r*(e*d) := dvd_mul_left _ _
    let h₂ : d ∣ e*d := dvd_mul_left _ _
    have he : (modulusHom hd) h.val=1 := congrArg Subtype.val (show (modulusHom hd).rangeRestrict h.val=1 from h.property)
    change ((modulusHom h₂).comp (modulusHom h₁)) h.val⁻¹=1
    rw [modulus_hom_trans,map_inv,he,inv_one]
  have he : flatCoefficients (fun h : H => ringMatrixAction (r*(e*d)) h.val)=motionColumns g := by
    ext xy h
    simp only [flatCoefficients,motionColumns,g,ringMatrixAction,matrix_action_apply,ringHilbert,permutation_hilbert_matrix]
    by_cases hxy : h.val⁻¹ • xy.1 = xy.2 <;> simp [hxy]
  rw [he]
  exact composite_motion_rank hc hed g hg

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

def rightSection {A B : Type*} [DecidableEq A] [DecidableEq B] (s : Finset (A × B)) (a : A) : Finset B :=
  (s.filter fun u => u.1=a).image Prod.snd

theorem mem_right_section {A B : Type*} [DecidableEq A] [DecidableEq B] {s : Finset (A × B)} {a : A} {b : B} :
    b ∈ rightSection s a ↔ (a,b) ∈ s := by
  constructor
  · intro h
    obtain ⟨u,hu,hub⟩ := Finset.mem_image.mp h
    obtain ⟨hus,hua⟩ := Finset.mem_filter.mp hu
    rwa [← hua,← hub,Prod.mk.eta]
  · intro h
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem card_by_right_sections {A B : Type*} [DecidableEq A] [DecidableEq B] (s : Finset (A × B))
    (D E : ℝ) (hD : ((s.image Prod.fst).card : ℝ) ≤ D) (hE : 0 ≤ E)
    (hrow : ∀ a ∈ s.image Prod.fst, ((rightSection s a).card : ℝ) ≤ E) : (s.card : ℝ) ≤ D*E := by
  let I := s.image Prod.fst
  have hf (a : A) : (s.filter fun u => u.1=a).card = (rightSection s a).card := by
    symm
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  have hcnt : (s.card : ℝ) = ∑ a ∈ I, ((s.filter fun u => u.1=a).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun u hu => Finset.mem_image_of_mem Prod.fst hu) :
      s.card = ∑ a ∈ I,(s.filter fun u => u.1=a).card)
  calc
    _ = ∑ a ∈ I, ((rightSection s a).card : ℝ) := by simpa only [hf] using hcnt
    _ ≤ ∑ _a ∈ I, E := Finset.sum_le_sum (fun a ha => hrow a ha)
    _ = (I.card : ℝ)*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hE

theorem card_by_projections {A B : Type*} [DecidableEq A] [DecidableEq B] (s : Finset (A × B)) :
    s.card ≤ (s.image Prod.fst).card*(s.image Prod.snd).card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card (fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx,Finset.mem_image_of_mem Prod.snd hx⟩)

theorem six_level_reductions {q d : ℕ} [NeZero q] (hdq : d ∣ q) (γ : ZMod q) (hγ : γ^2=1)
    (z : SixShifts) (hz : sixConditions q γ z) (he : q.gcd (1-z.2.1.1*z.2.1.2).natAbs = d) :
    (z.1.1*z.1.2 : ℤ) ≡ 1 [ZMOD d] ∧ d.Coprime z.2.1.1.natAbs ∧
      (z.2.1.1 : ZMod d) = ZMod.castHom hdq (ZMod d) γ * (z.1.2 : ZMod d) := by
  let π := ZMod.castHom hdq (ZMod d)
  have hd : (d : ℤ) ∣ 1-z.2.1.1*z.2.1.2 := Int.natCast_dvd.mpr (he ▸ Nat.gcd_dvd_right q (1-z.2.1.1*z.2.1.2).natAbs)
  have hzero : (1:ZMod d)-(z.2.1.1:ZMod d)*(z.2.1.2:ZMod d)=0 := by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  have hunit : IsUnit (π γ) := by
    apply isUnit_of_mul_isUnit_left (y := π γ)
    rw [← sq,← map_pow,hγ,map_one]
    exact isUnit_one
  obtain ⟨hp,_,hr⟩ := hz
  have hpr := congrArg π hp
  have hrr := congrArg π hr
  simp only [map_sub,map_one,map_intCast,map_mul,map_add,hzero,mul_zero,zero_add] at hpr hrr
  have hprod : (z.1.1:ZMod d)*(z.1.2:ZMod d)=1 := by
    apply sub_eq_zero.mp
    apply hunit.mul_right_inj.mp
    rw [← hpr,mul_zero]
  refine ⟨(ZMod.intCast_eq_intCast_iff ..).mp (by simpa only [Int.cast_mul,Int.cast_one] using hprod),?_,hrr⟩
  rw [← he]
  exact six_factor_gcd z.2.1

theorem six_outer_linear {q : ℕ} (γ : ZMod q) {u v w w' : ShiftPair}
    (h : sixConditions q γ (u,v,w)) (h' : sixConditions q γ (u,v,w')) :
    w.1*(1-v.1*v.2) ≡ w'.1*(1-v.1*v.2) [ZMOD q] ∧
    w.2*(1-v.1*v.2) ≡ w'.2*(1-v.1*v.2) [ZMOD q] := by
  obtain ⟨_,hl,hr⟩ := h
  obtain ⟨_,hl',hr'⟩ := h'
  constructor
  · apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast
    exact add_right_cancel (hl.trans hl'.symm)
  · apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast
    exact add_right_cancel (hr.trans hr'.symm)

theorem six_middle_product {q : ℕ} (γ : ZMod q) {u v v' w w' : ShiftPair}
    (h : sixConditions q γ (u,v,w)) (h' : sixConditions q γ (u,v',w')) :
    v.1*v.2 ≡ v'.1*v'.2 [ZMOD q] := by
  have he := h.1.trans h'.1.symm
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  push_cast
  exact sub_right_inj.mp he

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem residue_class_size_real (q H : ℕ) (s : Finset ℤ) (hs : s ⊆ symmetricInterval H)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD q]) : (s.card : ℝ) ≤ 1+2*H/q := by
  have h : (s.card : ℝ) ≤ ((2*H/q : ℕ):ℝ)+1 := by exact_mod_cast same_class_card q H s hs hc
  have hh := Nat.cast_div_le (m := 2*H) (n := q) (α := ℝ)
  push_cast at hh
  linarith

theorem nonzero_product_pairs_real (q H B : ℕ) (s : Finset (ℤ × ℤ))
    (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B)
    (hs : ∀ u ∈ s, u.1 ∈ symmetricInterval H ∧ u.2 ∈ symmetricInterval H ∧ u.1*u.2 ≠ 0)
    (hc : ∀ u ∈ s, ∀ v ∈ s, (u.1*u.2) ≡ (v.1*v.2) [ZMOD q]) :
    (s.card : ℝ) ≤ (2*(B : ℝ))*(1+2*(H:ℝ)^2/q) := by
  have h : (s.card : ℝ) ≤ (((2*H^2/q:ℕ):ℝ)+1)*(2*(B:ℝ)) := by exact_mod_cast nonzero_product_pairs q H B s hB hs hc
  have hh := Nat.cast_div_le (m := 2*H^2) (n := q) (α := ℝ)
  push_cast at hh
  calc
    _ ≤ _ := h
    _ ≤ (2*(H:ℝ)^2/q+1)*(2*(B:ℝ)) := by gcongr
    _ = _ := by ring

theorem linear_congruence_size_real (q H : ℕ) (hq : 0 < q) (z : ℤ) (s : Finset ℤ)
    (hs : s ⊆ symmetricInterval H) (hc : ∀ x ∈ s, ∀ y ∈ s, (x*z) ≡ (y*z) [ZMOD q]) :
    (s.card : ℝ) ≤ 1+2*(H : ℝ)*(q.gcd z.natAbs)/q := by
  let g := q.gcd z.natAbs
  let e := q/g
  have heg : e*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hc' (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∈ s) : x ≡ y [ZMOD e] := by
    have h := (hc x hx y hy).cancel_right_div_gcd (by exact_mod_cast hq)
    simpa only [e,g,Int.natCast_ediv,Int.gcd,Int.natAbs_natCast] using h
  have he : 0 < (e:ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hq)
  have hg : 0 < (g:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left z.natAbs hq
  have he' : (e:ℝ)*g=q := by exact_mod_cast heg
  apply (residue_class_size_real e H s hs hc').trans_eq
  change 1+2*(H:ℝ)/e = 1+2*(H:ℝ)*g/q
  rw [← he']; field_simp

/-- Row count when a product is fixed modulo q and its first coordinate is in
a primitive class modulo d. The estimate is useful for large d. -/
theorem restricted_product_rows (q d H : ℕ) (hq : 0 < q) (hdq : d ∣ q) (hH : H ≤ q)
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, u.1 ∈ symmetricInterval H ∧ u.2 ∈ symmetricInterval H)
    (hu : ∀ u ∈ s, d.Coprime u.1.natAbs)
    (hclass : ∀ u ∈ s, ∀ v ∈ s, u.1 ≡ v.1 [ZMOD d])
    (hprod : ∀ u ∈ s, ∀ v ∈ s, u.1*u.2 ≡ v.1*v.2 [ZMOD q]) :
    (s.card : ℝ) ≤ 1+(2+6*(q.divisors.card:ℝ))*(H:ℝ)/d := by
  let X := s.image Prod.fst
  let row (x : ℤ) := s.filter fun u => u.1=x
  have hxbox : X ⊆ symmetricInterval H := by
    intro x hx; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; exact (hs _ hu).1
  have hxunit (x : ℤ) (hx : x ∈ X) : d.Coprime x.natAbs := by
    obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hx; exact hu _ h
  have hxclass (x : ℤ) (hx : x ∈ X) (y : ℤ) (hy : y ∈ X) : x ≡ y [ZMOD d] := by
    obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,h',rfl⟩ := Finset.mem_image.mp hy; exact hclass _ h _ h'
  have hrow (x : ℤ) : ((row x).card : ℝ) ≤ 1+2*(H:ℝ)*(q.gcd x.natAbs)/q := by
    let Y := (row x).image Prod.snd
    have hi : Set.InjOn Prod.snd (↑(row x) : Set (ℤ × ℤ)) := by
      intro u h v h' he
      exact Prod.ext ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm) he
    rw [← Finset.card_image_of_injOn hi]
    apply linear_congruence_size_real q H hq x Y
    · intro y hy; obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hy; exact (hs _ (Finset.mem_filter.mp h).1).2
    · intro y hy z hz
      obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v,h',rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
      obtain ⟨hn,he'⟩ := Finset.mem_filter.mp h'
      have hh := hprod u hm v hn
      rw [he,he'] at hh
      simpa only [mul_comm x] using hh
  have hcnt : (s.card : ℝ) = ∑ x ∈ X, ((row x).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun u hu => Finset.mem_image_of_mem Prod.fst hu) : s.card = ∑ x ∈ X, (row x).card)
  have htot : (∑ x ∈ X, (q.gcd x.natAbs : ℝ)) ≤ (q.divisors.card : ℝ)*(3*((q/d:ℕ):ℝ)) := by
    exact_mod_cast primitive_class_gcd_sum q d H hq hdq hH X hxbox hxunit hxclass
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hdR : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hdq hq
  have hquot : ((q/d:ℕ):ℝ) = (q:ℝ)/d := Nat.cast_div hdq (by positivity)
  have hsum : (∑ x ∈ X, (1+2*(H:ℝ)*(q.gcd x.natAbs)/q)) =
      X.card + (2*(H:ℝ)/q)*∑ x ∈ X, (q.gcd x.natAbs : ℝ) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  calc
    _ ≤ ∑ x ∈ X, (1+2*(H:ℝ)*(q.gcd x.natAbs)/q) := hcnt.trans_le (Finset.sum_le_sum (fun x _ => hrow x))
    _ = _ := hsum
    _ ≤ (1+2*(H:ℝ)/d)+(2*(H:ℝ)/q)*((q.divisors.card:ℝ)*(3*((q/d:ℕ):ℝ))) := by
      exact add_le_add (residue_class_size_real d H X hxbox hxclass) (mul_le_mul_of_nonneg_left htot (by positivity))
    _ = _ := by rw [hquot]; field_simp; ring

end BlomerPascadiResearch

end

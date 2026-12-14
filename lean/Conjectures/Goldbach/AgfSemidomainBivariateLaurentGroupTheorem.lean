import Mathlib
import Conjectures.Goldbach.LaurentNatTwoIrreducibles

namespace BiLaurentSplit
noncomputable section
abbrev A := MonoidAlgebra ℕ (Multiplicative (ℤ × ℤ))
abbrev B := AddMonoidAlgebra ℕ (ℤ × ℤ)
abbrev C := LaurentPolynomial ℕ

def convertRing : A →+* B where
  toFun x := .ofCoeff x.coeff
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply AddMonoidAlgebra.ext
    ext i
    change (x * y).coeff (Multiplicative.ofAdd i) = _
    rw [MonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    rfl

lemma separate (s : Finset (ℤ × ℤ)) :
    ∃ p : (ℤ × ℤ) →+ ℤ, Set.InjOn p (↑s) := by
  let bad := (s ×ˢ s).image (fun z => (z.2.2 - z.1.2) / (z.1.1 - z.2.1))
  obtain ⟨n, hn⟩ := bad.finite_toSet.exists_notMem
  let p : (ℤ × ℤ) →+ ℤ :=
    { toFun := fun x => n * x.1 + x.2
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  refine ⟨p, ?_⟩
  intro x hx y hy e
  change n * x.1 + x.2 = n * y.1 + y.2 at e
  by_cases h : x.1 = y.1
  · rw [h] at e
    exact Prod.ext h (add_left_cancel e)
  exfalso
  apply hn
  refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
  change (y.2 - x.2) / (x.1 - y.1) = n
  rw [show y.2 - x.2 = n * (x.1 - y.1) by rw [mul_sub]; omega]
  exact Int.mul_ediv_cancel n (sub_ne_zero.mpr h)

def project (p : (ℤ × ℤ) →+ ℤ) : A →+* C :=
  (AddMonoidAlgebra.mapDomainRingHom ℕ p).comp convertRing

lemma mass (p : (ℤ × ℤ) →+ ℤ) (x : A) :
    (project p x).coeff.sum (fun _ c => c) = x.coeff.sum (fun _ c => c) :=
  Finsupp.sum_mapDomain_index (f := p) (s := (convertRing x).coeff)
    (h := fun _ c => c) (fun _ => rfl) (fun _ _ _ => rfl)

lemma liftUnit (p : (ℤ × ℤ) →+ ℤ) (x : A) (h : IsUnit (project p x)) : IsUnit x := by
  let total : C →+* ℕ := AddMonoidAlgebra.liftNCRingHom (RingHom.id ℕ)
    (1 : Multiplicative ℤ →* ℕ) (fun _ _ => Commute.all _ _)
  have ht := Nat.isUnit_iff.mp (h.map total)
  change (project p x).coeff.sum (fun _ c => c * 1) = 1 at ht
  simp only [mul_one, mass] at ht
  obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff _).mp ht
  rw [show x = MonoidAlgebra.of ℕ _ i from MonoidAlgebra.ext hi]
  exact (Group.isUnit i).map _

lemma liftIrred (p : (ℤ × ℤ) →+ ℤ) (x : A) (h : Irreducible (project p x)) :
    Irreducible x := by
  refine ⟨fun hu => h.not_isUnit (hu.map _), ?_⟩
  intro u v huv
  exact (h.isUnit_or_isUnit (by rw [huv, map_mul] :
    project p x = project p u * project p v)).imp (liftUnit p u) (liftUnit p v)

end
end BiLaurentSplit

open BiLaurentSplit

theorem Conjectures.Goldbach.AgfSemidomainBivariateLaurentGroupTheorem : (by
  classical
  exact ∀ f : MonoidAlgebra ℕ (Multiplicative (ℤ × ℤ)),
    2 ≤ f.coeff.support.card →
    4 ≤ f.coeff.sum (fun _ c => c) →
    ∃ g h : MonoidAlgebra ℕ (Multiplicative (ℤ × ℤ)),
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  classical
  intro f hc hw
  let x := convertRing f
  obtain ⟨p, hp⟩ := separate x.coeff.support
  let q := Function.invFunOn p (↑x.coeff.support)
  have hq : ∀ i ∈ x.coeff.support, q (p i) = i := fun _ hi => hp.leftInvOn_invFunOn hi
  have hs : (project p f).coeff.support = x.coeff.support.image p :=
    Finsupp.mapDomain_support_of_injOn x.coeff hp
  have hc' : 1 < (project p f).coeff.support.card := by
    rw [hs, Finset.card_image_of_injOn hp]
    exact hc
  have hw' : 3 < (project p f).coeff.sum (fun _ c => c) := by
    rw [mass]
    exact hw
  obtain ⟨g,h,hg,hh,he⟩ :=
    Conjectures.Goldbach.LaurentNatTwoIrreducibles (project p f) ⟨hw',hc'⟩
  let back : C → A := fun y => .ofCoeff (Finsupp.mapDomain q y.coeff)
  have hr : ∀ y : C, y.coeff.support ⊆ (project p f).coeff.support →
      project p (back y) = y := by
    intro y hy
    apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain p (Finsupp.mapDomain q y.coeff) = y.coeff
    rw [← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hs ▸ hy hj : j ∈ x.coeff.support.image p)
    exact congrArg p (hq i hi)
  have hg' : project p (back g) = g := by
    apply hr
    rw [he, AddMonoidAlgebra.coeff_add]
    intro i hi
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at *
    omega
  have hh' : project p (back h) = h := by
    apply hr
    rw [he, AddMonoidAlgebra.coeff_add]
    intro i hi
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at *
    omega
  refine ⟨back g, back h, liftIrred p _ (by rw [hg']; exact hg),
    liftIrred p _ (by rw [hh']; exact hh), ?_⟩
  apply MonoidAlgebra.ext
  change Finsupp.mapDomain q g.coeff + Finsupp.mapDomain q h.coeff = x.coeff
  rw [← Finsupp.mapDomain_add, ← AddMonoidAlgebra.coeff_add, ← he]
  change Finsupp.mapDomain q (Finsupp.mapDomain p x.coeff) = x.coeff
  rw [← Finsupp.mapDomain_comp]
  exact (Finsupp.mapDomain_congr (g := id) hq).trans Finsupp.mapDomain_id

import Mathlib
open Finset
namespace ChenP3Count
abbrev Triple := ℕ × ℕ × ℕ
def mass (t : Triple) := t.1*t.2.1*t.2.2
def ordered (t : Triple) := t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2
private theorem min_two {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (h : u≤v) :
    (u*v).minFac=u := by
  apply le_antisymm (Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right _ _))
  have h1 := hu.two_le
  have h2 := hv.two_le
  apply (Nat.le_minFac.mpr ?_).resolve_left (by nlinarith [Nat.mul_self_le_mul_self h1])
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact (Nat.prime_dvd_prime_iff_eq hp hu).mp hd ▸ le_rfl
  · exact (Nat.prime_dvd_prime_iff_eq hp hv).mp hd ▸ h

private theorem min_three {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (h : u≤v) (h' : v≤w) : (u*v*w).minFac=u := by
  have hu2 := hu.two_le
  have hv2 := hv.two_le
  have hw2 := hw.two_le
  apply le_antisymm (Nat.minFac_le_of_dvd hu.two_le ((dvd_mul_right u v).trans (dvd_mul_right (u*v) w)))
  apply (Nat.le_minFac.mpr ?_).resolve_left (by
    have hu0 : 1<u*v := by nlinarith [Nat.mul_le_mul hu2 hv2]
    nlinarith [Nat.mul_le_mul hu0 hw2])
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact (Nat.prime_dvd_prime_iff_eq hp hu).mp hd ▸ le_rfl
    · exact (Nat.prime_dvd_prime_iff_eq hp hv).mp hd ▸ h
  · exact (Nat.prime_dvd_prime_iff_eq hp hw).mp hd ▸ (h.trans h')

theorem mass_injective {x y : Triple} (hx : ordered x) (hy : ordered y)
    (he : mass x=mass y) : x=y := by
  rcases x with ⟨u,v,w⟩
  rcases y with ⟨a,b,c⟩
  obtain ⟨hu,hv,hw,huv,hvw⟩ := hx
  obtain ⟨ha,hb,hc,hab,hbc⟩ := hy
  change u*v*w = a*b*c at he
  have h1 : u=a := (min_three hu hv hw huv hvw).symm.trans
    ((congrArg Nat.minFac he).trans (min_three ha hb hc hab hbc))
  subst a
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  have h2 := Nat.eq_of_mul_eq_mul_left hu.pos he
  have h3 : v=b := (min_two hv hw hvw).symm.trans
    ((congrArg Nat.minFac h2).trans (min_two hb hc hbc))
  subst b
  have h4 := Nat.eq_of_mul_eq_mul_left hv.pos h2
  simp [h4]

noncomputable def sifted (X z y:ℕ) : Finset Triple :=
  (((Ico z y).filter Nat.Prime) ×ˢ (((Icc y X).filter Nat.Prime) ×ˢ ((Icc y X).filter Nat.Prime))).filter
    (fun t => t.2.1 ≤ t.2.2 ∧ mass t + 2 ≤ X ∧ (X - mass t).Prime)
theorem info {X z y:ℕ} {t:Triple} (ht:t∈sifted X z y) :
    ordered t ∧ mass t+2≤X ∧ (X-mass t).Prime := by
  obtain ⟨hmem,hl,hu,pr⟩ := mem_filter.mp ht
  obtain ⟨h1,h2,h3⟩ := (by simpa only [mem_product] using hmem : t.1∈(Ico z y).filter Nat.Prime ∧ t.2.1∈(Icc y X).filter Nat.Prime ∧ t.2.2∈(Icc y X).filter Nat.Prime)
  exact ⟨⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2,(mem_filter.mp h3).2,
    ((mem_Ico.mp (mem_filter.mp h1).1).2.le.trans (mem_Icc.mp (mem_filter.mp h2).1).1),hl⟩,hu,pr⟩

theorem exceptional (X z y : ℕ) (hX:0<X) :
  ((sifted X z y).filter (fun t => ¬(mass t).Coprime X)).card ≤ X.primeFactors.card := by
  apply card_le_card_of_injOn (fun t => X-mass t)
  · intro t ht
    obtain ⟨hm,hbad⟩:=mem_filter.mp ht
    obtain ⟨_,h,pr⟩:=info hm
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr,pr.dvd_iff_not_coprime.mpr ?_,hX.ne'⟩
    simpa only [Nat.coprime_self_sub_left (show mass t≤X by omega)] using hbad
  · intro t ht u hu he
    obtain ⟨ot,mt,_⟩ := info (mem_filter.mp ht).1
    obtain ⟨ou,mu,_⟩ := info (mem_filter.mp hu).1
    exact mass_injective ot ou (by change X-mass t=X-mass u at he;omega)

theorem small_output (X z y H : ℕ) :
  ((sifted X z y).filter (fun t => X-mass t < H)).card ≤ H := by
  rw [←card_range H]
  apply card_le_card_of_injOn (fun t => X-mass t)
  · intro t ht;apply mem_range.mpr;simpa only [card_range] using (mem_filter.mp ht).2
  · intro t ht u hu he
    obtain ⟨ot,mt,_⟩ := info (mem_filter.mp ht).1
    obtain ⟨ou,mu,_⟩ := info (mem_filter.mp hu).1
    exact mass_injective ot ou (by change X-mass t=X-mass u at he;omega)

end ChenP3Count

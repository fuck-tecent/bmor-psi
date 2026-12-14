import Conjectures.Goldbach.FctCube15.GoldenRing
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace FctCube15.Golden

section General
variable {T : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]

omit [IsDomain T] [UniqueFactorizationMonoid T] in
private theorem combine {x y u : T} (hx : x=1 ∨ x=u) (hy : y=1 ∨ y=u) :
    ∃ k z : T, (k=1 ∨ k=u) ∧ x*y=k*z^2 := by
  rcases hx with rfl|rfl
  · exact ⟨y,1,hy,by ring⟩
  rcases hy with rfl|rfl
  · exact ⟨x,1,.inr rfl,by ring⟩
  · exact ⟨1,y,.inl rfl,by ring⟩

private def Good (u v x : T) : Prop :=
  ∀ p : T, Prime p → ¬ p ∣ u → ¬ p ∣ v → multiplicity p x % 2=0

private def Extract (u v x : T) : Prop :=
  ∃ a b c z : T, IsUnit a ∧ (b=1 ∨ b=u) ∧ (c=1 ∨ c=v) ∧ x=a*b*c*z^2

private theorem good_left {u v x y : T} (h : Good u v (x*y)) (hc : IsRelPrime x y)
    (hxy : x*y ≠ 0) : Good u v x := by
  intro p hp hu hv
  by_cases hx : p ∣ x
  · have hy : ¬ p ∣ y := fun hy => hp.not_isUnit (hc hx hy)
    have hi := h p hp hu hv
    rwa [multiplicity_mul hp (.of_prime_left hp hxy),
      multiplicity_eq_zero_of_not_dvd hy,add_zero] at hi
  rw [multiplicity_eq_zero_of_not_dvd hx]

private theorem extract {u v : T} (hu : Prime u) (hv : Prime v) (x : T)
    (hx : x ≠ 0) (h : Good u v x) : Extract u v x := by
  induction x using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => contradiction
  | h1 hunit => exact ⟨_,1,1,1,hunit,.inl rfl,.inl rfl,by ring⟩
  | @hpr p i hp =>
    by_cases hi : i % 2 = 0
    · refine ⟨1,1,1,p^(i/2),isUnit_one,.inl rfl,.inl rfl,?_⟩
      rw [← pow_mul,show i/2*2=i by omega]; ring
    have hp' : p ∣ u ∨ p ∣ v := by
      by_contra! h'
      have H := h p hp h'.1 h'.2
      rw [multiplicity_pow_self_of_prime hp] at H
      contradiction
    have he : p^i=p*(p^(i/2))^2 := by
      rw [← pow_mul,← pow_succ',show i/2*2+1=i by omega]
    rcases hp' with hp'|hp'
    · obtain ⟨e,he'⟩ := (hp.irreducible.associated_of_dvd hu.irreducible hp').symm
      exact ⟨_,u,1,p^(i/2),e.isUnit,.inr rfl,.inl rfl,by rw [he,←he']; ring⟩
    · obtain ⟨e,he'⟩ := (hp.irreducible.associated_of_dvd hv.irreducible hp').symm
      exact ⟨_,1,v,p^(i/2),e.isUnit,.inl rfl,.inr rfl,by rw [he,←he']; ring⟩
  | @hcp x y hc ix iy =>
    obtain ⟨a,b,c,z,ha,hb,hc',he⟩ := ix (left_ne_zero_of_mul hx) (good_left h hc hx)
    rw [mul_comm] at h hx
    obtain ⟨e,f,g,w,hh,hf,hg,he'⟩ := iy (left_ne_zero_of_mul hx) (good_left h hc.symm hx)
    obtain ⟨b',s,hb',hs⟩ := combine hb hf
    obtain ⟨c',t,hc'',ht⟩ := combine hc' hg
    refine ⟨a*e,b',c',z*w*s*t,ha.mul hh,hb',hc'',?_⟩
    rw [he,he',show a*b*c*z^2*(e*f*g*w^2)=(a*e)*(b*f)*(c*g)*(z*w)^2 by ring,hs,ht]
    ring

private theorem pair {p a b k d : T} (hp : Prime p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : ¬ p ∣ k) (hd : d ≠ 0) (he : a-b=k*d^2) :
    (multiplicity p a=multiplicity p b ∧ multiplicity p a ≤ 2*multiplicity p d) ∨
    (multiplicity p a=2*multiplicity p d ∧ 2*multiplicity p d ≤ multiplicity p b) ∨
    (multiplicity p b=2*multiplicity p d ∧ 2*multiplicity p d ≤ multiplicity p a) := by
  have hfa := FiniteMultiplicity.of_prime_left hp ha
  have hfb := FiniteMultiplicity.of_prime_left hp hb
  have hkd : k*d^2 ≠ 0 := mul_ne_zero (fun h => hk (h ▸ dvd_zero _)) (pow_ne_zero _ hd)
  have hfk := FiniteMultiplicity.of_prime_left hp hkd
  have val : multiplicity p (k*d^2) = 2*multiplicity p d := by
    rw [multiplicity_mul hp hfk, multiplicity_pow hp,multiplicity_eq_zero_of_not_dvd hk,zero_add]
  rcases lt_trichotomy (multiplicity p a) (multiplicity p b) with h|h|h
  · right; left
    have h' := multiplicity_sub_of_gt h hfa
    rw [show b-a= -1*(k*d^2) by linear_combination -he,
      multiplicity_mul hp (.of_prime_left hp (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hkd)),
      multiplicity_of_isUnit_right isUnit_neg_one, val, zero_add] at h'
    omega
  · left
    have hh : p^(multiplicity p a) ∣ k*d^2 := by
      rw [← he]
      exact dvd_sub (pow_multiplicity_dvd _ _) (hfb.pow_dvd_iff_le_multiplicity.mpr h.le)
    have := hfk.le_multiplicity_of_pow_dvd hh
    omega
  · right; right
    have h' := multiplicity_sub_of_gt h hfb
    rw [he,val] at h'
    omega

private theorem orders {p a b c d k l n : T} (hp : Prime p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : IsSquare (a*b*c))
    (hk : ¬ p ∣ k) (hl : ¬ p ∣ l) (hn : ¬ p ∣ n)
    (h1 : b-a=k*d^2) (h2 : c-a=l*d^2) (h3 : b-c=n*d^2) :
    multiplicity p a % 2=0 ∧ multiplicity p b % 2=0 ∧ multiplicity p c % 2=0 := by
  obtain ⟨z,hz⟩ := hs
  have h := congrArg (multiplicity p) hz
  rw [multiplicity_mul hp (.of_prime_left hp (mul_ne_zero (mul_ne_zero ha hb) hc)),
    multiplicity_mul hp (.of_prime_left hp (mul_ne_zero ha hb)),←sq,multiplicity_pow hp] at h
  by_cases hd : d=0
  · rw [hd,zero_pow (by decide),mul_zero,sub_eq_zero] at h1 h2
    rw [h1,h2] at h ⊢
    omega
  have v1 := pair hp hb ha hk hd h1
  have v2 := pair hp hc ha hl hd h2
  have v3 := pair hp hb hc hn hd h3
  omega

end General

private theorem good_coefficients {p : R} (hp : Prime p) (h2 : ¬ p ∣ 2)
    (h3 : ¬ p ∣ 3) (h5 : ¬ p ∣ delta) : ¬ p ∣ A ∧ ¬ p ∣ B ∧ ¬ p ∣ A-B := by
  have hA : ¬ p ∣ A := fun h => (hp.dvd_mul.mp h).elim h3 h5
  have hδ : delta^2=5 := by decide
  have hB : B*(delta+2)=A := by unfold A B; linear_combination -6*hδ
  have hAB : (A-B)*(3+delta)=2^2*A := by unfold A B; linear_combination 9*hδ
  refine ⟨hA,?_,?_⟩
  · intro h
    exact hA (hB ▸ dvd_mul_of_dvd_left h (delta+2))
  · intro h
    have hd : p ∣ 2^2*A := hAB ▸ dvd_mul_of_dvd_left h (3+delta)
    exact (hp.dvd_mul.mp hd).elim (fun t => h2 (hp.dvd_of_dvd_pow t)) hA

theorem squareclasses {x d : R} (h : P x d) (h0 : ¬ (2:R) ∣ x) (h1 : ¬ (2:R) ∣ x+A*d^2)
    (h2 : ¬ (2:R) ∣ x+B*d^2) : K x ∧ K (x+A*d^2) ∧ K (x+B*d^2) := by
  let _ := domain
  let _ := principal
  have hx : x ≠ 0 := fun e => h0 (e ▸ dvd_zero _)
  have hy : x+A*d^2 ≠ 0 := fun e => h1 (e ▸ dvd_zero _)
  have hz : x+B*d^2 ≠ 0 := fun e => h2 (e ▸ dvd_zero _)
  have hgood (p : R) (hp : Prime p) (hp3 : ¬ p ∣ 3) (hpδ : ¬ p ∣ delta) :
      multiplicity p x % 2=0 ∧ multiplicity p (x+A*d^2) % 2=0 ∧
        multiplicity p (x+B*d^2) % 2=0 := by
    by_cases hp2 : p ∣ 2
    · have ht := hp.irreducible.dvd_symm prime_two.irreducible hp2
      rw [multiplicity_eq_zero_of_not_dvd (fun H => h0 (ht.trans H)),
        multiplicity_eq_zero_of_not_dvd (fun H => h1 (ht.trans H)),
        multiplicity_eq_zero_of_not_dvd (fun H => h2 (ht.trans H))]
      decide
    obtain ⟨hA,hB,hAB⟩ := good_coefficients hp hp2 hp3 hpδ
    exact orders (d:=d) hp hx hy hz h hA hB hAB (by ring) (by ring) (by ring)
  have aux {y : R} (hn : y ≠ 0) (hg : Good 3 delta y) : K y := by
    obtain ⟨u,b,c,z,hu',hb,hc,he⟩ := extract prime_three prime_delta y hn hg
    obtain ⟨r,w,hr,hw⟩ := unit_class hu'
    exact ⟨r,b,c,w*z,hr,hb,hc,by rw [he,hw]; ring⟩
  exact ⟨aux hx (fun p hp u v => (hgood p hp u v).1),
    aux hy (fun p hp u v => (hgood p hp u v).2.1),
    aux hz (fun p hp u v => (hgood p hp u v).2.2)⟩

end FctCube15.Golden

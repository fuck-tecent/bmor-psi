import Conjectures.Goldbach.Anon16Fermat5p13.A084

namespace Fermat513.UnitCert
open NumberField Fermat513.C13
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def eta {D : Type*} [CommRing D] (b : D) : D :=
  -2*b^7 - b^6 - b^4 + 2*b^3 + 2*b^2 + 1

omit [NumberField K] in
theorem eta_unit (hb : Prime b) (he : b^13=2) :
    IsUnit (eta b) ∧ Gap b 8 (eta b) := by
  unfold eta
  constructor
  · refine isUnit_iff_exists_inv.mpr
      ⟨2*b^12 - 2*b^11 + 4*b^10 - 2*b^9 + 5*b^8 - 4*b^7 + 5*b^6 - 2*b^5 +
        5*b^4 - 2*b^3 + 2*b^2 + 2*b + 1,?_⟩
    linear_combination (-4*b^6 + 2*b^5 - 6*b^4 - 2*b^3 - 2*b^2 - b) * he
  · refine ⟨b^3+b^2+1,1+b*(-b^12-b^2-b-1),?_,tail_not_dvd hb _⟩
    linear_combination (b^17+b^7+b^6+b^5+b^4)*he

private theorem residue_one (hd : Module.finrank ℚ K = 13) (he : b^13=2)
    {x : 𝓞 K} (hx : ¬ b ∣ x) :
    Ideal.Quotient.mk (Ideal.span {b}) x = 1 := by
  classical
  have hb := prime_root hd he
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (13:ℕ))).injective
    change (Algebra.norm ℤ b)^13 = (2:ℤ)^13
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  let I := Ideal.span {b}
  have hnI : I ≠ ⊥ := by simpa [I] using hb.ne_zero
  let _ : I.IsPrime := (Ideal.span_singleton_prime hb.ne_zero).mpr hb
  let _ : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hnI
  let _ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 K ⧸ I) = 2 := by
    have hi : I.absNorm = 2 := by rw [show I=Ideal.span {b} from rfl,Ideal.absNorm_span_singleton,hn];rfl
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at hi
    exact hi
  have hx' : Ideal.Quotient.mk I x ≠ 0 := fun h =>
    hx (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let f := Fintype.equivFinOfCardEq hc
  have hh : ∀ a v z : Fin 2, a ≠ v → z ≠ a → z = v := by decide
  exact f.injective (hh (f 0) (f 1) (f (Ideal.Quotient.mk I x))
    (f.injective.ne zero_ne_one) (f.injective.ne hx'))

private theorem gap_pair (hd : Module.finrank ℚ K = 13) (he : b^13=2)
    (u v : (𝓞 K)ˣ) (hu : Gap b 8 (u : 𝓞 K)) (hv : Gap b 8 (v : 𝓞 K)) :
    ∃ y : (𝓞 K)ˣ, u*v=y^2 := by
  have hb := prime_root hd he
  obtain ⟨x,a,hx,ha⟩ := hu
  obtain ⟨y,c,hy,hc⟩ := hv
  let π := Ideal.Quotient.mk (Ideal.span {b})
  have hz : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h2 : (2: 𝓞 K ⧸ (Ideal.span {b} : Ideal (𝓞 K))) = 0 := by
    rw [←map_ofNat π 2,←he,map_pow,hz,zero_pow (by decide : 13 ≠ 0)]
  have hx' : π (x^2) = 1 := by
    have h : π (u : 𝓞 K) = 1 := residue_one hd he (unit_not_dvd hb u)
    rw [hx,map_add,map_mul,map_pow π b,hz,zero_pow (by decide : 2*8+1 ≠ 0),zero_mul,add_zero] at h
    exact h
  have hy' : π (y^2) = 1 := by
    have h : π (v : 𝓞 K) = 1 := residue_one hd he (unit_not_dvd hb v)
    rw [hy,map_add,map_mul,map_pow π b,hz,zero_pow (by decide : 2*8+1 ≠ 0),zero_mul,add_zero] at h
    exact h
  have ha' : π a = 1 := residue_one hd he ha
  have hc' : π c = 1 := residue_one hd he hc
  have hdv : b ∣ x^2*c+y^2*a+b^17*a*c := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,hx',hy',ha',hc',map_pow,hz,
      zero_pow (by decide : 17 ≠ 0),zero_mul,zero_mul,add_zero,mul_one,one_add_one_eq_two,h2]
  have hf : b^18 ∣ (x*y)^2-((u*v:(𝓞 K)ˣ) : 𝓞 K) := by
    rw [Units.val_mul,hx,hy,show (x*y)^2 - (x^2+b^(2*8+1)*a)*(y^2+b^(2*8+1)*c) =
      -(b^17*(x^2*c+y^2*a+b^17*a*c)) by ring]
    rw [pow_succ,dvd_neg]
    exact mul_dvd_mul_left _ hdv
  rcases unit_square_or_gap hd he (u*v) with h|⟨r,hr,_,_,hg⟩
  · exact h
  exact ((hg.shift ((pow_dvd_pow b (show 2*r+2 ≤ 18 by omega)).trans hf)).no_square hb he
    (by omega) (x*y) rfl).elim

theorem split_unit (hd : Module.finrank ℚ K = 13) (he : b^13=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨
    (∃ v : (𝓞 K)ˣ, (u:𝓞 K)=eta b*(v:𝓞 K)^2) ∨
    ∃ r, r ≤ 6 ∧ r ≠ 4 ∧ Gap b r (u:𝓞 K) := by
  rcases unit_square_or_gap hd he u with h|⟨r,hr,hr4,hr7,hg⟩
  · exact Or.inl h
  by_cases ha : r ≤ 6
  · exact Or.inr (Or.inr ⟨r,ha,hr4,hg⟩)
  have hr8 : r=8 := by omega
  subst r
  obtain ⟨hv,hv'⟩ := eta_unit (prime_root hd he) he
  obtain ⟨w,hw⟩ := gap_pair hd he u hv.unit hg (by rwa [IsUnit.unit_spec])
  have hex : u=hv.unit*(w/hv.unit)^2 := by
    rw [div_pow,←hw,div_eq_mul_inv,←mul_assoc,
      show hv.unit * (u*hv.unit)=u*hv.unit^2 by rw [sq];ac_rfl,
      mul_inv_cancel_right]
  right
  left
  refine ⟨w/hv.unit,?_⟩
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec] using
    congrArg (fun t : (𝓞 K)ˣ => (t:𝓞 K)) hex

end Fermat513.UnitCert

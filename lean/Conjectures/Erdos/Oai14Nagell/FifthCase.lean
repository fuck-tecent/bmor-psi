import Conjectures.Erdos.Oai14Nagell.Elimination
import Conjectures.Erdos.Oai14Nagell.Elimination
import Conjectures.Erdos.Oai14Nagell.Response
import Conjectures.Erdos.Oai14Nagell.Norm
import Conjectures.Erdos.Oai14Nagell.FifthEnds

noncomputable section
namespace NagellFive.Fifth

theorem in_ring {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsPrincipalIdealRing R]
    (F : Fifth R) {x y p : ℕ} (hx : 1 < x)
    (hp : p.Prime) (h3 : 3 ≤ p) (hi : p < 168)
    (he : (∑ i ∈ Finset.range 5, x^i)=y^p) : False := by
  have eq : 1+x+x^2+x^3+x^4=y^p := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one] using he
  by_cases p5 : p=5
  · subst p
    by_cases small : x<16384
    · exact NagellSieve.no_5_5 hx small he
    have lx : 1024 ≤ x := by omega
    obtain ⟨a,h|h⟩ := F.fifth_reduce (nonramified h3 eq) eq
    · exact F.no_zero_model hx h
    obtain ⟨f,D,d0,dn,scaled⟩ := F.test_bound lx h
    exact F.impossible_norm lx (F.complex_compat f) d0 dn scaled (F.norm_left h)
  exact F.no_other hx hp h3 hi p5 eq

end NagellFive.Fifth
end

import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpRecur
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterBudget
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ChooseAmp
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpCompare
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSimple
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpIdentity

/-!
Combining the prime amplifier, the four-step descent and the numerical
budget.  The constant is enlarged before the auxiliary primes are chosen,
so every descendant of a box uses the very same sets of primes.
-/

namespace Dwork.FKM

theorem taperedBound_of_corr (hc : CorrBound) : TaperedBound := by
  obtain ⟨K,hK,hsum⟩ := ampSum_simple hc
  have hK' : 1 ≤ 4 * (K + 10^8) := by linarith
  filter_upwards [eventually_budget _ hK', eventually_choose_amp]
    with X hbud hchoose p U V W _ hr a ha x y z hx hy _
  let : Fact p.Prime := ⟨hr.prime⟩
  have hpay := hbud hr
  obtain ⟨Cs,Ls,hA,hCs,hLs,hd,_,h32,_,_,hML,hL2⟩ := hchoose hr hpay
  have hcn := (amp_card_bounds hA.hC hpay.hZ hCs).1
  have hln := (amp_card_bounds hA.hL hpay.hZ hLs).1
  rw [tapered3_eq]
  refine amp_paid hpay hK hln (fun l hl => (hA.hl l hl).2.1) (freqAngle_bound hr.upos hx)
    (freqAngle_bound (hr.upos.trans hr.uv) hy) ?_
  intro P R α β hP hR hm hp hR' hα hβ
  exact amp_compare hA h32 hML hL2 hP hR hm hcn
    (ampSum_eq hA ha.ne_zero P R α β (-(z:ℝ)/p))
    (hsum hA ha.ne_zero hP hR hp hR' hpay.hB hα hβ hpay.hZ hd hCs hLs hm.symm)

end Dwork.FKM

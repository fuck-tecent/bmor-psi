import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Weights
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Lower
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Estimate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Error
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Split

/-!
The distribution estimate is applied to the full lower Rosser weight.
The GRH input here is supplied by the pinned theorem in the entry file.
-/
theorem WeakChenS1.sifted_bound (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    WeakChenS1.goal (12902021/1000000) := by
  have hd := WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input
  have hh := WeakChenS1.Wang.high_of_good hgrh (WangS1.Pay565.good hd)
  have hl := WeakChenS1.Wang.lower_frozen
    (WeakChenS1.Wang.distribution_of_high hgrh hh)
  exact WeakChenS1.of_source le_rfl (by norm_num) hl

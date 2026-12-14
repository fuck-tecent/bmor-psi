import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.BucketCore
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.LocalBasic

namespace PrimeMid

/-- For a modulus at most the smaller cutoff, every decomposition is present. -/
theorem bucket_eq {X : ℕ} {A : Finset ℕ} {R D l a b : ℕ}
    (hA : Good X A) (hDR : D ≤ R) (hRX : R ≤ X) (hl : l ∈ Q D)
    (ha : a ∈ A) (hb : b ∈ A) :
    (∑ z ∈ bucket R D l, kp V z.1 a b * kp U z.2 a b) = kp K l a b :=
  bucket_eq_of_local hDR hl fun _ hp hpD =>
    local_eq hA hp (hpD.trans (hDR.trans hRX)) ha hb

end PrimeMid

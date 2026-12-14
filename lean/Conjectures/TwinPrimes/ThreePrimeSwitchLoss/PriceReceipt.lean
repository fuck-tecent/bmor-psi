import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine

namespace Tri.Price

/-- A certificate for a level interval. The level indices are explicit so
the arithmetic of adjacent intervals can be verified independently. -/
structure LevelCertificate (r : Row) (m : Mesh) (i n x : ℕ) : Prop where
  cost : block r m i n = x

/-- Certificate for part of a single level. -/
structure SliceCertificate (r : Row) (m : Mesh) (i j n x : ℕ) : Prop where
  cost : slice r m i j n = x

theorem SliceCertificate.join {r : Row} {m : Mesh} {i j n k x y : ℕ}
    (h : SliceCertificate r m i j n x)
    (g : SliceCertificate r m i (j+n) k y) :
    SliceCertificate r m i j (n+k) (x+y) :=
  ⟨slice_join h.cost g.cost⟩

theorem SliceCertificate.finish {r : Row} {m : Mesh} {i n x : ℕ}
    (h : SliceCertificate r m i 0 n x) (g : covered r m i n = true) :
    LevelCertificate r m i 1 x :=
  ⟨slice_full h.cost g⟩

theorem LevelCertificate.join {r : Row} {m : Mesh} {i n k x y : ℕ}
    (h : LevelCertificate r m i n x)
    (g : LevelCertificate r m (i+n) k y) :
    LevelCertificate r m i (n+k) (x+y) :=
  ⟨block_join h.cost g.cost⟩

theorem LevelCertificate.finish {r : Row} {m : Mesh} {x : ℕ}
    (h : LevelCertificate r m 0 m.count x) (hc : 0 < m.count) (hd : 0 < m.density) :
    Paid r x :=
  pay h.cost hc hd

end Tri.Price

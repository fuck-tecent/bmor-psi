import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.SmallN
import Conjectures.Oeis.A179967.N5H1Bij
import Conjectures.Oeis.A179967.N5H1CertMain
import Conjectures.Oeis.A179967.N5H2Main
import Conjectures.Oeis.A179967.N5H3Bij
import Conjectures.Oeis.A179967.N5H3CertMain
import Conjectures.Oeis.A179967.N5H4Main
import Conjectures.Oeis.A179967.RecCertInit
import Conjectures.Oeis.A179967.RecCertRec
import Conjectures.Oeis.A179967.H0Bridge
import Conjectures.Oeis.A179967.H0CertMain

theorem Conjectures.Oeis.A179967 :
  let a : ℕ → ℕ := fun n =>
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n + 9)) =>
    ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val →
      (n : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|)).card
(∀ n : ℕ, 5 < n →
  (a n : ℚ) = (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
    - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n) ∧
PowerSeries.mk (fun n => (a n : ℚ)) *
    ((1 - 8 * PowerSeries.X) * (1 - 14 * PowerSeries.X) * (1 - 18 * PowerSeries.X) * (1 - 20 * PowerSeries.X) ^ 2) =
  (362880 - 23733610 * PowerSeries.X + 574782136 * PowerSeries.X ^ 2 - 6066574082 * PowerSeries.X ^ 3
    + 23063767496 * PowerSeries.X ^ 4 + 1306804904 * PowerSeries.X ^ 5 + 19195078240 * PowerSeries.X ^ 6
    + 99691196928 * PowerSeries.X ^ 7 + 5798373293056 * PowerSeries.X ^ 8 + 140546260769280 * PowerSeries.X ^ 9
    - 1838864889858048 * PowerSeries.X ^ 10 : PowerSeries ℚ) :=
  OMA.R_oeis_a179967_R1.main
    A179967TreeDP4.r1_h1
    A179967TreeDP4.r1_h2
    (OMA.R_oeis_a179967_R1_H3_R1.main
      (OMA.R_oeis_a179967_R1_H3_R1_H1_R1.main
        A179967N5H1Bij.h3_r1_h1_r1_h1
        A179967N5H1Cert.h3_r1_h1_r1_h2)
      A179967N5H2.h3_r1_h2
      (OMA.R_oeis_a179967_R1_H3_R1_H3_R1.main
        A179967N5H3.h3_r1_h3_r1_h1
        A179967H3Cert.h3_r1_h3_r1_h2)
      A179967N5H4.h3_r1_h4)
    (OMA.R_oeis_a179967_R1_H4_R1.main
      A179967RecCertRec.h4_r1_h1
      (OMA.R_oeis_a179967_R1_H4_R1_H2_R1.main
        A179967RecCert.h4_r1_h2_r1_h1
        A179967H2Bridge.h4_r1_h2_r1_h2
        A179967H0Cert.h4_r1_h2_r1_h3))

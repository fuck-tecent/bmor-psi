import Conjectures.OddPerfect.ZelinskyZ08.Combine
import Conjectures.OddPerfect.ZelinskyZ08.Generic

theorem Conjectures.OddPerfect.ZelinskyZ08 :
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R →
 let k := R.primeFactors.card
 (k ≤ 7 →
 ((2*R.totient < R ∧ R-2*R.totient < k-1+R.minFac) ↔
   R ∈ ({195,
    64005,
    5187,
    1141967133868035,
    18446744047939747845,
    6992962170388485,
    202317618492499837497376768005,
    482093278843953165107205,
    3658018932844533311864835} : Finset ℕ))) ∧
 (8 ≤ k → k ≤ 10 → 5 ≤ R.minFac →
  ¬ (2*R.totient < R ∧ 2*(R-2*R.totient) < k-1+R.minFac)) :=
  Zed08.z08_of_roots Zed08.allRoots

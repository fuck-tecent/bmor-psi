import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row00
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row01
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row02
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row03
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row04
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row05
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row06
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row07
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row08
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row09
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row10
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row11
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row12
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row13
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row14
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row15
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row16
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row17

theorem Conjectures.Goldbach.FiniteStandard4e18RolledTail : (∀ n : ℕ, 3999999999857269826 ≤ n → n ≤ 4000000000000000000 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  intro n hlo hhi he
  by_cases h0 : n < 3999999999865658434
  · exact Rolled00Complete.cover n hlo (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h1 : n < 3999999999874047042
  · exact Rolled01Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h2 : n < 3999999999882435650
  · exact Rolled02Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h3 : n < 3999999999890824258
  · exact Rolled03Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h4 : n < 3999999999899212866
  · exact Rolled04Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h5 : n < 3999999999907601474
  · exact Rolled05Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h6 : n < 3999999999915990082
  · exact Rolled06Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h7 : n < 3999999999924378690
  · exact Rolled07Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h8 : n < 3999999999932767298
  · exact Rolled08Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h9 : n < 3999999999941155906
  · exact Rolled09Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h10 : n < 3999999999949544514
  · exact Rolled10Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h11 : n < 3999999999957933122
  · exact Rolled11Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h12 : n < 3999999999966321730
  · exact Rolled12Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h13 : n < 3999999999974710338
  · exact Rolled13Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h14 : n < 3999999999983098946
  · exact Rolled14Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h15 : n < 3999999999991487554
  · exact Rolled15Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h16 : n < 3999999999999876162
  · exact Rolled16Complete.cover n (by omega) (by obtain ⟨k, hk⟩ := he; omega) he
  exact Rolled17Complete.cover n (by omega) (by omega) he

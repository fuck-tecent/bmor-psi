import Conjectures.MolsTen.S3FourHomeSwitch.Closure
import Conjectures.MolsTen.S3FourHomeSwitch.Check0
import Conjectures.MolsTen.S3FourHomeSwitch.Check2
import Conjectures.MolsTen.S3FourHomeSwitch.Check3
import Conjectures.MolsTen.S3FourHomeSwitch.Check5
import Conjectures.MolsTen.S3FourHomeSwitch.Check6
import Conjectures.MolsTen.S3FourHomeSwitch.Check7
import Conjectures.MolsTen.S3FourHomeSwitch.Check8
import Conjectures.MolsTen.S3FourHomeSwitch.Check9
import Conjectures.MolsTen.S3FourHomeSwitch.Check10
import Conjectures.MolsTen.S3FourHomeSwitch.Check11
import Conjectures.MolsTen.S3FourHomeSwitch.Check12
import Conjectures.MolsTen.S3FourHomeSwitch.Check13
import Conjectures.MolsTen.S3FourHomeSwitch.Check14
import Conjectures.MolsTen.S3FourHomeSwitch.Check15
import Conjectures.MolsTen.S3FourHomeSwitch.Check16
import Conjectures.MolsTen.S3FourHomeSwitch.Check17
import Conjectures.MolsTen.S3FourHomeSwitch.Check18
import Conjectures.MolsTen.S3FourHomeSwitch.Check19
import Conjectures.MolsTen.S3FourHomeSwitch.Check20
import Conjectures.MolsTen.S3FourHomeSwitch.Check21
import Conjectures.MolsTen.S3FourHomeSwitch.Check22
import Conjectures.MolsTen.S3FourHomeSwitch.Check23
import Conjectures.MolsTen.S3FourHomeSwitch.Check24
import Conjectures.MolsTen.S3FourHomeSwitch.Check25
import Conjectures.MolsTen.S3FourHomeSwitch.Check26
import Conjectures.MolsTen.S3FourHomeSwitch.Check27
import Conjectures.MolsTen.S3FourHomeSwitch.Check28
import Conjectures.MolsTen.S3FourHomeSwitch.Check29
import Conjectures.MolsTen.S3FourHomeSwitch.Check30
import Conjectures.MolsTen.S3FourHomeSwitch.Check31
import Conjectures.MolsTen.S3FourHomeSwitch.Check32
import Conjectures.MolsTen.S3FourHomeSwitch.Check33
import Conjectures.MolsTen.S3FourHomeSwitch.Check34
import Conjectures.MolsTen.S3FourHomeSwitch.Check35
import Conjectures.MolsTen.S3FourHomeSwitch.Check36
import Conjectures.MolsTen.S3FourHomeSwitch.Check37
import Conjectures.MolsTen.S3FourHomeSwitch.Check38
import Conjectures.MolsTen.S3FourHomeSwitch.Check39
import Conjectures.MolsTen.S3FourHomeSwitch.Check40
import Conjectures.MolsTen.S3FourHomeSwitch.Check41
import Conjectures.MolsTen.S3FourHomeSwitch.Check42
import Conjectures.MolsTen.S3FourHomeSwitch.Check43
import Conjectures.MolsTen.S3FourHomeSwitch.Check44
import Conjectures.MolsTen.S3FourHomeSwitch.Check45
import Conjectures.MolsTen.S3FourHomeSwitch.Check46
import Conjectures.MolsTen.S3FourHomeSwitch.Check47

namespace Switch
open Compact
def copy1 : Shadow := ![![![0, 1, 2, 9, 3, 8, 7, 6, 4, 5], ![7, 5, 3, 0, 4, 6, 8, 2, 9, 1], ![3, 7, 6, 4, 2, 5, 0, 9, 1, 8]], ![![0, 6, 3, 1, 7, 5, 9, 8, 2, 4], ![2, 1, 6, 0, 5, 9, 4, 7, 8, 3], ![5, 8, 2, 7, 4, 3, 0, 1, 6, 9]], ![![0, 9, 6, 8, 4, 1, 2, 5, 3, 7], ![8, 1, 3, 6, 9, 7, 0, 4, 5, 2], ![9, 4, 2, 0, 8, 5, 1, 3, 7, 6]]]
theorem reuse1 : Result copy1 :=
  same_problem (p := Cert0.q) Cert0.proven (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
def copy4 : Shadow := ![![![0, 1, 2, 9, 3, 8, 7, 6, 4, 5], ![7, 5, 3, 0, 4, 6, 8, 2, 1, 9], ![3, 7, 6, 4, 2, 5, 0, 1, 9, 8]], ![![0, 6, 3, 1, 7, 5, 9, 8, 2, 4], ![2, 1, 6, 0, 5, 9, 4, 7, 8, 3], ![5, 8, 2, 7, 4, 3, 0, 9, 6, 1]], ![![0, 9, 6, 8, 4, 1, 2, 5, 3, 7], ![8, 1, 3, 6, 9, 7, 0, 4, 5, 2], ![9, 4, 2, 0, 8, 5, 1, 3, 7, 6]]]
theorem reuse4 : Result copy4 :=
  same_problem (p := Cert3.q) Cert3.proven (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
theorem checked_all : ∀ q ∈ Layout.layouts, Result q :=
  push Cert0.proven (
  push reuse1 (
  push Cert2.proven (
  push Cert3.proven (
  push reuse4 (
  push Cert5.proven (
  push Cert6.proven (
  push Cert7.proven (
  push Cert8.proven (
  push Cert9.proven (
  push Cert10.proven (
  push Cert11.proven (
  push Cert12.proven (
  push Cert13.proven (
  push Cert14.proven (
  push Cert15.proven (
  push Cert16.proven (
  push Cert17.proven (
  push Cert18.proven (
  push Cert19.proven (
  push Cert20.proven (
  push Cert21.proven (
  push Cert22.proven (
  push Cert23.proven (
  push Cert24.proven (
  push Cert25.proven (
  push Cert26.proven (
  push Cert27.proven (
  push Cert28.proven (
  push Cert29.proven (
  push Cert30.proven (
  push Cert31.proven (
  push Cert32.proven (
  push Cert33.proven (
  push Cert34.proven (
  push Cert35.proven (
  push Cert36.proven (
  push Cert37.proven (
  push Cert38.proven (
  push Cert39.proven (
  push Cert40.proven (
  push Cert41.proven (
  push Cert42.proven (
  push Cert43.proven (
  push Cert44.proven (
  push Cert45.proven (
  push Cert46.proven (
  push Cert47.proven (
  done_all))))))))))))))))))))))))))))))))))))))))))))))))
end Switch


theorem Conjectures.MolsTen.S3FourHomeSwitch : (by
  classical
  let R := Fin 10
  let A := Fin 3
  let J := Fin 2
  let Shadow := A → A → R → R
  let anchor : Fin 9 → R × R :=
    ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let z3Val : Fin 9 → A → A := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, by omega⟩]
  let marks : List (R × R × A × A) :=
    [(0, 2, 1, 1), (0, 8, 2, 1), (0, 9, 2, 2), (1, 4, 2, 2), (1, 6, 1, 0), (1, 9, 2, 0), (3, 1, 1, 0), (3, 6, 2, 1), (3, 8, 2, 0), (4, 5, 1, 1), (4, 7, 1, 0), (4, 8, 2, 2), (4, 9, 2, 1), (5, 1, 2, 0), (5, 7, 2, 1), (5, 9, 1, 1), (6, 1, 2, 2), (6, 4, 1, 1), (6, 9, 1, 0), (7, 3, 2, 2), (7, 4, 2, 1), (7, 5, 2, 0), (7, 7, 1, 1), (7, 8, 1, 0), (8, 2, 1, 0), (8, 5, 2, 1), (8, 7, 2, 2), (8, 8, 1, 1), (9, 2, 2, 1), (9, 3, 1, 1), (9, 4, 1, 0), (9, 6, 2, 2), (9, 7, 2, 0)]
  let valid : Shadow → Prop := fun q =>
    (∀ a v, Function.Bijective (q a v)) ∧
    (∀ a v w r, q a v r = q a w r → v = w) ∧
    (∀ i a, q a (z3Val i a) (anchor i).1 = (anchor i).2) ∧
    (∀ a b v w r, a ≠ b → q a v r = q b w r →
      ∃ i, anchor i = (r, q a v r)) ∧
    (∀ m ∈ marks, q m.2.2.1 m.2.2.2 m.1 = m.2.1)
  let main : J → A := ![1, 2]
  let other : J → A := ![2, 1]
  let bigHome : Shadow → R → Prop := fun q h =>
    ∀ a : J, ∀ v : A, q (main a) v h ≠ q 0 0 h
  let geometry : Shadow → (R → R) → (J → R → R) → Prop :=
    fun q σ s =>
      Function.Bijective σ ∧
      (∀ r, q 0 0 (σ r) = q 0 1 r) ∧
      (∀ a, Function.Bijective (s a)) ∧
      (∀ r, r ≠ σ r ∧ r ≠ s 0 r ∧ r ≠ s 1 r ∧
        σ r ≠ s 0 r ∧ σ r ≠ s 1 r ∧ s 0 r ≠ s 1 r) ∧
      (∀ a v r h, q (main a) v h = q 0 0 h →
        (s a r = h ↔ q (main a) v r = q 0 1 r))
  let liftOn : Shadow → (J → R → R) → Finset R → Prop :=
    fun q s S =>
      ∃ F : J → R → R → R,
        (∀ a h, h ∈ S →
          Function.Bijective (F a h) ∧
          (∀ r v, F a h r ≠ q (main a) v r) ∧
          (∀ r, F a h r = q 0 0 r ↔ r = h) ∧
          (∀ r, F a h r = q 0 1 r ↔ s a r = h) ∧
          (∀ v : A, ∃! r, F a h r = q (other a) v r)) ∧
        (∀ a h k, h ∈ S → k ∈ S → h ≠ k → ∀ r, F a h r ≠ F a k r) ∧
        (∀ h k, h ∈ S → k ∈ S → ∃! r, F 0 h r = F 1 k r)
  exact ∀ (q : Shadow) (σ : R → R) (s : J → R → R),
    valid q → geometry q σ s →
      ∃ S : Finset R, S.card ≤ 4 ∧ (∀ h ∈ S, bigHome q h) ∧ ¬ liftOn q s S) := by
  exact Switch.into_statement Switch.checked_all ![1,2] ![2,1]
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part00
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part01
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part02
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part03
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part04
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part05
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part06
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part07
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part08
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part09
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part10
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part11
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part12
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part13
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part14
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part15
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part16
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part17
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part18
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part19
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part20
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part21
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part22
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part23
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part24
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part25
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part26
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part27
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part28
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part29
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part30
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part31
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part32
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part33
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part34
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part35
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part36
import Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd.Part37

namespace Necklace
theorem impossible {f : ℕ → ℕ} (h : RingData N f) : False := by
  have allC : Clear 0 12500130 := (joinClear (joinClear (joinClear (joinClear (joinClear q0 q1) (joinClear q2 q3)) (joinClear (joinClear q4 q5) (joinClear q6 (joinClear q7 q8)))) (joinClear (joinClear (joinClear q9 q10) (joinClear q11 (joinClear q12 q13))) (joinClear (joinClear q14 q15) (joinClear q16 (joinClear q17 q18))))) (joinClear (joinClear (joinClear (joinClear q19 q20) (joinClear q21 q22)) (joinClear (joinClear q23 q24) (joinClear q25 (joinClear q26 q27)))) (joinClear (joinClear (joinClear q28 q29) (joinClear q30 (joinClear q31 q32))) (joinClear (joinClear q33 q34) (joinClear q35 (joinClear q36 q37))))))
  obtain ⟨r, hr, hp, hm⟩ := minimum h
  exact allC f h r hr hp hm (Nat.zero_le _) (by omega)
end Necklace

theorem Conjectures.Cuts.Refutede1b948f690d4ed7e86034bd : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let I := Finset.range 24
      ∃ f : ℕ → ℕ, Set.InjOn f (↑I : Set ℕ) ∧
        (∀ i ∈ I, Nat.Prime (f i)) ∧
        I.image (fun i => f i + f ((i+1) % 24)) = I.image (fun i => n+2*i)) := by
  intro h
  obtain ⟨f, h1, h2, h3⟩ := h Necklace.N (by unfold Necklace.N; omega) ⟨25000236, rfl⟩
  exact Necklace.impossible (f := f) ⟨h1, h2, h3⟩

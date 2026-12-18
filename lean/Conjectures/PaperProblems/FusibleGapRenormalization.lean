import Mathlib
import Conjectures.PaperProblems.FusibleGapRenormalization.Model

-- 来源：https://github.com/alonamit1729/fusible-numbers，提交 058943dac2b911e2519eb15db0174b6f141bd8ac。
-- 公开证明与平台闭包谓词的等价转换，以及相邻间隙的明确算式，由本证明给出。

private theorem protocol_fusible_iff (x : ℚ) :
    (∀ S : Set ℚ, 0 ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, |a-b| < 1 → (a+b+1)/2 ∈ S) → x ∈ S) ↔
      Pilot.Fusible x := by
  constructor
  · intro hx
    apply hx {t | Pilot.Fusible t} Pilot.Fusible.zero
    intro a ha b hb hab
    obtain ⟨hl,hr⟩ := abs_lt.mp hab
    exact Pilot.Fusible.fuse a b ha hb (by linarith) (by linarith)
  · intro hx S h0 hstep
    induction hx with
    | zero => exact h0
    | fuse a b fa fb hab hba ia ib =>
      exact hstep a ia b ib (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem Conjectures.PaperProblems.FusibleGapRenormalization : (by
  classical
  exact
    let F := fun x : ℚ => ∀ S : Set ℚ, 0 ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, |a-b| < 1 → (a+b+1)/2 ∈ S) → x ∈ S
    ∀ x y : ℚ, F x → F y → x < y → (∀ z, F z → z ∉ Set.Ioo x y) →
      ∀ n : ℕ, let d := y-x
        let l := fun k : ℕ => y+1-d/2^k
        ∀ q : ℚ, F q → q ∈ Set.Ico (l n) (l (n+1)) →
          F (2*q-1-x-(2-1/2^n)*d)) := by
  intro F x y hx hy hxy hgap n d l q hq hwindow
  have fx : Pilot.Fusible x := (protocol_fusible_iff x).mp hx
  have fy : Pilot.Fusible y := (protocol_fusible_iff y).mp hy
  have fq : Pilot.Fusible q := (protocol_fusible_iff q).mp hq
  have least : ∀ t, Pilot.Fusible t → x < t → y ≤ t := by
    intro t ft hxt
    by_contra hn
    exact hgap t ((protocol_fusible_iff t).mpr ft) ⟨hxt,lt_of_not_ge hn⟩
  have gm : Pilot.HasGap Pilot.Fusible x (y-x) := by
    refine ⟨fx,by linarith,?_,?_⟩
    · convert fy using 1; ring
    · intro t ft ht
      have := least t ft ht
      linarith
  obtain ⟨k,g⟩ := Pilot.Digit.gap_exists ((Pilot.model_eq_fusible x).mpr fx)
  have em : y-x = Pilot.Digit.bit (k+1) := by
    have lower := g.1.le ((Pilot.model_eq_fusible y).mpr fy) hxy
    have upper := least _ (Pilot.Digit.model_subset_fusible g.1.1) g.1.2.2.1
    linarith
  have steps : Pilot.Steps Pilot.Fusible x (n+1) (Pilot.Digit.chain x k (n+1)) :=
    Pilot.chain_steps g (fun h => Pilot.Digit.model_subset_fusible h)
      (fun t ht _ => (Pilot.model_eq_fusible t).mpr ht) (n+1)
  have lo : y+1-(y-x)/(2:ℚ)^n ≤ q := hwindow.1
  have hi : q < y+1-(y-x)/(2:ℚ)^(n+1) := hwindow.2
  obtain ⟨z,fz,_,_,_,_,eq⟩ := Pilot.sectionSeven fx fy hxy least steps fq lo hi
  apply (protocol_fusible_iff _).mpr
  convert fz using 1
  rw [Pilot.Digit.chain_formula,← em] at eq
  have hp : (2:ℚ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp at eq ⊢
  nlinarith [eq]


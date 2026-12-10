import Conjectures.Goldbach.Jia1996AlmostAllShortIntervals1over20.Density
import Conjectures.Goldbach.Jia1996AlmostAllShortIntervals1over20.Counting
import Main

-- 使用题库版本 3b439423 的 Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean
-- 中的 LFunction_eq_zero_re，将模一 Selberg 均方界应用于短窗口。

theorem Conjectures.Goldbach.Jia1996AlmostAllShortIntervals1over20 : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε → ε < 19 / 20 →
  ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let H : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 20 + ε))
        ((((Finset.Icc X (2 * X)).filter (fun n : ℕ =>
          c * ((H : ℝ) / Real.log (X : ℝ)) ≤
            (((Finset.Ioc n (n + H)).filter Nat.Prime).card : ℝ))).card : ℝ) /
          (X : ℝ)))
      Filter.atTop (nhds 1)) := by
  intro ε hε hu
  let α := (1:ℝ)/20+ε
  have ha : 0 < α := by dsimp [α]; linarith
  have ha1 : α < 1 := by dsimp [α]; linarith
  refine ⟨1/4,by norm_num,?_⟩
  apply (JiaShort.density α ha ha1 (JiaShort.weighted LFunction_eq_zero_re α (1/4) ha ha1 (by norm_num))).congr
  intro X
  dsimp only [JiaShort.good]
  congr 2
  apply congrArg Finset.card
  ext n
  have hp (I : Finset ℕ) : @Finset.filter ℕ Nat.Prime (fun m => Classical.propDecidable m.Prime) I =
      @Finset.filter ℕ Nat.Prime Nat.decidablePrime I := by ext m; simp
  simp only [Finset.mem_filter, α, hp]

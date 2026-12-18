import Mathlib
import Conjectures.Goldbach.AlreadRationalInjection.RationalValues

/-
Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Levent Alpöge
Readable edition, naming and organization by Andrew V. Sutherland.
Copyright 2026 Andrew V. Sutherland
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. Mathlib is separately licensed under Apache 2.0.
移植说明：按 4.36.0 的要求重组第三项目的证明，选取所需声明，改名并补充中文注释。
-/

/-- 令门槛为从四百二十一出发连续六次取二的幂。任意不小于门槛的奇指数都使这个二元幂和在有理数对上单射。 -/
theorem Conjectures.Goldbach.AlreadRationalInjection : (by
  classical
  exact
    let InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n
    InjectiveFrom 421) := by
  exact Arithmetic.DeductionA.RationalValues.fueterPolyaExplicit

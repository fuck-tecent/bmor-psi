import Conjectures.Erdos.Oai14Beal.WindowPricePart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/WindowPrice/CostReduction.lean -/
section
namespace OAI.NumberTheory.Beal.WindowPrice.Unbill

section

variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}

theorem le (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a ≤ b → x ≤ y := by rw [← h, ← k, Asymptotic.const_le]; exact id

theorem eq (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a = b → x = y := by rw [← h, ← k, Asymptotic.const_inj]; exact id

theorem refl (u : Ultrafilter ι) (x : ℝ) : Asymptotic.const u x = Asymptotic.const u x := rfl

theorem zero (u : Ultrafilter ι) : Asymptotic.const u 0 = 0 := map_zero _

theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]

theorem sub (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x - y) = a - b := by rw [map_sub, h, k]

theorem neg (h : Asymptotic.const u x = a) :
    Asymptotic.const u (-x) = -a := by rw [map_neg, h]

theorem left (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (c * x) = c • a := by rw [Asymptotic.const_mul, h]

theorem right (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x * c) = c • a := by rw [mul_comm, left c h]

theorem div (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x / c) = c⁻¹ • a := by rw [div_eq_mul_inv, right _ h]

theorem sum {α : Type*} (s : Finset α) {x : α → ℝ} {a : α → Asymptotic u}
    (h : ∀ i, Asymptotic.const u (x i) = a i) :
    Asymptotic.const u (∑ i ∈ s, x i) = ∑ i ∈ s, a i := by simp only [map_sum, h]

end

end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

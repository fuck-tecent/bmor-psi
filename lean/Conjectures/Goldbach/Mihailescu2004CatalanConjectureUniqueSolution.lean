import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book120Thaine

/-
Copyright 2026 Yao Xu, author of cadamcat/catalan-lean4. Licensed under Apache-2.0.
The mathematical proof is due to Preda Mihăilescu and follows Yuri Bilu’s exposition.
Ported from cadamcat/catalan-lean4 at 7088db731e4c3e30f865ab0cb6d7c7b361571249.
The class field theory, valued field theory and Galois cohomology sources are copyright
2026 Naganori Yamaguchi, assisted by OpenAI Codex. The upstream repository is
n-yamaguchi-0729/ClassFieldTheory, originally at 2930b56f4b5c33ddab9ef91a45a4811d6f7a683f
and ported by the Catalan project from 7713795234690681b4406ae198b07aa95e82716a.
The present version groups source modules, updates proofs for the 4.36.0 toolchain,
and uses the attribution and Apache License 2.0 in the project distribution.
The source modules DigitValuation and ClassReduction acknowledge xroblot/SKW at
4db8676808a63d892a8f36ead11308ca8dd58520.
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/LICENSE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/NOTICE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/THIRD_PARTY.md

Upstream NOTICE (paths refer to the original release)

catalan-lean4
Copyright 2026 Yao Xu

This project includes fixed source files from
n-yamaguchi-0729/ClassFieldTheory at commit
2930b56f4b5c33ddab9ef91a45a4811d6f7a683f.
They are modified for v4.35.0-rc3 and the module system; each
changed file carries a notice, and THIRD_PARTY.md records the changes.
They remain under the Apache License 2.0; the upstream repository
provides no NOTICE file.
See vendor/ClassFieldTheory/LICENSE and THIRD_PARTY.md.
The repository root LICENSE includes the Apache License 2.0.
-/


theorem Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution : (letI := Classical.propDecidable;
∀ x y a b : ℕ, x ≥ 2 → y ≥ 2 → a ≥ 2 → b ≥ 2 →
  (x : ℤ) ^ a - (y : ℤ) ^ b = 1 → x = 3 ∧ y = 2 ∧ a = 2 ∧ b = 3) := by
  intro x y a b hx hy ha hb h
  have hi : (x : ℤ) ^ a = (y : ℤ) ^ b + 1 := by omega
  have hn : x ^ a = y ^ b + 1 := by exact_mod_cast hi
  obtain ⟨ha, hb, hx, hy⟩ :=
    Catalan.catalans_conjecture a b x y (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hx, hy, ha, hb⟩

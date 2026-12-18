import Mathlib.NumberTheory.NumberField.DedekindZeta

/-
Released under the Apache License, Version 2.0.

原始源码 Copyright 2026 Levent Alpöge.
可读版 Copyright 2026 Andrew V. Sutherland.

Adapted from the Alpöge–Anonymous–Claude formalization, as published by
Andrew V. Sutherland (commit 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14):
  projects/14-l-function-zeros/src/Statements/DedekindConjectureProvedE.lean
  DedekindConjectureProofE.dedekindZetaIdentity_3
  https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/14-l-function-zeros/src/Statements/DedekindConjectureProvedE.lean

修改：独立的 Mathlib 导入、清晰的声明和局部命名，以及中文证明说明。
-/

/-!
# C1：戴德金 ζ 函数在数域同构下不变

数域同构诱导整数环同构，继而给出理想的双射；商环对应保绝对范数。
因此每个范数纤维的基数相等，戴德金 ζ 函数逐系数相等。
-/

namespace Conjectures.Goldbach.CompositumCuts

open NumberField

/-- 数域的环同构在所有复参数处保持戴德金 ζ 函数。 -/
theorem c1_zetaRingEquiv :
    ∀ {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
      (_e : A ≃+* B) (s : ℂ), dedekindZeta A s = dedekindZeta B s := by
  intro A B _ _ _ _ e s
  let f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  -- 对应理想的商环等价，所以绝对范数相同。
  have norm_map (I : Ideal (𝓞 A)) :
      Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv).symm
  -- 理想的扩张与收缩互逆。
  let ideals : Ideal (𝓞 A) ≃ Ideal (𝓞 B) :=
    { toFun := fun I => I.map (f : 𝓞 A →+* 𝓞 B)
      invFun := fun J => J.comap (f : 𝓞 A →+* 𝓞 B)
      left_inv := fun I => Ideal.comap_map_of_bijective (f : 𝓞 A →+* 𝓞 B) f.bijective
      right_inv := fun J => Ideal.map_comap_of_surjective (f : 𝓞 A →+* 𝓞 B) f.surjective J }
  -- 限制到固定范数后仍为双射，因此每个 Dirichlet 级数系数相同。
  have count_eq (n : ℕ) :
      Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
        Nat.card {J : Ideal (𝓞 B) // Ideal.absNorm J = n} :=
    Nat.card_congr (Equiv.subtypeEquiv ideals fun I => by
      change _ ↔ Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = n
      rw [norm_map])
  unfold dedekindZeta
  simp only [count_eq]

end Conjectures.Goldbach.CompositumCuts

open scoped BigOperators in
theorem Conjectures.Goldbach.AlreadZetaCompositumC1 : (by
  exact
    ∀ {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
      (_e : A ≃+* B) (s : ℂ),
      NumberField.dedekindZeta A s = NumberField.dedekindZeta B s) :=
  @Conjectures.Goldbach.CompositumCuts.c1_zetaRingEquiv

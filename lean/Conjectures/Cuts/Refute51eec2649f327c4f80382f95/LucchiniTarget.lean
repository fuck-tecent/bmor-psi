import Mathlib.GroupTheory.Exponent

-- Copyright 2026 The Formal Conjectures Authors.
-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Kourovka.K20_49


def kourovka_20_49 : Prop :=
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G

end Kourovka.K20_49

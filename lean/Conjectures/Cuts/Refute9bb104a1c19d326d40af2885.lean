import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch000
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch001
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch002
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch003
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch004
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch005
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch006
import Conjectures.Cuts.Refute9bb104a1c19d326d40af2885.Batch007

namespace A234Port

theorem covers_all : Covers 1 3998 :=
  (combine (combine (combine (combine (combine (combine c0 (combine c1 c2)) (combine (combine c3 c4) (combine c5 c6))) (combine (combine (combine c7 c8) (combine c9 c10)) (combine (combine c11 c12) (combine c13 c14)))) (combine (combine (combine c15 (combine c16 c17)) (combine (combine c18 c19) (combine c20 c21))) (combine (combine (combine c22 c23) (combine c24 c25)) (combine (combine c26 c27) (combine c28 c29))))) (combine (combine (combine (combine c30 (combine c31 c32)) (combine (combine c33 c34) (combine c35 c36))) (combine (combine (combine c37 c38) (combine c39 c40)) (combine (combine c41 c42) (combine c43 c44)))) (combine (combine (combine (combine c45 c46) (combine c47 c48)) (combine (combine c49 c50) (combine c51 c52))) (combine (combine (combine c53 c54) (combine c55 c56)) (combine (combine c57 c58) (combine c59 c60)))))) (combine (combine (combine (combine (combine c61 (combine c62 c63)) (combine (combine c64 c65) (combine c66 c67))) (combine (combine (combine c68 c69) (combine c70 c71)) (combine (combine c72 c73) (combine c74 c75)))) (combine (combine (combine (combine c76 c77) (combine c78 c79)) (combine (combine c80 c81) (combine c82 c83))) (combine (combine (combine c84 c85) (combine c86 c87)) (combine (combine c88 c89) (combine c90 c91))))) (combine (combine (combine (combine c92 (combine c93 c94)) (combine (combine c95 c96) (combine c97 c98))) (combine (combine (combine c99 c100) (combine c101 c102)) (combine (combine c103 c104) (combine c105 c106)))) (combine (combine (combine (combine c107 c108) (combine c109 c110)) (combine (combine c111 c112) (combine c113 c114))) (combine (combine (combine c115 c116) (combine c117 c118)) (combine (combine c119 c120) (combine c121 c122)))))))

end A234Port

open A234Port

theorem Conjectures.Cuts.Refute9bb104a1c19d326d40af2885 : ¬ (by
  classical
  exact
    ∀ (n : ℕ) (hn : 3 < n), ∃ k, 0 < k ∧ k < n ∧
          ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient) := by
  intro h
  obtain ⟨k, hk, hkn, hex⟩ := h 3998 (by decide)
  obtain ⟨q, hq⟩ := covers_all k hk hkn
  exact ok4_spec (fastPhi_eq (3998 - k)) hq hex

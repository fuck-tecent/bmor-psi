import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Pow

/-
APACHE LICENSE, VERSION 2.0
License reproduced with uppercase lettering, typographic quotation marks and percent spacing.
Original license SHA-256: cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
Original license: https://github.com/lefttosolve2/open-math-agents/blob/41949cf5a57a3e8bd5c63222e73e1ff314290a92/LICENSE


                                 APACHE LICENSE
                           VERSION 2.0, JANUARY 2004
                        HTTP://WWW.APACHE.ORG/LICENSES/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. DEFINITIONS.

      “LICENSE” SHALL MEAN THE TERMS AND CONDITIONS FOR USE, REPRODUCTION,
      AND DISTRIBUTION AS DEFINED BY SECTIONS 1 THROUGH 9 OF THIS DOCUMENT.

      “LICENSOR” SHALL MEAN THE COPYRIGHT OWNER OR ENTITY AUTHORIZED BY
      THE COPYRIGHT OWNER THAT IS GRANTING THE LICENSE.

      “LEGAL ENTITY” SHALL MEAN THE UNION OF THE ACTING ENTITY AND ALL
      OTHER ENTITIES THAT CONTROL, ARE CONTROLLED BY, OR ARE UNDER COMMON
      CONTROL WITH THAT ENTITY. FOR THE PURPOSES OF THIS DEFINITION,
      “CONTROL” MEANS (I) THE POWER, DIRECT OR INDIRECT, TO CAUSE THE
      DIRECTION OR MANAGEMENT OF SUCH ENTITY, WHETHER BY CONTRACT OR
      OTHERWISE, OR (II) OWNERSHIP OF FIFTY PERCENT (50 %) OR MORE OF THE
      OUTSTANDING SHARES, OR (III) BENEFICIAL OWNERSHIP OF SUCH ENTITY.

      “YOU” (OR “YOUR”) SHALL MEAN AN INDIVIDUAL OR LEGAL ENTITY
      EXERCISING PERMISSIONS GRANTED BY THIS LICENSE.

      “SOURCE” FORM SHALL MEAN THE PREFERRED FORM FOR MAKING MODIFICATIONS,
      INCLUDING BUT NOT LIMITED TO SOFTWARE SOURCE CODE, DOCUMENTATION
      SOURCE, AND CONFIGURATION FILES.

      “OBJECT” FORM SHALL MEAN ANY FORM RESULTING FROM MECHANICAL
      TRANSFORMATION OR TRANSLATION OF A SOURCE FORM, INCLUDING BUT
      NOT LIMITED TO COMPILED OBJECT CODE, GENERATED DOCUMENTATION,
      AND CONVERSIONS TO OTHER MEDIA TYPES.

      “WORK” SHALL MEAN THE WORK OF AUTHORSHIP, WHETHER IN SOURCE OR
      OBJECT FORM, MADE AVAILABLE UNDER THE LICENSE, AS INDICATED BY A
      COPYRIGHT NOTICE THAT IS INCLUDED IN OR ATTACHED TO THE WORK
      (AN EXAMPLE IS PROVIDED IN THE APPENDIX BELOW).

      “DERIVATIVE WORKS” SHALL MEAN ANY WORK, WHETHER IN SOURCE OR OBJECT
      FORM, THAT IS BASED ON (OR DERIVED FROM) THE WORK AND FOR WHICH THE
      EDITORIAL REVISIONS, ANNOTATIONS, ELABORATIONS, OR OTHER MODIFICATIONS
      REPRESENT, AS A WHOLE, AN ORIGINAL WORK OF AUTHORSHIP. FOR THE PURPOSES
      OF THIS LICENSE, DERIVATIVE WORKS SHALL NOT INCLUDE WORKS THAT REMAIN
      SEPARABLE FROM, OR MERELY LINK (OR BIND BY NAME) TO THE INTERFACES OF,
      THE WORK AND DERIVATIVE WORKS THEREOF.

      “CONTRIBUTION” SHALL MEAN ANY WORK OF AUTHORSHIP, INCLUDING
      THE ORIGINAL VERSION OF THE WORK AND ANY MODIFICATIONS OR ADDITIONS
      TO THAT WORK OR DERIVATIVE WORKS THEREOF, THAT IS INTENTIONALLY
      SUBMITTED TO LICENSOR FOR INCLUSION IN THE WORK BY THE COPYRIGHT OWNER
      OR BY AN INDIVIDUAL OR LEGAL ENTITY AUTHORIZED TO SUBMIT ON BEHALF OF
      THE COPYRIGHT OWNER. FOR THE PURPOSES OF THIS DEFINITION, “SUBMITTED”
      MEANS ANY FORM OF ELECTRONIC, VERBAL, OR WRITTEN COMMUNICATION SENT
      TO THE LICENSOR OR ITS REPRESENTATIVES, INCLUDING BUT NOT LIMITED TO
      COMMUNICATION ON ELECTRONIC MAILING LISTS, SOURCE CODE CONTROL SYSTEMS,
      AND ISSUE TRACKING SYSTEMS THAT ARE MANAGED BY, OR ON BEHALF OF, THE
      LICENSOR FOR THE PURPOSE OF DISCUSSING AND IMPROVING THE WORK, BUT
      EXCLUDING COMMUNICATION THAT IS CONSPICUOUSLY MARKED OR OTHERWISE
      DESIGNATED IN WRITING BY THE COPYRIGHT OWNER AS “NOT A CONTRIBUTION.”

      “CONTRIBUTOR” SHALL MEAN LICENSOR AND ANY INDIVIDUAL OR LEGAL ENTITY
      ON BEHALF OF WHOM A CONTRIBUTION HAS BEEN RECEIVED BY LICENSOR AND
      SUBSEQUENTLY INCORPORATED WITHIN THE WORK.

   2. GRANT OF COPYRIGHT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      COPYRIGHT LICENSE TO REPRODUCE, PREPARE DERIVATIVE WORKS OF,
      PUBLICLY DISPLAY, PUBLICLY PERFORM, SUBLICENSE, AND DISTRIBUTE THE
      WORK AND SUCH DERIVATIVE WORKS IN SOURCE OR OBJECT FORM.

   3. GRANT OF PATENT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
      THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
      WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
      (EXCEPT AS STATED IN THIS SECTION) PATENT LICENSE TO MAKE, HAVE MADE,
      USE, OFFER TO SELL, SELL, IMPORT, AND OTHERWISE TRANSFER THE WORK,
      WHERE SUCH LICENSE APPLIES ONLY TO THOSE PATENT CLAIMS LICENSABLE
      BY SUCH CONTRIBUTOR THAT ARE NECESSARILY INFRINGED BY THEIR
      CONTRIBUTION(S) ALONE OR BY COMBINATION OF THEIR CONTRIBUTION(S)
      WITH THE WORK TO WHICH SUCH CONTRIBUTION(S) WAS SUBMITTED. IF YOU
      INSTITUTE PATENT LITIGATION AGAINST ANY ENTITY (INCLUDING A
      CROSS-CLAIM OR COUNTERCLAIM IN A LAWSUIT) ALLEGING THAT THE WORK
      OR A CONTRIBUTION INCORPORATED WITHIN THE WORK CONSTITUTES DIRECT
      OR CONTRIBUTORY PATENT INFRINGEMENT, THEN ANY PATENT LICENSES
      GRANTED TO YOU UNDER THIS LICENSE FOR THAT WORK SHALL TERMINATE
      AS OF THE DATE SUCH LITIGATION IS FILED.

   4. REDISTRIBUTION. YOU MAY REPRODUCE AND DISTRIBUTE COPIES OF THE
      WORK OR DERIVATIVE WORKS THEREOF IN ANY MEDIUM, WITH OR WITHOUT
      MODIFICATIONS, AND IN SOURCE OR OBJECT FORM, PROVIDED THAT YOU
      MEET THE FOLLOWING CONDITIONS:

      (A) YOU MUST GIVE ANY OTHER RECIPIENTS OF THE WORK OR
          DERIVATIVE WORKS A COPY OF THIS LICENSE; AND

      (B) YOU MUST CAUSE ANY MODIFIED FILES TO CARRY PROMINENT NOTICES
          STATING THAT YOU CHANGED THE FILES; AND

      (C) YOU MUST RETAIN, IN THE SOURCE FORM OF ANY DERIVATIVE WORKS
          THAT YOU DISTRIBUTE, ALL COPYRIGHT, PATENT, TRADEMARK, AND
          ATTRIBUTION NOTICES FROM THE SOURCE FORM OF THE WORK,
          EXCLUDING THOSE NOTICES THAT DO NOT PERTAIN TO ANY PART OF
          THE DERIVATIVE WORKS; AND

      (D) IF THE WORK INCLUDES A “NOTICE” TEXT FILE AS PART OF ITS
          DISTRIBUTION, THEN ANY DERIVATIVE WORKS THAT YOU DISTRIBUTE MUST
          INCLUDE A READABLE COPY OF THE ATTRIBUTION NOTICES CONTAINED
          WITHIN SUCH NOTICE FILE, EXCLUDING THOSE NOTICES THAT DO NOT
          PERTAIN TO ANY PART OF THE DERIVATIVE WORKS, IN AT LEAST ONE
          OF THE FOLLOWING PLACES: WITHIN A NOTICE TEXT FILE DISTRIBUTED
          AS PART OF THE DERIVATIVE WORKS; WITHIN THE SOURCE FORM OR
          DOCUMENTATION, IF PROVIDED ALONG WITH THE DERIVATIVE WORKS; OR,
          WITHIN A DISPLAY GENERATED BY THE DERIVATIVE WORKS, IF AND
          WHEREVER SUCH THIRD-PARTY NOTICES NORMALLY APPEAR. THE CONTENTS
          OF THE NOTICE FILE ARE FOR INFORMATIONAL PURPOSES ONLY AND
          DO NOT MODIFY THE LICENSE. YOU MAY ADD YOUR OWN ATTRIBUTION
          NOTICES WITHIN DERIVATIVE WORKS THAT YOU DISTRIBUTE, ALONGSIDE
          OR AS AN ADDENDUM TO THE NOTICE TEXT FROM THE WORK, PROVIDED
          THAT SUCH ADDITIONAL ATTRIBUTION NOTICES CANNOT BE CONSTRUED
          AS MODIFYING THE LICENSE.

      YOU MAY ADD YOUR OWN COPYRIGHT STATEMENT TO YOUR MODIFICATIONS AND
      MAY PROVIDE ADDITIONAL OR DIFFERENT LICENSE TERMS AND CONDITIONS
      FOR USE, REPRODUCTION, OR DISTRIBUTION OF YOUR MODIFICATIONS, OR
      FOR ANY SUCH DERIVATIVE WORKS AS A WHOLE, PROVIDED YOUR USE,
      REPRODUCTION, AND DISTRIBUTION OF THE WORK OTHERWISE COMPLIES WITH
      THE CONDITIONS STATED IN THIS LICENSE.

   5. SUBMISSION OF CONTRIBUTIONS. UNLESS YOU EXPLICITLY STATE OTHERWISE,
      ANY CONTRIBUTION INTENTIONALLY SUBMITTED FOR INCLUSION IN THE WORK
      BY YOU TO THE LICENSOR SHALL BE UNDER THE TERMS AND CONDITIONS OF
      THIS LICENSE, WITHOUT ANY ADDITIONAL TERMS OR CONDITIONS.
      NOTWITHSTANDING THE ABOVE, NOTHING HEREIN SHALL SUPERSEDE OR MODIFY
      THE TERMS OF ANY SEPARATE LICENSE AGREEMENT YOU MAY HAVE EXECUTED
      WITH LICENSOR REGARDING SUCH CONTRIBUTIONS.

   6. TRADEMARKS. THIS LICENSE DOES NOT GRANT PERMISSION TO USE THE TRADE
      NAMES, TRADEMARKS, SERVICE MARKS, OR PRODUCT NAMES OF THE LICENSOR,
      EXCEPT AS REQUIRED FOR REASONABLE AND CUSTOMARY USE IN DESCRIBING THE
      ORIGIN OF THE WORK AND REPRODUCING THE CONTENT OF THE NOTICE FILE.

   7. DISCLAIMER OF WARRANTY. UNLESS REQUIRED BY APPLICABLE LAW OR
      AGREED TO IN WRITING, LICENSOR PROVIDES THE WORK (AND EACH
      CONTRIBUTOR PROVIDES ITS CONTRIBUTIONS) ON AN “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR
      IMPLIED, INCLUDING, WITHOUT LIMITATION, ANY WARRANTIES OR CONDITIONS
      OF TITLE, NON-INFRINGEMENT, MERCHANTABILITY, OR FITNESS FOR A
      PARTICULAR PURPOSE. YOU ARE SOLELY RESPONSIBLE FOR DETERMINING THE
      APPROPRIATENESS OF USING OR REDISTRIBUTING THE WORK AND ASSUME ANY
      RISKS ASSOCIATED WITH YOUR EXERCISE OF PERMISSIONS UNDER THIS LICENSE.

   8. LIMITATION OF LIABILITY. IN NO EVENT AND UNDER NO LEGAL THEORY,
      WHETHER IN TORT (INCLUDING NEGLIGENCE), CONTRACT, OR OTHERWISE,
      UNLESS REQUIRED BY APPLICABLE LAW (SUCH AS DELIBERATE AND GROSSLY
      NEGLIGENT ACTS) OR AGREED TO IN WRITING, SHALL ANY CONTRIBUTOR BE
      LIABLE TO YOU FOR DAMAGES, INCLUDING ANY DIRECT, INDIRECT, SPECIAL,
      INCIDENTAL, OR CONSEQUENTIAL DAMAGES OF ANY CHARACTER ARISING AS A
      RESULT OF THIS LICENSE OR OUT OF THE USE OR INABILITY TO USE THE
      WORK (INCLUDING BUT NOT LIMITED TO DAMAGES FOR LOSS OF GOODWILL,
      WORK STOPPAGE, COMPUTER FAILURE OR MALFUNCTION, OR ANY AND ALL
      OTHER COMMERCIAL DAMAGES OR LOSSES), EVEN IF SUCH CONTRIBUTOR
      HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH DAMAGES.

   9. ACCEPTING WARRANTY OR ADDITIONAL LIABILITY. WHILE REDISTRIBUTING
      THE WORK OR DERIVATIVE WORKS THEREOF, YOU MAY CHOOSE TO OFFER,
      AND CHARGE A FEE FOR, ACCEPTANCE OF SUPPORT, WARRANTY, INDEMNITY,
      OR OTHER LIABILITY OBLIGATIONS AND/OR RIGHTS CONSISTENT WITH THIS
      LICENSE. HOWEVER, IN ACCEPTING SUCH OBLIGATIONS, YOU MAY ACT ONLY
      ON YOUR OWN BEHALF AND ON YOUR SOLE RESPONSIBILITY, NOT ON BEHALF
      OF ANY OTHER CONTRIBUTOR, AND ONLY IF YOU AGREE TO INDEMNIFY,
      DEFEND, AND HOLD EACH CONTRIBUTOR HARMLESS FOR ANY LIABILITY
      INCURRED BY, OR CLAIMS ASSERTED AGAINST, SUCH CONTRIBUTOR BY REASON
      OF YOUR ACCEPTING ANY SUCH WARRANTY OR ADDITIONAL LIABILITY.

   END OF TERMS AND CONDITIONS

   APPENDIX: HOW TO APPLY THE APACHE LICENSE TO YOUR WORK.

      TO APPLY THE APACHE LICENSE TO YOUR WORK, ATTACH THE FOLLOWING
      BOILERPLATE NOTICE, WITH THE FIELDS ENCLOSED BY BRACKETS “[]”
      REPLACED WITH YOUR OWN IDENTIFYING INFORMATION. (DON'T INCLUDE
      THE BRACKETS!)  THE TEXT SHOULD BE ENCLOSED IN THE APPROPRIATE
      COMMENT SYNTAX FOR THE FILE FORMAT. WE ALSO RECOMMEND THAT A
      FILE OR CLASS NAME AND DESCRIPTION OF PURPOSE BE INCLUDED ON THE
      SAME “PRINTED PAGE” AS THE COPYRIGHT NOTICE FOR EASIER
      IDENTIFICATION WITHIN THIRD-PARTY ARCHIVES.

   COPYRIGHT [YYYY] [NAME OF COPYRIGHT OWNER]

   LICENSED UNDER THE APACHE LICENSE, VERSION 2.0 (THE “LICENSE”);
   YOU MAY NOT USE THIS FILE EXCEPT IN COMPLIANCE WITH THE LICENSE.
   YOU MAY OBTAIN A COPY OF THE LICENSE AT

       HTTP://WWW.APACHE.ORG/LICENSES/LICENSE-2.0

   UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN WRITING, SOFTWARE
   DISTRIBUTED UNDER THE LICENSE IS DISTRIBUTED ON AN “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR IMPLIED.
   SEE THE LICENSE FOR THE SPECIFIC LANGUAGE GOVERNING PERMISSIONS AND
   LIMITATIONS UNDER THE LICENSE.

APPLICABLE UPSTREAM NOTICE AND ATTRIBUTION

Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Proof attribution: Genbox (PR 5357), YOHSUKE-TAKAHASHI (PR 6516),
and subsequent Left to Solve contributors.
Original notice: https://github.com/lefttosolve2/open-math-agents/blob/41949cf5a57a3e8bd5c63222e73e1ff314290a92/NOTICE

-/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (Apache-2.0).

Adapted from lefttosolve2/open-math-agents, commit
41949cf5a57a3e8bd5c63222e73e1ff314290a92,
proofs/Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H2.lean.
Strong valuation formalization: Genbox, PR 5357 (merge 98226adfec7b7eb3e58ec827182f018456efed38).
Full perfect-power assembly: YOHSUKE-TAKAHASHI, PR 6516
(merge fb9b6743108e13956aeaa6b03d5e8ca8d6d9a3c2), and subsequent project contributors.
Mathematical source: P. Erdos and J. L. Selfridge, Illinois J. Math. 19 (1975), 292-301.

Changes for Goldbach: split into four task support modules; expose only helpers used
across these module boundaries; place declarations in a task-specific namespace;
replace the upstream target-type dependency by an explicit theorem statement.
Compatibility changes for version 4.36: induction case labels and product monotonicity API.
The original proof and its local resource options are retained.
-/


open scoped BigOperators
open Finset

namespace Conjectures.Goldbach.ErdosSelfridgeProof

/-! # The Erdős–Selfridge theorem for consecutive products

The valuation proof and numerical certificates are adapted from the accepted proof
of Erdős Problem 930 in this repository, PR 5357 (commit
98226adfec7b7eb3e58ec827182f018456efed38). The two boundary cases below
reuse the accepted H1 and H2 proofs of the first reduction of Problem 137.
The mathematical source is P. Erdős and J. L. Selfridge, The product of
consecutive integers is never a power, Illinois J. Math. 19 (1975), 292–301.

The common valuation lemma is stated for the half-open interval used in
Problem 137. It gives both the full perfect-power theorem and the odd-prime
case requested by the project.
-/

noncomputable def ErdosSelfridge.firstPrimeAtLeast (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes k)


open Finset

namespace SylvesterSchur

open scoped Nat.Prime

private theorem lcmUpto_dvd_half_mul_choose (n : ℕ) (hn : 2 ≤ n) :
    Nat.lcmUpto n ∣ Nat.lcmUpto ((n+1)/2) * n.choose (n/2) := by
  let c := (n+1)/2
  have hkn : n/2 ≤ n := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hkn))]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hkn), Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  change Nat.log p n ≤ Nat.log p c + (n.choose (n/2)).factorization p
  by_cases hl : Nat.log p n ≤ Nat.log p c
  · omega
  let j := Nat.log p c + 1
  have hcp : c < p^j := Nat.lt_pow_succ_log_self hp.one_lt c
  have hp_le : p^j ≤ n := Nat.pow_le_of_le_log (by omega) (by dsimp [j]; omega)
  have hlarge : n < p^(j+1) := by
    calc
      n ≤ 2*c := by dsimp [c]; omega
      _ < 2*p^j := Nat.mul_lt_mul_of_pos_left hcp (by decide)
      _ ≤ p^(j+1) := by rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hp.two_le
  have hj : Nat.log p n < j+1 := Nat.log_lt_of_lt_pow (by omega) hlarge
  have hf : 0 < (n.choose (n/2)).factorization p := by
    rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by dsimp [c] at hcp; omega : n/2 < p^j),
      Nat.mod_eq_of_lt (by dsimp [c] at hcp; omega : n - n/2 < p^j)]
    omega
  dsimp [j] at hj
  omega

theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [Nat.lcmUpto]
    have hdiv := lcmUpto_dvd_half_mul_choose n (by omega)
    have hc : (n+1)/2 < n := by omega
    have hchoose : n.choose (n/2) ≤ 4^(n/2) := by
      obtain hn | hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
      · conv_lhs => lhs; rw [hn]
        simpa only [Nat.centralBinom] using (Nat.centralBinom_le_four_pow (n/2))
      · conv_lhs => lhs; rw [hn]
        exact Nat.choose_middle_le_pow (n/2)
    calc
      Nat.lcmUpto n ≤ Nat.lcmUpto ((n+1)/2) * n.choose (n/2) :=
        Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) hdiv
      _ ≤ 4^((n+1)/2) * 4^(n/2) := Nat.mul_le_mul (ih _ hc) hchoose
      _ = 4^n := by rw [← pow_add]; congr 1; omega

private theorem upper_choose_of_factor_bound {n k K : ℕ} (hn : 0 < n)
    (hkn : k ≤ n) (hK : ∀ p ∈ (n.choose k).primeFactors, p ≤ K) :
    n.choose k ≤ 4^(K + 2*n.sqrt) := by
  let L := Nat.lcmUpto n.sqrt
  have hL : L ≠ 0 := Nat.lcmUpto_ne_zero _
  have hM : primorial K ≠ 0 := (primorial_pos K).ne'
  have hdiv : n.choose k ∣ primorial K * L^2 := by
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero hkn)
      (mul_ne_zero hM (pow_ne_zero _ hL))]
    intro p hp
    by_cases hz : (n.choose k).factorization p = 0
    · simp [hz]
    have hFac : p ∈ (n.choose k).primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    have hpM : p ∣ primorial K := by
      apply Nat.dvd_of_mem_primeFactors
      rw [primeFactors_primorial, Nat.mem_primesLE]
      exact ⟨hK p hFac, hp⟩
    have h1 := hp.factorization_pos_of_dvd hM hpM
    have hs : n.sqrt+1 ≤ p^(Nat.log p n.sqrt+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have hp_bound : n < p^(2*(Nat.log p n.sqrt+1)) := by
      calc
        n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
        _ ≤ (p^(Nat.log p n.sqrt+1))^2 := Nat.pow_le_pow_left hs _
        _ = _ := by rw [← pow_mul, Nat.mul_comm]
    have hlog := Nat.log_lt_of_lt_pow hn.ne' hp_bound
    have hf : (n.choose k).factorization p ≤ Nat.log p n := Nat.factorization_choose_le_log
    rw [Nat.factorization_mul hM (pow_ne_zero _ hL), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, nsmul_eq_mul, show L = Nat.lcmUpto n.sqrt from rfl, Nat.factorization_lcmUpto _ hp]
    omega
  calc
    n.choose k ≤ primorial K * L^2 :=
      Nat.le_of_dvd (mul_pos (primorial_pos K) (pow_pos (Nat.lcmUpto_pos _) _)) hdiv
    _ ≤ 4^K * (4^n.sqrt)^2 := Nat.mul_le_mul (primorial_le_four_pow K)
      (Nat.pow_le_pow_left (lcmUpto_le_four_pow _) _)
    _ = 4^(K + 2*n.sqrt) := by rw [← pow_mul, ← pow_add, Nat.mul_comm n.sqrt]

private theorem upper_choose_of_prime_count {n k : ℕ} (hn : 0 < n)
    (hkn : k ≤ n) (hK : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) :
    n.choose k ≤ n^(Nat.primeCounting k) := by
  calc
    n.choose k = ∏ p ∈ (n.choose k).primeFactors, p^(n.choose k).factorization p :=
      by
        rw [← Nat.prod_factorization_eq_prod_primeFactors]
        exact (Nat.prod_factorization_pow_eq_self (Nat.choose_ne_zero hkn)).symm
    _ ≤ ∏ _p ∈ (n.choose k).primeFactors, n :=
      Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hn
    _ ≤ n^(Nat.primeCounting k) := by
      rw [Finset.prod_const, ← Nat.primesLE_card_eq_primeCounting]
      apply pow_right_mono₀ (by omega : 1 ≤ n)
      apply Finset.card_le_card
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨hK p hp, Nat.prime_of_mem_primeFactors hp⟩

/-- Comparison of binomial coefficients when their top arguments are in a given ratio. -/
private theorem choose_ratio {m n k a b : ℕ} (hm : k ≤ m)
    (hmn : m ≤ n) (hab : b ≤ a) (h : a*m ≤ b*n) :
    a^k*m.choose k ≤ b^k*n.choose k := by
  have hprod :
      (∏ i ∈ range k, a*(m-i)) ≤ ∏ i ∈ range k, b*(n-i) := by
    apply Finset.prod_le_prod'
    intro i hi
    have him : i ≤ m := (Nat.le_of_lt (Finset.mem_range.mp hi)).trans hm
    have hin := him.trans hmn
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hsub : b*i ≤ a*i := Nat.mul_le_mul_right _ hab
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  apply (Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k))
  simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hprod

private theorem choose_lower (n k : ℕ) (hkn : k ≤ n) :
    n^k ≤ k^k*n.choose k := by
  simpa using choose_ratio (m := k) (n := n) (k := k) (a := n) (b := k)
    le_rfl hkn hkn (Nat.mul_comm n k).le

private theorem divisor_from_choose {n k p : ℕ} (hp : p.Prime) (hd : p ∣ n.choose k) :
    ∃ i ∈ Finset.range k, p ∣ n-i := by
  have hd' : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  rw [Nat.descFactorial_eq_prod_range] at hd'
  exact (hp.prime.dvd_finsetProd_iff _).mp hd'

end SylvesterSchur

namespace SylvesterSchur

open scoped Nat.Prime

private theorem three_prime_count_lt {k : ℕ} (hk : 2048 ≤ k) :
    3*Nat.primeCounting k < k := by
  have h := Nat.primeCounting_add_le (a := 30) (k := 30) (by decide) (by decide) (k-30)
  rw [Nat.add_sub_of_le (by omega : 30 ≤ k),
    show Nat.primeCounting 30 = 10 by decide, show Nat.totient 30 = 8 by decide] at h
  omega

private theorem forty_succ_le_two_pow (a : ℕ) (ha : 10 ≤ a) : 40*(a+1) ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ]
    omega

private theorem self_le_two_pow_div {k : ℕ} (hk : 2048 ≤ k) : k ≤ 2^(k/40) :=
  (show k ≤ 40*(k/40+1) by omega).trans (forty_succ_le_two_pow _ (by omega))

private theorem pow_near_ratio (k : ℕ) : 4^k*2^(k/4) ≤ 5^k := by
  let q := k/4
  let r := k % 4
  have hk : k = 4*q+r := by dsimp [q,r]; omega
  have hL : 4^k*2^(k/4) = (4^4*2)^q * 4^r := by
    change 4^k*2^q = _
    rw [hk, pow_add, pow_mul, mul_pow]
    ring
  have hR : 5^k = (5^4)^q * 5^r := by rw [hk, pow_add, pow_mul]
  rw [hL, hR]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

private theorem four_pow_split (a b : ℕ) :
    4^(a+2*b) = 4^a*2^(4*b) := by
  rw [pow_add, show (4:ℕ)^(2*b) = 2^(4*b) by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    congr 1
    omega]

private theorem six_sqrt_le {n k : ℕ} (hk : 2048 ≤ k) (h : n^2 ≤ k^3) :
    6*n.sqrt ≤ k := by
  have hsq := Nat.pow_le_pow_left (Nat.sqrt_le' n) 2
  rw [← pow_mul] at hsq
  have he : 1296*k^3 ≤ k^4 := by
    rw [show k^4 = k*k^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : (6*n.sqrt)^4 ≤ k^4 := by
    rw [mul_pow, show (6:ℕ)^4=1296 by decide]
    exact (Nat.mul_le_mul_left _ (hsq.trans h)).trans he
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _) hh

private theorem scaled_sqrt_le {n k a b : ℕ} (hab : a^2*b ≤ k) (hn : n ≤ b*k) :
    a*n.sqrt ≤ k := by
  have h : (a*n.sqrt)^2 ≤ k^2 := by
    rw [mul_pow, pow_two k]
    calc
      a^2*n.sqrt^2 ≤ a^2*n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
      _ ≤ a^2*(b*k) := Nat.mul_le_mul_left _ hn
      _ = (a^2*b)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right _ hab
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) h

private theorem prime_cutoff {n k : ℕ} (hk : 2048 ≤ k)
    (hkn : 2*k ≤ n) (hK : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) :
    ∀ p ∈ (n.choose k).primeFactors, p ≤ n/3 := by
  intro p hp
  by_contra! h
  have hn : n < 3*p := by omega
  have hne : p ≠ 2 := by omega
  have hf := Nat.factorization_choose_of_lt_three_mul hne (hK p hp)
    (show p ≤ n-k by have := hK _ hp; omega) hn
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact hp hf

private theorem large_k_choose_has_factor {n k : ℕ} (hk : 2048 ≤ k) (hkn : 2*k ≤ n) :
    ∃ p ∈ (n.choose k).primeFactors, k < p := by
  by_contra! hK
  have hn : 0 < n := by omega
  have hkN : k ≤ n := by omega
  have hc := Nat.four_pow_lt_mul_centralBinom k (by omega)
  change 4^k < k*(2*k).choose k at hc
  have hu := upper_choose_of_factor_bound hn hkN hK
  have hkp := self_le_two_pow_div hk
  by_cases hWide : k^3 ≤ n^2
  · let a := Nat.primeCounting k
    have hπ : 3*a < k := three_prime_count_lt hk
    have h₁ : n^(a*3) < n^k := pow_lt_pow_right₀ (by omega : 1 < n) (by omega)
    have h₂ : k^(k*3) ≤ n^(k*2) := by
      rw [Nat.mul_comm k 3, Nat.mul_comm k 2, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hWide _
    have hU : n.choose k ≤ n^a := upper_choose_of_prime_count hn hkN hK
    have hl : n^k ≤ n^a*k^k := calc
      n^k ≤ k^k*n.choose k := choose_lower _ _ hkN
      _ ≤ k^k*n^a := Nat.mul_le_mul_left _ hU
      _ = n^a*k^k := Nat.mul_comm _ _
    have hbad := Nat.pow_le_pow_left hl 3
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hbad
    have hlt : n^(a*3)*k^(k*3) < n^(k*3) := by
      calc
        n^(a*3)*k^(k*3) ≤ n^(a*3)*n^(k*2) := Nat.mul_le_mul_left _ h₂
        _ < n^k*n^(k*2) := Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
        _ = n^(k*3) := by rw [← pow_add]; congr 1; omega
    exact (not_lt_of_ge hbad) hlt
  by_cases hFar : 4*k ≤ n
  · have hcmp : 2^k*(2*k).choose k ≤ n.choose k := by
      simpa using choose_ratio (m := 2*k) (n := n) (k := k) (a := 2) (b := 1)
        (by omega) (by omega) (by decide) (by omega)
    have hl : 4^k*2^k < k*n.choose k := calc
      4^k*2^k < (k*(2*k).choose k)*2^k := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = k*(2^k*(2*k).choose k) := by ring
      _ ≤ k*n.choose k := Nat.mul_le_mul_left _ hcmp
    have hs := six_sqrt_le hk (le_of_not_ge hWide)
    have hus : k*n.choose k ≤ 4^k*2^k := calc
      k*n.choose k ≤ 2^(k/40)*4^(k+2*n.sqrt) := Nat.mul_le_mul hkp hu
      _ = 4^k*2^(k/40+4*n.sqrt) := by rw [four_pow_split, pow_add]; ring
      _ ≤ 4^k*2^k := Nat.mul_le_mul_left _ (pow_right_mono₀ (by decide) (by omega))
    exact (not_lt_of_ge hus) hl
  by_cases hNear : 5*k ≤ 2*n
  · have hcm : 5^k*(2*k).choose k ≤ 4^k*n.choose k :=
      choose_ratio (by omega) hkn (by decide) (by omega)
    have hl : 5^k < k*n.choose k := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4^k)
      calc
        4^k*5^k < (k*(2*k).choose k)*5^k := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = k*(5^k*(2*k).choose k) := by ring
        _ ≤ k*(4^k*n.choose k) := Nat.mul_le_mul_left _ hcm
        _ = 4^k*(k*n.choose k) := by ring
    have hs : 20*n.sqrt ≤ k := scaled_sqrt_le (a := 20) (b := 4) (by omega) (by omega)
    have hus : k*n.choose k ≤ 5^k := calc
      k*n.choose k ≤ 2^(k/40)*4^(k+2*n.sqrt) := Nat.mul_le_mul hkp hu
      _ = 4^k*2^(k/40+4*n.sqrt) := by rw [four_pow_split, pow_add]; ring
      _ ≤ 4^k*2^(k/4) := Nat.mul_le_mul_left _ (pow_right_mono₀ (by decide) (by omega))
      _ ≤ 5^k := pow_near_ratio k
    exact (not_lt_of_ge hus) hl
  have hs : 24*n.sqrt ≤ k := scaled_sqrt_le (a := 24) (b := 3) (by omega) (by omega)
  have hUpper := upper_choose_of_factor_bound hn hkN (prime_cutoff hk hkn hK)
  have hLower : 4^k < k*n.choose k :=
    hc.trans_le (Nat.mul_le_mul_left _ (Nat.choose_le_choose k hkn))
  have hus : k*n.choose k ≤ 4^k := calc
    k*n.choose k ≤ 2^(k/40)*4^(n/3+2*n.sqrt) := Nat.mul_le_mul hkp hUpper
    _ = 2^(k/40+2*(n/3+2*n.sqrt)) := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_add]
    _ ≤ 2^(2*k) := pow_right_mono₀ (by decide) (by omega)
    _ = 4^k := by rw [pow_mul]; rfl
  exact (not_lt_of_ge hus) hLower

end SylvesterSchur

namespace SylvesterSchur

open scoped Nat.Prime

private def countUpper (b : ℕ) : ℕ :=
  if b ≤ 210 then Nat.primeCounting b
  else min (10+8*((b-30)/30+1)) (46+48*((b-210)/210+1))

set_option maxRecDepth 10000 in
private theorem prime_count_le_count_upper (b : ℕ) : Nat.primeCounting b ≤ countUpper b := by
  unfold countUpper
  split_ifs with h
  · exact le_rfl
  have h30 := Nat.primeCounting_add_le (a := 30) (k := 30) (by decide) (by decide) (b-30)
  have h210 := Nat.primeCounting_add_le (a := 210) (k := 210) (by decide) (by decide) (b-210)
  rw [Nat.add_sub_of_le (by omega : 30 ≤ b),
    show Nat.primeCounting 30 = 10 by decide, show Nat.totient 30 = 8 by decide] at h30
  rw [Nat.add_sub_of_le (by omega : 210 ≤ b),
    show Nat.primeCounting 210 = 46 by decide, show Nat.totient 210 = 48 by decide] at h210
  exact le_min h30 h210

/-- Dyadic endpoint bounds for intervals of small k. -/
private def CountBounds (a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => 2048 ≤ a
  | (b,t)::l => (16*b)^8 ≤ 2^t ∧ t*countUpper b < 32*a ∧ CountBounds (b+1) l

private theorem endpoint_power_bound {a b t : ℕ} (h₁ : (16*b)^8 ≤ 2^t)
    (h₂ : t*countUpper b < 32*a) : (16*b)^(countUpper b) < 16^a := by
  by_contra! hn
  have hpow := Nat.pow_le_pow_left hn 8
  have hlt : ((16*b)^(countUpper b))^8 < (16^a)^8 := by
    calc
      ((16*b)^countUpper b)^8 = ((16*b)^8)^countUpper b := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (countUpper b)]
      _ ≤ (2^t)^countUpper b := Nat.pow_le_pow_left h₁ _
      _ = 2^(t*countUpper b) := by rw [pow_mul]
      _ < 2^(32*a) := pow_lt_pow_right₀ (by decide) h₂
      _ = (16^a)^8 := by
        rw [show (16:ℕ)=2^4 by decide, ← pow_mul, ← pow_mul]
        congr 1
        omega
  exact (not_lt_of_ge hpow) hlt

private theorem count_bound_of_list (l : List (ℕ × ℕ)) {a k : ℕ} (ha : a ≤ k)
    (hk : k < 2048) (hkp : 0 < k) (hl : CountBounds a l) :
    (16*k)^(Nat.primeCounting k) < 16^k := by
  induction l generalizing a with
  | nil =>
    change 2048 ≤ a at hl
    omega
  | cons z l ih =>
    obtain ⟨b,t⟩ := z
    rcases hl with ⟨hb, ht, hl⟩
    by_cases hkb : k ≤ b
    · calc
        (16*k)^(Nat.primeCounting k) ≤ (16*b)^(Nat.primeCounting k) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hkb) _
        _ ≤ (16*b)^countUpper b := pow_right_mono₀ (by omega)
          ((Nat.monotone_primeCounting hkb).trans (prime_count_le_count_upper b))
        _ < 16^a := endpoint_power_bound hb ht
        _ ≤ 16^k := pow_right_mono₀ (by decide) ha
    · exact ih (by omega) hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem count_table :
    CountBounds 1 [(1, 32), (2, 40), (3, 45), (4, 48), (6, 53), (7, 55), (10, 59),
   (12, 61), (16, 64), (20, 67), (28, 71), (40, 75), (58, 79), (82, 83),
   (126, 88), (192, 93), (210, 94), (239, 96), (269, 97), (299, 98), (419, 102),
   (469, 103), (558, 105), (629, 107), (689, 108), (839, 110), (1024, 112), (1217, 114),
   (1448, 116), (1679, 118), (1889, 120), (2047, 120)] := by
  simp only [CountBounds]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem small_k_wide_choose_has_factor {n k : ℕ} (hk : 0 < k) (hsmall : k < 2048)
    (hn : 16*k ≤ n) : ∃ p ∈ (n.choose k).primeFactors, k < p := by
  by_contra! hK
  let r := Nat.primeCounting k
  have hu : n.choose k ≤ n^r := upper_choose_of_prime_count (by omega) (by omega) hK
  have ht : (16*k)^r < 16^k := count_bound_of_list _ hk hsmall hk count_table
  have hr : r ≤ k := by
    by_contra! h
    have hle : 16^k ≤ (16*k)^r := (Nat.pow_le_pow_left (by omega) _).trans
      (pow_right_mono₀ (by omega) h.le)
    exact (not_lt_of_ge hle) ht
  have hf : k^k < (16*k)^(k-r) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (16*k)^r)
    calc
      (16*k)^r*k^k < 16^k*k^k := Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ = (16*k)^r*(16*k)^(k-r) := by rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hr]
  have hf' := hf.trans_le (Nat.pow_le_pow_left hn (k-r))
  have hlt : n^r*k^k < n^k := calc
    n^r*k^k < n^r*n^(k-r) := Nat.mul_lt_mul_of_pos_left hf' (pow_pos (by omega : 0 < n) _)
    _ = n^k := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hle : n^k ≤ n^r*k^k := (choose_lower n k (by omega)).trans
    ((Nat.mul_le_mul_left _ hu).trans_eq (Nat.mul_comm _ _))
  exact (not_lt_of_ge hle) hlt

/-- A chain of prime witnesses with overlapping intervals under the comparison 15 n < 16 p. -/
private def PrimeChain (N p : ℕ) : List ℕ → Prop
  | [] => p.Prime ∧ 15*N < 16*p
  | q::l => p.Prime ∧ 15*(q-1) < 16*p ∧ PrimeChain N q l

private theorem prime_from_chain (l : List ℕ) {N p n : ℕ} (hpn : p ≤ n) (hnN : n ≤ N)
    (h : PrimeChain N p l) : ∃ q ≤ n, q.Prime ∧ 15*n < 16*q := by
  induction l generalizing p with
  | nil => exact ⟨p,hpn,h.1,by have := h.2; omega⟩
  | cons q l ih =>
    rcases h with ⟨hp,hq,hl⟩
    by_cases hqn : q ≤ n
    · exact ih hqn hl
    · exact ⟨p,hpn,hp,by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem prime_chain_table :
    PrimeChain 32767 127
  [131, 139, 149, 157, 167, 179, 191, 199, 211, 223, 233, 241,
   257, 271, 283, 293, 313, 331, 353, 373, 397, 421, 449, 479,
   509, 541, 577, 613, 653, 691, 733, 773, 823, 877, 929, 991,
   1051, 1117, 1187, 1259, 1327, 1409, 1499, 1597, 1699, 1811, 1931, 2053,
   2179, 2311, 2459, 2621, 2791, 2971, 3169, 3373, 3593, 3833, 4079, 4349,
   4639, 4943, 5273, 5623, 5987, 6379, 6803, 7253, 7727, 8243, 8783, 9349,
   9973, 10631, 11329, 12073, 12853, 13709, 14621, 15583, 16619, 17713, 18869, 20123,
   21433, 22861, 24379, 26003, 27737, 29587, 31547] := by
  simp only [PrimeChain]
  repeat' apply And.intro
  all_goals norm_num1

/-- Each entry covers all widths from the current start up to one below its prime. -/
private def WindowProof (n a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => n < 2*a
  | (i,p)::l => i < a ∧ p.Prime ∧ p ∣ n-i ∧ WindowProof n p l

private theorem window_of_certificate (l : List (ℕ × ℕ)) {n a k : ℕ}
    (hak : a ≤ k) (hnk : 2*k ≤ n) (hl : WindowProof n a l) :
    ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ n-i := by
  induction l generalizing a with
  | nil =>
    change n < 2*a at hl
    omega
  | cons z l ih =>
    obtain ⟨i,p⟩ := z
    rcases hl with ⟨hi,hp,hd,ht⟩
    by_cases hkp : k < p
    · exact ⟨i, Finset.mem_range.mpr (hi.trans_le hak), p, hkp, hp, hd⟩
    · exact ih (by omega) ht

private def WindowTable (a : ℕ) : List (List (ℕ × ℕ)) → Prop
  | [] => 127 ≤ a
  | l::ls => WindowProof a 1 l ∧ WindowTable (a+1) ls

private theorem window_from_table (l : List (List (ℕ × ℕ))) {a n k : ℕ}
    (han : a ≤ n) (hn : n < 127) (hk : 0 < k) (hnk : 2*k ≤ n)
    (hl : WindowTable a l) : ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ n-i := by
  induction l generalizing a with
  | nil =>
    change 127 ≤ a at hl
    omega
  | cons l ls ih =>
    rcases hl with ⟨hw, ht⟩
    by_cases he : n = a
    · subst n
      exact window_of_certificate l hk hnk hw
    · exact ih (by omega) ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem small_window_table :
    WindowTable 0
  [[], [], [(0, 2)], [(0, 3)], [(0, 2), (1, 3)],
   [(0, 5)], [(0, 3), (1, 5)], [(0, 7)], [(0, 2), (1, 7)], [(0, 3), (2, 7)],
   [(0, 5), (3, 7)], [(0, 11)], [(0, 3), (1, 11)], [(0, 13)], [(0, 7), (1, 13)],
   [(0, 5), (2, 13)], [(0, 2), (1, 5), (3, 13)], [(0, 17)], [(0, 3), (1, 17)], [(0, 19)],
   [(0, 5), (1, 19)], [(0, 7), (2, 19)], [(0, 11), (3, 19)], [(0, 23)], [(0, 3), (1, 23)],
   [(0, 5), (2, 23)], [(0, 13), (3, 23)], [(0, 3), (1, 13), (4, 23)], [(0, 7), (5, 23)], [(0, 29)],
   [(0, 5), (1, 29)], [(0, 31)], [(0, 2), (1, 31)], [(0, 11), (2, 31)], [(0, 17), (3, 31)],
   [(0, 7), (4, 31)], [(0, 3), (2, 17), (5, 31)], [(0, 37)], [(0, 19), (1, 37)], [(0, 13), (2, 37)],
   [(0, 5), (3, 37)], [(0, 41)], [(0, 7), (1, 41)], [(0, 43)], [(0, 11), (1, 43)],
   [(0, 5), (2, 43)], [(0, 23), (3, 43)], [(0, 47)], [(0, 3), (1, 47)], [(0, 7), (2, 47)],
   [(0, 5), (3, 47)], [(0, 17), (4, 47)], [(0, 13), (5, 47)], [(0, 53)], [(0, 3), (1, 53)],
   [(0, 11), (2, 53)], [(0, 7), (3, 53)], [(0, 19), (4, 53)], [(0, 29), (5, 53)], [(0, 59)],
   [(0, 5), (1, 59)], [(0, 61)], [(0, 31), (1, 61)], [(0, 7), (2, 61)], [(0, 2), (1, 7), (3, 61)],
   [(0, 13), (4, 61)], [(0, 11), (5, 61)], [(0, 67)], [(0, 17), (1, 67)], [(0, 23), (2, 67)],
   [(0, 7), (3, 67)], [(0, 71)], [(0, 3), (1, 71)], [(0, 73)], [(0, 37), (1, 73)],
   [(0, 5), (2, 73)], [(0, 19), (3, 73)], [(0, 11), (4, 73)], [(0, 13), (5, 73)], [(0, 79)],
   [(0, 5), (1, 79)], [(0, 3), (2, 79)], [(0, 41), (3, 79)], [(0, 83)], [(0, 7), (1, 83)],
   [(0, 17), (2, 83)], [(0, 43), (3, 83)], [(0, 29), (4, 83)], [(0, 11), (5, 83)], [(0, 89)],
   [(0, 5), (1, 89)], [(0, 13), (2, 89)], [(0, 23), (3, 89)], [(0, 31), (4, 89)], [(0, 47), (5, 89)],
   [(0, 19), (6, 89)], [(0, 3), (2, 47), (7, 89)], [(0, 97)], [(0, 7), (1, 97)], [(0, 11), (2, 97)],
   [(0, 5), (3, 97)], [(0, 101)], [(0, 17), (1, 101)], [(0, 103)], [(0, 13), (1, 103)],
   [(0, 7), (2, 103)], [(0, 53), (3, 103)], [(0, 107)], [(0, 3), (1, 107)], [(0, 109)],
   [(0, 11), (1, 109)], [(0, 37), (2, 109)], [(0, 7), (3, 109)], [(0, 113)], [(0, 19), (1, 113)],
   [(0, 23), (2, 113)], [(0, 29), (3, 113)], [(0, 13), (4, 113)], [(0, 59), (5, 113)], [(0, 17), (6, 113)],
   [(0, 5), (2, 59), (7, 113)], [(0, 11), (8, 113)], [(0, 61), (9, 113)], [(0, 41), (10, 113)], [(0, 31), (11, 113)],
   [(0, 5), (3, 61), (12, 113)], [(0, 7), (4, 61), (13, 113)]] := by
  simp only [WindowTable, WindowProof]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem small_k_close_window {n k : ℕ} (hk : 0 < k) (hsmall : k < 2048)
    (hkn : 2*k ≤ n) (hn : n < 16*k) :
    ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ n-i := by
  by_cases ht : 127 ≤ n
  · obtain ⟨p,hpn,hp,hp'⟩ := prime_from_chain _ ht (by omega) prime_chain_table
    have hi : n-p < k := by omega
    refine ⟨n-p, Finset.mem_range.mpr hi, p, by omega, hp, ?_⟩
    have he : n-(n-p)=p := by omega
    rw [he]
  exact window_from_table _ (Nat.zero_le _) (by omega) hk hkn small_window_table

private theorem top_window {n k : ℕ} (hk : 0 < k) (hkn : 2*k ≤ n) :
    ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ n-i := by
  have bridge (h : ∃ p ∈ (n.choose k).primeFactors, k < p) :
      ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ n-i := by
    obtain ⟨p,hp,hpk⟩ := h
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,hi,hd⟩ := divisor_from_choose hprime (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨i,hi,p,hpk,hprime,hd⟩
  by_cases hlarge : 2048 ≤ k
  · exact bridge (large_k_choose_has_factor hlarge hkn)
  by_cases hwide : 16*k ≤ n
  · exact bridge (small_k_wide_choose_has_factor hk (by omega) hwide)
  · exact small_k_close_window hk (by omega) hkn (by omega)

/-- A block of k consecutive integers starting above k has a prime divisor greater than k. -/
theorem exists_large_prime {m k : ℕ} (hm : k < m) (hk : 0 < k) :
    ∃ i ∈ Finset.range k, ∃ p > k, p.Prime ∧ p ∣ m+i := by
  obtain ⟨j,hj,p,hpk,hp,hd⟩ := top_window (n := m+k-1) hk (by omega)
  have hj' := Finset.mem_range.mp hj
  refine ⟨k-1-j, Finset.mem_range.mpr (by omega), p, hpk, hp, ?_⟩
  have he : m+k-1-j = m+(k-1-j) := by omega
  exact he ▸ hd

end SylvesterSchur

namespace ErdosSelfridge

private theorem nextPrime_spec (k : ℕ) :
    k ≤ ErdosSelfridge.firstPrimeAtLeast k ∧ (ErdosSelfridge.firstPrimeAtLeast k).Prime := by
  exact Nat.find_spec (Nat.exists_infinite_primes k)

private theorem interval_factorization_of_unique {n k p m : ℕ}
    (hm : m ∈ Icc (n + 1) (n + k))
    (hunique : ∀ j ∈ Icc (n + 1) (n + k), j ≠ m → ¬ p ∣ j) :
    (∏ j ∈ Icc (n + 1) (n + k), j).factorization p = m.factorization p := by
  rw [Nat.factorization_prod_apply (fun j hj => by
    have := (mem_Icc.mp hj).1
    omega)]
  exact sum_eq_single_of_mem m hm (fun j hj hjm =>
    Nat.factorization_eq_zero_of_not_dvd (hunique j hj hjm))

theorem short_interval (k l n : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) (hn : n ≤ k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  obtain ⟨q, hq, hqlo, hqhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((n + k) / 2) (by omega)
  have hpExists : ∃ p, k ≤ p ∧ p.Prime ∧ n + k < 2 * p ∧ p ≤ n + k := by
    by_cases hqk : k ≤ q
    · exact ⟨q, hqk, hq, by omega, by omega⟩
    · exact ⟨ErdosSelfridge.firstPrimeAtLeast k, (nextPrime_spec k).1, (nextPrime_spec k).2,
        by have := (nextPrime_spec k).1; omega, hend⟩
  obtain ⟨p, hpk, hp, hpbig, hpend⟩ := hpExists
  have hpmem : p ∈ Icc (n + 1) (n + k) := mem_Icc.mpr ⟨by omega, hpend⟩
  refine ⟨p, hpk, hp, ?_⟩
  rw [interval_factorization_of_unique hpmem, hp.factorization_self]
  · exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 1) h; omega
  · intro j hj hjp hdvd
    rcases hdvd with ⟨a, ha⟩
    have hjlo := (mem_Icc.mp hj).1
    have hjhi := (mem_Icc.mp hj).2
    have haPos : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at ha
      omega
    have haOne : a = 1 := by
      by_contra h
      have htwo : 2 ≤ a := by omega
      have := Nat.mul_le_mul_left p htwo
      omega
    exact hjp (by simpa [haOne] using ha)

theorem long_prime_occurs_once {n k p m : ℕ} (hpk : k ≤ p)
    (hm : m ∈ Icc (n + 1) (n + k)) (hpm : p ∣ m) :
    (∏ j ∈ Icc (n + 1) (n + k), j).factorization p = m.factorization p := by
  apply interval_factorization_of_unique hm
  intro j hj hjm hpj
  have hlo := (mem_Icc.mp hm).1
  have hhi := (mem_Icc.mp hm).2
  have hjlo := (mem_Icc.mp hj).1
  have hjhi := (mem_Icc.mp hj).2
  rcases lt_or_gt_of_ne hjm with hlt | hlt
  · have hdiv := Nat.dvd_sub hpm hpj
    have := Nat.le_of_dvd (show 0 < m - j by omega) hdiv
    omega
  · have hdiv := Nat.dvd_sub hpj hpm
    have := Nat.le_of_dvd (show 0 < j - m by omega) hdiv
    omega

private theorem factorization_le_gap {p m j : ℕ}
    (hp : p.Prime) (hjm : j.factorization p ≤ m.factorization p)
    (hne : j ≠ m) :
    j.factorization p ≤ (max j m - min j m).factorization p := by
  rw [← Nat.factorization_pow_self hp (n := j.factorization p)]
  have hjd : p ^ j.factorization p ∣ j := Nat.ordProj_dvd j p
  have hmd : p ^ j.factorization p ∣ m := dvd_trans (pow_dvd_pow p hjm)
    (Nat.ordProj_dvd m p)
  have hgap : (p ^ j.factorization p) ∣ max j m - min j m := by
    rcases le_total j m with h | h
    · simpa [max_eq_right h, min_eq_left h] using Nat.dvd_sub hmd hjd
    · simpa [max_eq_left h, min_eq_right h] using Nat.dvd_sub hjd hmd
  exact ((Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)).2 hgap) p

private theorem prod_erased_gaps {n k m : ℕ}
    (hm : m ∈ Icc (n + 1) (n + k)) :
    (∏ j ∈ (Icc (n + 1) (n + k)).erase m, (max j m - min j m)) =
      (m - (n + 1)).factorial * (n + k - m).factorial := by
  have hlow := (mem_Icc.mp hm).1
  have hhigh := (mem_Icc.mp hm).2
  have hpartition :
      (Icc (n + 1) (n + k)).erase m = Ico (n + 1) m ∪ Icc (m + 1) (n + k) := by
    ext j
    simp only [mem_erase, mem_Icc, mem_union, mem_Ico]
    omega
  have hdisjoint : Disjoint (Ico (n + 1) m) (Icc (m + 1) (n + k)) := by
    rw [disjoint_left]
    intro j hj hj'
    have := (mem_Ico.mp hj).2
    have := (mem_Icc.mp hj').1
    omega
  have hleft :
      (∏ j ∈ Ico (n + 1) m, (max j m - min j m)) = (m - (n + 1)).factorial := by
    rw [← prod_range_add_one_eq_factorial]
    apply prod_bij' (fun j _ => m - j - 1) (fun i _ => m - (i + 1))
    · intro j hj
      have := mem_Ico.mp hj
      exact mem_range.mpr (by omega)
    · intro i hi
      have := mem_range.mp hi
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := mem_Ico.mp hj
      omega
    · intro i hi
      have := mem_range.mp hi
      omega
    · intro j hj
      have := (mem_Ico.mp hj).2
      rw [max_eq_right (by omega), min_eq_left (by omega)]
      omega
  have hright :
      (∏ j ∈ Icc (m + 1) (n + k), (max j m - min j m)) = (n + k - m).factorial := by
    rw [← prod_range_add_one_eq_factorial]
    apply prod_bij' (fun j _ => j - (m + 1)) (fun i _ => m + 1 + i)
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := mem_Icc.mp hj
      omega
    · intro i hi
      omega
    · intro j hj
      have := (mem_Icc.mp hj).1
      rw [max_eq_left (by omega), min_eq_right (by omega)]
      omega
  rw [hpartition, prod_union hdisjoint, hleft, hright]


private theorem factorization_after_max_removal_le {n k p m : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hm : m ∈ Icc (n + 1) (n + k))
    (hmmax : ∀ j ∈ Icc (n + 1) (n + k), j.factorization p ≤ m.factorization p)
    (hS : S ⊆ (Icc (n + 1) (n + k)).erase m)
    (ha : ∀ j ∈ S, a j ∣ j) :
    (∏ j ∈ S, a j).factorization p ≤ (k - 1).factorial.factorization p := by
  let I := (Icc (n + 1) (n + k)).erase m
  let gap (j : ℕ) := max j m - min j m
  have hj0 (j : ℕ) (hj : j ∈ S) : j ≠ 0 := by
    have := (mem_Icc.mp (mem_erase.mp (hS hj)).2).1
    omega
  have ha0 (j : ℕ) (hj : j ∈ S) : a j ≠ 0 := by
    intro h
    have hd := ha j hj
    rw [h, zero_dvd_iff] at hd
    exact hj0 j hj hd
  have hgap0 (j : ℕ) (hj : j ∈ I) : gap j ≠ 0 := by
    have := (mem_erase.mp hj).1
    dsimp [gap]
    omega
  have hF : (∏ j ∈ I, gap j) ∣ (k - 1).factorial := by
    dsimp [I, gap]
    rw [prod_erased_gaps hm]
    have he : m - (n + 1) + (n + k - m) = k - 1 := by
      have := mem_Icc.mp hm
      omega
    rw [← he]
    exact Nat.factorial_mul_factorial_dvd_factorial_add _ _
  have hle : (∏ j ∈ S, a j).factorization p ≤ (∏ j ∈ I, gap j).factorization p := by
    rw [Nat.factorization_prod_apply ha0, Nat.factorization_prod_apply hgap0]
    calc
      ∑ j ∈ S, (a j).factorization p ≤ ∑ j ∈ S, (gap j).factorization p := by
        apply sum_le_sum
        intro j hj
        have h := mem_erase.mp (hS hj)
        exact (((Nat.factorization_le_iff_dvd (ha0 j hj) (hj0 j hj)).2 (ha j hj)) p).trans
          (factorization_le_gap hp (hmmax j h.2) h.1)
      _ ≤ ∑ j ∈ I, (gap j).factorization p := sum_le_sum_of_subset hS
  exact hle.trans (((Nat.factorization_le_iff_dvd
    (prod_ne_zero_iff.mpr hgap0) (Nat.factorial_ne_zero _)).2 hF) p)

theorem small_prime_deletion (n k : ℕ) (hk : 0 < k) (a : ℕ → ℕ)
    (ha : ∀ j ∈ Icc (n + 1) (n + k), a j ∣ j)
    (hsupport : ∀ j ∈ Icc (n + 1) (n + k), ∀ p ≥ k, (a j).factorization p = 0) :
    ∃ S ⊆ Icc (n + 1) (n + k),
      k - ((range k).filter Nat.Prime).card ≤ S.card ∧
        (∏ j ∈ S, a j) ∣ (k - 1).factorial := by
  classical
  let I := Icc (n + 1) (n + k)
  let P := (range k).filter Nat.Prime
  have hI : I.Nonempty := ⟨n + 1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmax (p : ℕ) : ∃ m ∈ I, ∀ j ∈ I, j.factorization p ≤ m.factorization p :=
    exists_max_image I (fun j => j.factorization p) hI
  choose m hm hmmax using hmax
  let D := P.image m
  let S := I \ D
  have hSI : S ⊆ I := sdiff_subset
  have hcardI : I.card = k := by
    simp [I, Nat.card_Icc]
  have hsize : k - P.card ≤ S.card := by
    have h := le_card_sdiff D I
    rw [hcardI] at h
    exact (Nat.sub_le_sub_left card_image_le k).trans h
  refine ⟨S, hSI, hsize, ?_⟩
  have hj0 (j : ℕ) (hj : j ∈ I) : j ≠ 0 := by
    have := (mem_Icc.mp hj).1
    omega
  have ha0 (j : ℕ) (hj : j ∈ S) : a j ≠ 0 := by
    intro hz
    have hd := ha j (hSI hj)
    rw [hz, zero_dvd_iff] at hd
    exact hj0 j (hSI hj) hd
  have hprod0 : (∏ j ∈ S, a j) ≠ 0 := prod_ne_zero_iff.mpr ha0
  apply (Nat.factorization_le_iff_dvd hprod0 (Nat.factorial_ne_zero _)).1
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p < k
    · have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr hpk, hp⟩
      have hD : m p ∈ D := mem_image_of_mem m hpP
      have hSerase : S ⊆ I.erase (m p) := by
        intro j hj
        have hj' := mem_sdiff.mp hj
        exact mem_erase.mpr ⟨fun he => hj'.2 (he ▸ hD), hj'.1⟩
      exact factorization_after_max_removal_le hp (hm p) (hmmax p) hSerase
        (fun j hj => ha j (hSI hj))
    · rw [Nat.factorization_prod_apply ha0, sum_eq_zero]
      · exact Nat.zero_le _
      · exact fun j hj => hsupport j (hSI hj) p (by omega)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private noncomputable def powerFreeExponents (l m : ℕ) : ℕ →₀ ℕ :=
  m.factorization.mapRange (· % l) (Nat.zero_mod l)

private noncomputable def rootExponents (l m : ℕ) : ℕ →₀ ℕ :=
  m.factorization.mapRange (· / l) (Nat.zero_div l)

private theorem powerFreeExponents_le (l m : ℕ) :
    powerFreeExponents l m ≤ m.factorization := by
  intro p
  exact Nat.mod_le _ _

private theorem rootExponents_le (l m : ℕ) :
    rootExponents l m ≤ m.factorization := by
  intro p
  exact Nat.div_le_self _ _

noncomputable def powerFreePart (l m : ℕ) : ℕ :=
  (powerFreeExponents l m).prod (· ^ ·)

noncomputable def powerRoot (l m : ℕ) : ℕ :=
  (rootExponents l m).prod (· ^ ·)

theorem powerFreePart_dvd (l m : ℕ) : powerFreePart l m ∣ m :=
  Nat.prod_pow_dvd_of_le_factorization (powerFreeExponents_le l m)

private theorem powerRoot_dvd (l m : ℕ) : powerRoot l m ∣ m :=
  Nat.prod_pow_dvd_of_le_factorization (rootExponents_le l m)

theorem powerFreePart_factorization (l m p : ℕ) :
    (powerFreePart l m).factorization p = m.factorization p % l := by
  change ((powerFreeExponents l m).prod (· ^ ·)).factorization p =
    (powerFreeExponents l m) p
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (powerFreeExponents_le l m)]

private theorem powerRoot_factorization (l m p : ℕ) :
    (powerRoot l m).factorization p = m.factorization p / l := by
  change ((rootExponents l m).prod (· ^ ·)).factorization p = (rootExponents l m) p
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (rootExponents_le l m)]

theorem powerFreePart_mul_powerRoot (l m : ℕ) (hm : m ≠ 0) :
    powerFreePart l m * powerRoot l m ^ l = m := by
  have ha : powerFreePart l m ≠ 0 :=
    fun h => hm (zero_dvd_iff.mp (h ▸ powerFreePart_dvd l m))
  have hx : powerRoot l m ≠ 0 :=
    fun h => hm (zero_dvd_iff.mp (h ▸ powerRoot_dvd l m))
  have hfac : (powerFreePart l m * powerRoot l m ^ l).factorization = m.factorization := by
    rw [Nat.factorization_mul ha (pow_ne_zero _ hx), Nat.factorization_pow]
    ext p
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
      powerFreePart_factorization, powerRoot_factorization]
    exact Nat.mod_add_div _ _
  have hpos : powerFreePart l m * powerRoot l m ^ l ≠ 0 :=
    mul_ne_zero ha (pow_ne_zero _ hx)
  have h1 := (Nat.factorization_le_iff_dvd hpos hm).1 hfac.le
  have h2 := (Nat.factorization_le_iff_dvd hm hpos).1 hfac.ge
  exact Nat.dvd_antisymm h1 h2

theorem powerFreePart_of_failed_large_prime (n k l : ℕ)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p)
    {m : ℕ} (hm : m ∈ Icc (n + 1) (n + k)) {p : ℕ} (hpk : k ≤ p) :
    (powerFreePart l m).factorization p = 0 := by
  rw [powerFreePart_factorization]
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ m
    · exact Nat.mod_eq_zero_of_dvd (long_prime_occurs_once hpk hm hpm ▸ hf p hpk hp)
    · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem reduce_to_small_prime_parts (n k l : ℕ) (hk : 0 < k)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    ∃ S ⊆ Icc (n + 1) (n + k),
      k - ((range k).filter Nat.Prime).card ≤ S.card ∧
      (∏ j ∈ S, powerFreePart l j) ∣ (k - 1).factorial ∧
      ∀ j ∈ Icc (n + 1) (n + k), powerFreePart l j * powerRoot l j ^ l = j := by
  obtain ⟨S, hS, hcard, hd⟩ := small_prime_deletion n k hk (powerFreePart l)
    (fun j _ => powerFreePart_dvd l j) (fun _ hj _ hp => powerFreePart_of_failed_large_prime n k l hf hj hp)
  exact ⟨S, hS, hcard, hd, fun j hj => powerFreePart_mul_powerRoot l j (by
    have := (mem_Icc.mp hj).1
    omega)⟩

theorem modulus_growth_of_large_prime {n k l p m : ℕ}
    (hk : 0 < k) (hl : 2 ≤ l) (hkp : k < p) (hp : p.Prime)
    (hm : m ∈ Icc (n + 1) (n + k)) (hpm : p ∣ m)
    (hdiv : l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    k ^ l < n := by
  have hm0 : m ≠ 0 := by
    have := (mem_Icc.mp hm).1
    omega
  have hv : 0 < m.factorization p := hp.factorization_pos_of_dvd hm0 hpm
  rw [long_prime_occurs_once hkp.le hm hpm] at hdiv
  have hle : l ≤ m.factorization p := Nat.le_of_dvd hv hdiv
  have hpow : p ^ l ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
    (dvd_trans (pow_dvd_pow p hle) (Nat.ordProj_dvd m p))
  have hl1 : l - 1 + 1 = l := by omega
  have hk1 : k ≤ k ^ (l - 1) := by
    calc
      k = k ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hk (by omega)
  have hh : k ^ l + k < p ^ l := by
    conv_lhs => rw [← hl1, pow_succ]
    conv_rhs => rw [← hl1, pow_succ]
    have hphase : k ^ (l - 1) * (k + 1) < p ^ (l - 1) * p :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hkp (by omega)) (by omega) hp.pos
    rw [Nat.mul_succ] at hphase
    omega
  have := (mem_Icc.mp hm).2
  omega

private theorem square_le_three_pow (t : ℕ) : t ^ 2 ≤ 3 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases h : 2 ≤ t
    · have ht : t ≤ t * t := by
        have := Nat.mul_le_mul_left t (show 1 ≤ t by omega)
        simpa using this
      rw [pow_succ]
      calc
        (t + 1) ^ 2 ≤ 3 * t ^ 2 := by nlinarith
        _ ≤ 3 ^ t * 3 := by omega
    · interval_cases t <;> norm_num

private theorem interval_pow_width {n k l r : ℕ} (hk : 3 ≤ k)
    (hn : k ^ l < n) (hr : 0 < r) (hrl : r < l) :
    ((n : ℝ) + k) ^ r - (n : ℝ) ^ r ≤ (l : ℝ) * k * (n : ℝ) ^ (r - 1) := by
  have hn0 : 0 < n := by omega
  have hnl : l - 1 + 1 = l := by omega
  have ht : l * (r - 1) ≤ k ^ (l - 1) := by
    calc
      l * (r - 1) ≤ (l - 1) ^ 2 := by
        have h₁ : l * (r - 1) ≤ l * (l - 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h₂ : l - 2 + 1 = l - 1 := by omega
        have h₃ : l - 1 + 1 = l := by omega
        nlinarith
      _ ≤ 3 ^ (l - 1) := square_le_three_pow _
      _ ≤ k ^ (l - 1) := Nat.pow_le_pow_left hk _
  have htn : l * (r - 1) * k ≤ n := by
    have h := Nat.mul_le_mul_right k ht
    rw [← pow_succ, hnl] at h
    exact h.trans hn.le
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hkR : 0 ≤ (k : ℝ) := by positivity
  have hlR : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hsum : 0 < (n : ℝ) + k := add_pos_of_pos_of_nonneg hnR hkR
  have hfrac : 0 ≤ (n : ℝ) / ((n : ℝ) + k) := by positivity
  have hbern := one_add_mul_sub_le_pow (a := (n : ℝ) / ((n : ℝ) + k))
    (by linarith : -1 ≤ (n : ℝ) / ((n : ℝ) + k)) (r - 1)
  have hmod : (r : ℝ) / l ≤ 1 + ((r - 1 : ℕ) : ℝ) *
      ((n : ℝ) / ((n : ℝ) + k) - 1) := by
    have htnR : (l : ℝ) * ((r - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast htn
    have hrR : (r : ℝ) + 1 ≤ l := by exact_mod_cast (show r + 1 ≤ l by omega)
    have h₁ : (r : ℝ) / l ≤ 1 - 1 / (l : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hlR]
      simpa using hrR
    refine h₁.trans ?_
    have habs : (n : ℝ) / ((n : ℝ) + k) - 1 =
        -(k : ℝ) / ((n : ℝ) + k) := by field_simp; ring
    rw [habs]
    have h₂ : ((r - 1 : ℕ) : ℝ) * (k : ℝ) / ((n : ℝ) + k) ≤ 1 / (l : ℝ) := by
      rw [div_le_div_iff₀ hsum hlR, one_mul]
      have h := htnR.trans (show (n : ℝ) ≤ n + k by linarith)
      convert h using 1; ring
    rw [neg_div, mul_neg, ← mul_div_assoc, ← sub_eq_add_neg]
    linarith
  have hcoeff : (r : ℝ) * ((n : ℝ) + k) ^ (r - 1) ≤ l * (n : ℝ) ^ (r - 1) := by
    have h := hmod.trans hbern
    rw [div_pow, div_le_div_iff₀ hlR (pow_pos hsum _)] at h
    simpa [mul_comm] using h
  have hwidth := abs_pow_sub_pow_le (a := (n : ℝ) + k) (b := (n : ℝ)) (n := r)
  have hpow : (n : ℝ) ^ r ≤ ((n : ℝ) + k) ^ r := by gcongr; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hpow), add_sub_cancel_left, abs_of_nonneg hkR,
    abs_of_pos hsum, abs_of_pos hnR, max_eq_left (by linarith)] at hwidth
  calc
    ((n : ℝ) + k) ^ r - (n : ℝ) ^ r ≤
        (k : ℝ) * r * ((n : ℝ) + k) ^ (r - 1) := hwidth
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hcoeff hkR

theorem close_powers_same_part {n k l r a u v : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l) (ha : 0 < a)
    (hu : n ^ r < a * u ^ l) (hv : a * v ^ l ≤ (n + k) ^ r) :
    v ≤ u := by
  by_contra! huv
  have hn0 : 0 < n := by omega
  have hnl : l - 1 + 1 = l := by omega
  have hnr : r - 1 + 1 = r := by omega
  have hpower : k * n ^ (r - 1) < a * u ^ (l - 1) := by
    by_contra! h
    have hraised := Nat.pow_le_pow_left h l
    rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, Nat.mul_comm (l - 1) l, pow_mul] at hraised
    have hAC : a * (a * u ^ l) ^ (l - 1) = a ^ l * (u ^ l) ^ (l - 1) := by
      rw [Nat.mul_pow, ← mul_assoc, ← pow_succ', hnl]
    rw [← hAC, ← pow_mul] at hraised
    have hKey : (r - 1) * l + (l - r) = r * (l - 1) := by
      have h1 : (r - 1) * l + l = r * l := by
        rw [← Nat.succ_mul]
        change (r - 1 + 1) * l = r * l
        rw [hnr]
      have h2 : r * (l - 1) + r = r * l := by
        rw [← Nat.mul_succ]
        change r * (l - 1 + 1) = r * l
        rw [hnl]
      omega
    have hh : k ^ l * n ^ ((r - 1) * l) < (n ^ r) ^ (l - 1) := by
      rw [← pow_mul, ← hKey, pow_add, mul_comm (n ^ ((r - 1) * l))]
      have hL : k ^ l < n ^ (l - r) := hn.trans_le (by
        conv_lhs => rw [← pow_one n]
        exact Nat.pow_le_pow_right hn0 (by omega))
      exact Nat.mul_lt_mul_of_pos_right hL (pow_pos hn0 _)
    have hlt := Nat.pow_le_pow_left hu.le (l - 1)
    have hle := Nat.le_mul_of_pos_left ((a * u ^ l) ^ (l - 1)) ha
    omega
  have hkR : (k : ℝ) * (n : ℝ) ^ (r - 1) < (a : ℝ) * (u : ℝ) ^ (l - 1) := by
    exact_mod_cast hpower
  have huR : (n : ℝ) ^ r < (a : ℝ) * (u : ℝ) ^ l := by exact_mod_cast hu
  have hvR : (a : ℝ) * (v : ℝ) ^ l ≤ ((n : ℝ) + k) ^ r := by exact_mod_cast hv
  have hvuR : (u : ℝ) + 1 ≤ v := by exact_mod_cast (show u + 1 ≤ v by omega)
  have hpow : (u : ℝ) ^ l + (l : ℝ) * (u : ℝ) ^ (l - 1) ≤ (v : ℝ) ^ l := by
    calc
      _ ≤ ((u : ℝ) + 1) ^ l := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          (pow_add_mul_le_add_pow (a := (u : ℝ)) (b := 1) (by positivity) (by positivity) l)
      _ ≤ _ := by gcongr
  have hAl := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (a : ℝ) by positivity)
  have hLt := mul_lt_mul_of_pos_left hkR (show 0 < (l : ℝ) by
    exact_mod_cast (show 0 < l by omega))
  have hB := interval_pow_width hk hn hr hrl
  linarith [show (a : ℝ) * ((u : ℝ) ^ l + (l : ℝ) * (u : ℝ) ^ (l - 1)) =
      a * (u : ℝ) ^ l + (l : ℝ) * (a * (u : ℝ) ^ (l - 1)) by ring]

theorem eq_of_close_equal_residues {n k l r A B : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l)
    (hAl : n ^ r < A) (hAh : A ≤ (n + k) ^ r)
    (hBl : n ^ r < B) (hBh : B ≤ (n + k) ^ r)
    (hres : ∀ p, A.factorization p % l = B.factorization p % l) : A = B := by
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have he : powerFreeExponents l A = powerFreeExponents l B := by
    ext p
    exact hres p
  have he' : powerFreePart l A = powerFreePart l B := congrArg (fun f : ℕ →₀ ℕ => f.prod (· ^ ·)) he
  have hAa := powerFreePart_mul_powerRoot l A hA0
  have hBa := powerFreePart_mul_powerRoot l B hB0
  rw [← he'] at hBa
  have ha : 0 < powerFreePart l A := Nat.pos_of_ne_zero (fun h =>
    hA0 (zero_dvd_iff.mp (h ▸ powerFreePart_dvd l A)))
  have h₁ := close_powers_same_part hk hn hr hrl ha (hAa ▸ hAl) (hBa ▸ hBh)
  have h₂ := close_powers_same_part hk hn hr hrl ha (hBa ▸ hBl) (hAa ▸ hAh)
  calc
    A = powerFreePart l A * powerRoot l A ^ l := hAa.symm
    _ = powerFreePart l A * powerRoot l B ^ l := by rw [le_antisymm h₂ h₁]
    _ = B := hBa

private theorem gcd_dvd_prod_gcd (x : ℕ) (Y : Multiset ℕ) :
    Nat.gcd x Y.prod ∣ (Y.map (Nat.gcd x)).prod := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons y Y ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact dvd_trans (gcd_mul_dvd_mul_gcd x y Y.prod) (Nat.mul_dvd_mul_left _ ih)

private theorem multiset_prod_dvd_of_mem {j : ℕ} {S : Multiset ℕ} (hj : j ∈ S) :
    j ∣ S.prod := by
  rw [← Multiset.cons_erase hj, Multiset.prod_cons]
  exact Nat.dvd_mul_right _ _

private theorem gcd_le_interval_length {n k x y : ℕ}
    (hx : x ∈ Icc (n + 1) (n + k)) (hy : y ∈ Icc (n + 1) (n + k))
    (hxy : y ≠ x) : Nat.gcd x y ≤ k := by
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (Nat.le_of_dvd (by omega : 0 < x - y)
      (Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))).trans (by omega)
  · exact (Nat.le_of_dvd (by omega : 0 < y - x)
      (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))).trans (by omega)

private theorem le_pow_card_of_product_subset {S : Multiset ℕ} {q : ℕ}
    (h : ∀ i ∈ S, i ≤ q) : S.prod ≤ q ^ S.card := by
  have h' := Multiset.prod_le_prod_map (fun _ : ℕ => q) h
  simpa only [Multiset.map_const', Multiset.prod_replicate] using h'

private theorem pow_card_le_of_product_subset {S : Multiset ℕ} {q : ℕ}
    (h : ∀ i ∈ S, q ≤ i) : q ^ S.card ≤ S.prod := by
  have h' := Multiset.prod_map_le_prod (fun _ : ℕ => q) h
  simpa only [Multiset.map_const', Multiset.prod_replicate] using h'

private theorem eq_of_equal_products {n k l r : ℕ} (hk : 0 < k) (hn : k ^ l < n)
    (hrl : r < l) (S T : Multiset ℕ) (hS : S.card = r) (hT : T.card = r)
    (hSI : ∀ x ∈ S, x ∈ Icc (n + 1) (n + k))
    (hTI : ∀ x ∈ T, x ∈ Icc (n + 1) (n + k))
    (hprod : S.prod = T.prod) : S = T := by
  classical
  have hdir (U V : Multiset ℕ) (hU : ∀ x ∈ U, x ∈ Icc (n + 1) (n + k))
      (hV : ∀ x ∈ V, x ∈ Icc (n + 1) (n + k)) (hVr : V.card = r)
      (hUV : U.prod = V.prod) : U ≤ V := by
    rw [Multiset.le_iff_count]
    intro x
    by_contra! hbad
    let U' := U - V
    let V' := V - U
    have hx : x ∈ U' := Multiset.count_pos.mp (by
      change 0 < (U - V).count x
      rw [Multiset.count_sub]
      omega)
    have hxnot : x ∉ V' := Multiset.count_eq_zero.mp (by
      change (V - U).count x = 0
      rw [Multiset.count_sub]
      omega)
    have hxI := hU x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have ht (y : ℕ) (hy : y ∈ V') : y ∈ Icc (n + 1) (n + k) :=
      hV y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)
    have h0 : (U ∩ V).prod ≠ 0 := Multiset.prod_ne_zero (by
      intro hz
      have := (mem_Icc.mp (hU 0 ((Multiset.mem_inter.mp hz).1))).1
      omega)
    have hUV' : U'.prod = V'.prod := by
      have hL := congrArg Multiset.prod (Multiset.sub_add_inter U V)
      have hR := congrArg Multiset.prod (Multiset.sub_add_inter V U)
      simp only [Multiset.prod_add] at hL hR
      rw [Multiset.inter_comm V U] at hR
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (hL.trans (hUV.trans hR.symm))
    have hdiv : x ∣ V'.prod := hUV' ▸ multiset_prod_dvd_of_mem hx
    have hgcd : x ∣ (V'.map (Nat.gcd x)).prod := by
      have hg := gcd_dvd_prod_gcd x V'
      rw [Nat.gcd_eq_left hdiv] at hg
      exact hg
    have hpos : 0 < (V'.map (Nat.gcd x)).prod := Nat.pos_of_ne_zero
      (Multiset.prod_ne_zero (by
        intro hz
        obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hz
        exact (Nat.gcd_pos_of_pos_left y (by have := (mem_Icc.mp hxI).1; omega)).ne' hy))
    have hle : (V'.map (Nat.gcd x)).prod ≤ k ^ V'.card := by
      rw [← Multiset.card_map (Nat.gcd x) V']
      apply le_pow_card_of_product_subset
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
      exact gcd_le_interval_length hxI (ht y hy) (fun h => hxnot (h ▸ hy))
    have hv' : V'.card ≤ l := (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans
      (by omega)
    have hPx := ((Nat.le_of_dvd hpos hgcd).trans hle).trans (Nat.pow_le_pow_right hk hv')
    have := (mem_Icc.mp hxI).1
    omega
  exact le_antisymm (hdir S T hSI hTI hT hprod) (hdir T S hTI hSI hS hprod.symm)

theorem interval_products_residue_injective {n k l r : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l) (S T : Multiset ℕ) (hS : S.card = r) (hT : T.card = r)
    (hSI : ∀ x ∈ S, x ∈ Icc (n + 1) (n + k))
    (hTI : ∀ x ∈ T, x ∈ Icc (n + 1) (n + k))
    (hres : ∀ p, S.prod.factorization p % l = T.prod.factorization p % l) : S = T := by
  have hbounds (U : Multiset ℕ) (hU : U.card = r)
      (hUI : ∀ x ∈ U, x ∈ Icc (n + 1) (n + k)) :
      n ^ r < U.prod ∧ U.prod ≤ (n + k) ^ r := by
    have hlo := pow_card_le_of_product_subset (S := U) (q := n + 1) (fun x hx => (mem_Icc.mp (hUI x hx)).1)
    have hhi := le_pow_card_of_product_subset (S := U) (q := n + k) (fun x hx => (mem_Icc.mp (hUI x hx)).2)
    rw [hU] at hlo hhi
    exact ⟨(Nat.pow_lt_pow_left (by omega) (by omega)).trans_le hlo, hhi⟩
  obtain ⟨hSl, hSh⟩ := hbounds S hS hSI
  obtain ⟨hTl, hTh⟩ := hbounds T hT hTI
  exact eq_of_equal_products (by omega) hn hrl S T hS hT hSI hTI
    (eq_of_close_equal_residues hk hn hr hrl hSl hSh hTl hTh hres)

private theorem three_factor_has_large_prime {n : ℕ} (hn : 3 < n) :
    ∃ p m, 3 < p ∧ p.Prime ∧ m ∈ Icc (n + 1) (n + 3) ∧ p ∣ m := by
  by_contra! h
  have hsingle (m : ℕ) (hm : m ∈ Icc (n + 1) (n + 3)) (hm₂ : ¬2 ∣ m) :
      m = 3 ^ m.factorization 3 := by
    apply Nat.eq_pow_of_factorization_eq_single (by have := (mem_Icc.mp hm).1; omega)
    ext p
    by_cases hp : p = 3
    · simp [hp]
    · rw [Finsupp.single_eq_of_ne hp]
      by_cases hprime : p.Prime
      · have hp₂ := hprime.two_le
        by_cases htwo : p = 2
        · subst p
          exact Nat.factorization_eq_zero_of_not_dvd hm₂
        · exact Nat.factorization_eq_zero_of_not_dvd (h p m (by omega) hprime hm)
      · exact Nat.factorization_eq_zero_of_not_prime m hprime
  by_cases he : n % 2 = 0
  · have h1 := hsingle (n + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have h3 := hsingle (n + 3) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have hdiv (i : ℕ) (hi : 1 < 3 ^ i) : 3 ∣ 3 ^ i := by
      cases i with
      | zero => simp at hi
      | succ i => rw [pow_succ]; exact Nat.dvd_mul_left _ _
    have hd1 : 3 ∣ n + 1 := h1 ▸ hdiv _ (by omega)
    have hd3 : 3 ∣ n + 3 := h3 ▸ hdiv _ (by omega)
    have hd := Nat.dvd_sub hd3 hd1
    omega
  · have h2 := hsingle (n + 2) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have hval : (n + 2).factorization 3 ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      omega
    have hd2 : 3 ∣ n + 2 := Nat.dvd_of_factorization_pos hval
    let m := if 4 ∣ n + 1 then n + 3 else n + 1
    have hm : m ∈ Icc (n + 1) (n + 3) := by
      unfold m
      split <;> simp
    have hm₂ : 2 ∣ m := by
      unfold m
      split <;> omega
    have hm₄ : ¬4 ∣ m := by
      unfold m
      split <;> omega
    have hm₃ : ¬3 ∣ m := by
      unfold m
      split <;> omega
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (n := m / 2) (by
      have := (mem_Icc.mp hm).1
      omega)
    have hd : q ∣ m := dvd_trans hqdvd (Nat.div_dvd_of_dvd hm₂)
    have hq₂ : q ≠ 2 := by
      intro heq
      subst q
      have := Nat.mul_dvd_mul_left 2 hqdvd
      rw [Nat.mul_div_cancel' hm₂] at this
      exact hm₄ this
    have hq₃ : q ≠ 3 := fun e => hm₃ (e ▸ hd)
    have hqge := hq.two_le
    exact h q m (by omega) hq hm hd

private theorem valuation_eq_one_of_two_dvd {m : ℕ}
    (hm : m ≠ 0) (h₂ : 2 ∣ m) (h₄ : ¬4 ∣ m) : m.factorization 2 = 1 := by
  have hlo := Nat.prime_two.factorization_pos_of_dvd hm h₂
  have hhi : ¬ 2 ≤ m.factorization 2 := fun h =>
    h₄ ((Nat.prime_two.pow_dvd_iff_le_factorization hm).2 h)
  omega

theorem three_factors (l n : ℕ) (hl : 2 ≤ l) :
    ∃ p, 3 ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + 3), m) p) := by
  have hend : ErdosSelfridge.firstPrimeAtLeast 3 ≤ n + 3 :=
    (Nat.find_min' (Nat.exists_infinite_primes 3) ⟨le_rfl, Nat.prime_three⟩).trans (by omega)
  by_cases hn : n ≤ 3
  · exact short_interval 3 l n (by decide) hl hend hn
  by_contra! h
  obtain ⟨p, m, hpk, hp, hm, hd⟩ := three_factor_has_large_prime (by omega : 3 < n)
  have hgrowth := modulus_growth_of_large_prime (by decide : 0 < 3) hl hpk hp hm hd (h p (by omega) hp)
  have hrest {m : ℕ} (hm : m ∈ Icc (n + 1) (n + 3)) {q : ℕ} (hq : q ≠ 2) :
      m.factorization q % l = 0 := by
    by_cases hqprime : q.Prime
    · have hqlo := hqprime.two_le
      exact powerFreePart_factorization l m q ▸ powerFreePart_of_failed_large_prime n 3 l h hm (by omega)
    · simp [Nat.factorization_eq_zero_of_not_prime m hqprime]
  by_cases he : n % 2 = 0
  · have h₁ : n + 1 ∈ Icc (n + 1) (n + 3) := mem_Icc.mpr ⟨by omega, by omega⟩
    have h₃ : n + 3 ∈ Icc (n + 1) (n + 3) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hres (q : ℕ) : (n + 1).factorization q % l = (n + 3).factorization q % l := by
      by_cases hq : q = 2
      · subst q
        simp [Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ n + 1 by omega),
          Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ n + 3 by omega)]
      · rw [hrest h₁ hq, hrest h₃ hq]
    have heq := eq_of_close_equal_residues (by decide : 3 ≤ 3) hgrowth
      (by decide : 0 < 1) (by omega : 1 < l)
      (A := n + 1) (B := n + 3) (by simp) (by simp) (by simp) (by simp) hres
    omega
  let x := n + 2
  let y := if 4 ∣ n + 1 then n + 3 else n + 1
  let z := if 4 ∣ n + 1 then n + 1 else n + 3
  have hxl : n + 1 ≤ x := by dsimp [x]; omega
  have hxh : x ≤ n + 3 := by dsimp [x]; omega
  have hyl : n + 1 ≤ y := by unfold y; split <;> omega
  have hyh : y ≤ n + 3 := by unfold y; split <;> omega
  have hzl : n + 1 ≤ z := by unfold z; split <;> omega
  have hzh : z ≤ n + 3 := by unfold z; split <;> omega
  have hyz : y ≠ z := by unfold y z; split <;> omega
  have hxy : x ≠ y := by unfold x y; split <;> omega
  have hxz : x ≠ z := by unfold x z; split <;> omega
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hxval : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    dsimp [x]
    omega)
  have hyval : y.factorization 2 = 1 := valuation_eq_one_of_two_dvd hy0
    (by unfold y; split <;> omega) (by unfold y; split <;> omega)
  let t := z.factorization 2 % l
  have htl : t < l := Nat.mod_lt _ (by omega)
  have ht (q : ℕ) : (y ^ t).factorization q % l =
      (x ^ (t - 1) * z).factorization q % l := by
    by_cases hq : q = 2
    · subst q
      rw [Nat.factorization_mul (pow_ne_zero _ hx0) hz0, Nat.factorization_pow, Nat.factorization_pow]
      simp [hxval, hyval, t]
    · rw [Nat.factorization_mul (pow_ne_zero _ hx0) hz0, Nat.factorization_pow, Nat.factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      rw [Nat.mul_mod _ (y.factorization q), Nat.add_mod, Nat.mul_mod _ (x.factorization q)]
      simp [hrest (mem_Icc.mpr ⟨hyl, hyh⟩) hq, hrest (mem_Icc.mpr ⟨hxl, hxh⟩) hq,
        hrest (mem_Icc.mpr ⟨hzl, hzh⟩) hq]
  by_cases ht0 : t = 0
  · have hh (q : ℕ) : x.factorization q % l = z.factorization q % l := by
      by_cases hq : q = 2
      · subst q
        simpa [hxval, t] using ht0.symm
      · rw [hrest (mem_Icc.mpr ⟨hxl, hxh⟩) hq, hrest (mem_Icc.mpr ⟨hzl, hzh⟩) hq]
    exact hxz (eq_of_close_equal_residues (by decide : 3 ≤ 3) hgrowth
      (by decide : 0 < 1) (by omega : 1 < l)
      (A := x) (B := z) (by simp; omega) (by simpa using hxh)
      (by simp; omega) (by simpa using hzh) hh)
  let S := Multiset.replicate t y
  let T := z ::ₘ Multiset.replicate (t - 1) x
  have hS : S.card = t := by simp [S]
  have hT : T.card = t := by simp [T]; omega
  have hSI (j : ℕ) (hj : j ∈ S) : j ∈ Icc (n + 1) (n + 3) := by
    have hj' := Multiset.eq_of_mem_replicate hj
    exact hj' ▸ mem_Icc.mpr ⟨hyl, hyh⟩
  have hTI (j : ℕ) (hj : j ∈ T) : j ∈ Icc (n + 1) (n + 3) := by
    rcases Multiset.mem_cons.mp hj with h | h
    · exact h ▸ mem_Icc.mpr ⟨hzl, hzh⟩
    · exact (Multiset.eq_of_mem_replicate h) ▸ mem_Icc.mpr ⟨hxl, hxh⟩
  have heq := interval_products_residue_injective (by decide : 3 ≤ 3) hgrowth
    (by omega : 0 < t) htl S T hS hT hSI hTI
    (by simpa [S, T, Multiset.prod_replicate, mul_comm] using ht)
  have hmem : z ∈ S := heq ▸ Multiset.mem_cons_self z _
  exact hyz (Multiset.eq_of_mem_replicate hmem).symm


theorem multiset_factorization_mod_eq_zero (l p : ℕ) (S : Multiset ℕ)
    (h0 : ∀ j ∈ S, j ≠ 0) (h : ∀ j ∈ S, j.factorization p % l = 0) :
    S.prod.factorization p % l = 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons j S ih =>
    have hS : S.prod ≠ 0 := Multiset.prod_ne_zero (fun hz => h0 0 (Multiset.mem_cons_of_mem hz) rfl)
    rw [Multiset.prod_cons, Nat.factorization_mul (h0 j (Multiset.mem_cons_self _ _)) hS,
      Finsupp.add_apply, Nat.add_mod, h j (Multiset.mem_cons_self _ _),
      ih (fun q hq => h0 q (Multiset.mem_cons_of_mem hq))
        (fun q hq => h q (Multiset.mem_cons_of_mem hq))]
    simp

theorem counting_obstruction {n k l r : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l) (S P : Finset ℕ)
    (hSI : S ⊆ Icc (n + 1) (n + k))
    (hP : ∀ j ∈ S, ∀ p ∉ P, j.factorization p % l = 0) :
    (S.card + r - 1).choose r ≤ l ^ P.card := by
  classical
  let T := Sym (↑S) r
  let product (x : T) := ((Sym.map (Subtype.val : (↑S) → ℕ) x : Sym ℕ r) : Multiset ℕ)
  have hprodMem (x : T) {j : ℕ} (hj : j ∈ product x) : j ∈ S := by
    change j ∈ (x : Multiset S).map Subtype.val at hj
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hj
    exact v.property
  let f (x : T) (p : P) : Fin l :=
    ⟨(product x).prod.factorization p % l, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hEQ : product x = product y := by
      apply interval_products_residue_injective hk hn hr hrl _ _ Sym.card_coe Sym.card_coe
        (fun _ hj => hSI (hprodMem x hj)) (fun _ hj => hSI (hprodMem y hj))
      intro p
      by_cases hp : p ∈ P
      · exact congrArg Fin.val (congrFun hxy (⟨p, hp⟩ : P))
      · have h0 (z : T) : (product z).prod.factorization p % l = 0 :=
          multiset_factorization_mod_eq_zero l p (product z)
            (fun j hj => by
              have := (mem_Icc.mp (hSI (hprodMem z hj))).1
              omega)
            (fun j hj => hP j (hprodMem z hj) p hp)
        rw [h0 x, h0 y]
    apply Sym.map_injective Subtype.val_injective r
    exact Subtype.ext hEQ
  have h := Fintype.card_le_of_injective f hinj
  simpa [T, Sym.card_sym_eq_choose, Fintype.card_fun] using h

theorem prime_counting_bound_of_failure {n k l r : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    (k + r - 1).choose r ≤ l ^ ((range k).filter Nat.Prime).card := by
  have hcard : (Icc (n + 1) (n + k)).card = k := by
    simp [Nat.card_Icc]
  conv_lhs => rw [← hcard]
  apply counting_obstruction hk hn hr hrl (Icc (n + 1) (n + k)) ((range k).filter Nat.Prime)
    Subset.rfl
  intro j hj p hp
  by_cases hpPrime : p.Prime
  · have hpk : k ≤ p := by
      by_contra! hlt
      exact hp (mem_filter.mpr ⟨mem_range.mpr hlt, hpPrime⟩)
    rw [← powerFreePart_factorization]
    exact powerFreePart_of_failed_large_prime n k l hf hj hpk
  · simp [Nat.factorization_eq_zero_of_not_prime _ hpPrime]


private theorem small_width_large_prime {n k : ℕ} (hk : 3 ≤ k) (hK : k ≤ 5)
    (hn : k < n) :
    ∃ p m, k < p ∧ p.Prime ∧ m ∈ Icc (n + 1) (n + k) ∧ p ∣ m := by
  by_cases h : k ≤ 4
  · obtain ⟨p, m, hp3, hp, hm, hd⟩ := three_factor_has_large_prime (by omega : 3 < n)
    have hpne : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
    have hm' := mem_Icc.mp hm
    exact ⟨p, m, by omega, hp, mem_Icc.mpr ⟨hm'.1, by omega⟩, hd⟩
  have k5 : k = 5 := by omega
  subst k
  have hc : ∀ a : Fin 60, ∃ i : Fin 5,
    ¬3 ∣ a.val + i.val + 1 ∧ ¬4 ∣ a.val + i.val + 1 ∧ ¬5 ∣ a.val + i.val + 1 := by decide
  obtain ⟨i, hi₃, hi₄, hi₅⟩ := hc ⟨n % 60, Nat.mod_lt _ (by decide)⟩
  change ¬3 ∣ n % 60 + i.val + 1 at hi₃
  change ¬4 ∣ n % 60 + i.val + 1 at hi₄
  change ¬5 ∣ n % 60 + i.val + 1 at hi₅
  let m := n + i.val + 1
  have hm₃ : ¬3 ∣ m := by dsimp [m]; omega
  have hm₄ : ¬4 ∣ m := by dsimp [m]; omega
  have hm₅ : ¬5 ∣ m := by dsimp [m]; omega
  have hmlo : n + 1 ≤ m := by dsimp [m]; omega
  have hmhi : m ≤ n + 5 := by dsimp [m]; omega
  have hmI : m ∈ Icc (n + 1) (n + 5) := mem_Icc.mpr ⟨hmlo, hmhi⟩
  let q := if 2 ∣ m then m / 2 else m
  have hq : q ∣ m := by
    unfold q
    split
    · exact Nat.div_dvd_of_dvd (by assumption)
    · exact dvd_rfl
  have hq1 : q ≠ 1 := by unfold q; split <;> omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hq1
  have hpm : p ∣ m := dvd_trans hpd hq
  have hp2 : p ≠ 2 := by
    intro htwo
    subst p
    unfold q at hpd
    split at hpd
    · have h := Nat.mul_dvd_mul_left 2 hpd
      rw [Nat.mul_div_cancel' (show 2 ∣ m by assumption)] at h
      exact hm₄ h
    · contradiction
  have hp3 : p ≠ 3 := fun h => hm₃ (h ▸ hpm)
  have hp5 : p ≠ 5 := fun h => hm₅ (h ▸ hpm)
  have hp4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
  have := hp.two_le
  exact ⟨p, m, by omega, hp, hmI, hpm⟩

private theorem choose_three_gt_sq {l : ℕ} (hl : 3 ≤ l) :
    l ^ 2 < (l + 2).choose (l - 1) := by
  have hs : l + 2 - 3 = l - 1 := by omega
  rw [← hs, Nat.choose_symm (by omega : 3 ≤ l + 2)]
  have he := Nat.choose_mul_factorial_mul_factorial (n := l + 2) (k := 3) (by omega)
  have hfac : (l + 2).factorial = (l + 2) * (l + 1) * l * (l - 1).factorial := by
    have hpred : l = (l - 1).succ := by omega
    have hf : l.factorial = l * (l - 1).factorial := by
      conv_lhs => rw [hpred, Nat.factorial_succ]
      rw [show l - 1 + 1 = l by omega]
    calc
      (l + 2).factorial = (l + 2) * ((l + 1) * l.factorial) := by
        simp only [Nat.factorial_succ]
      _ = _ := by rw [hf]; ac_rfl
  rw [hs, hfac, Nat.mul_left_inj (Nat.factorial_ne_zero _)] at he
  have hpoly : 6 * l ^ 2 < (l + 2) * (l + 1) * l := by
    have h₁ : 6 * l < (l + 2) * (l + 1) := by nlinarith
    have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < l)
    simpa [pow_two, mul_assoc] using h₂
  norm_num [Nat.factorial] at he
  have h' : 6 * l ^ 2 < 6 * (l + 2).choose 3 := by omega
  omega

theorem four_or_five_factors_of_exponent_ge_three (k l n : ℕ) (hk : 4 ≤ k) (hK : k ≤ 5)
    (hl : 3 ≤ l) (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  by_cases hn : n ≤ k
  · exact short_interval k l n (by omega) (by omega) hend hn
  by_contra! h
  obtain ⟨p, m, hpk, hp, hm, hd⟩ := small_width_large_prime (by omega) hK (by omega : k < n)
  have hgrowth := modulus_growth_of_large_prime (by omega) (by omega) hpk hp hm hd (h p hpk.le hp)
  have hcount := prime_counting_bound_of_failure (by omega) hgrowth
    (r := l - 1) (by omega) (by omega) h
  have hpc : ((range k).filter Nat.Prime).card = 2 := by interval_cases k <;> decide
  rw [hpc] at hcount
  have hcho : (l + 2).choose (l - 1) ≤ (k + (l - 1) - 1).choose (l - 1) :=
    Nat.choose_le_choose _ (by omega)
  exact (not_lt_of_ge hcount) ((choose_three_gt_sq hl).trans_le hcho)

theorem five_factors (l n : ℕ) (hl : 2 ≤ l) (hend : ErdosSelfridge.firstPrimeAtLeast 5 ≤ n + 5) :
    ∃ p, 5 ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + 5), m) p) := by
  by_cases hl3 : 3 ≤ l
  · exact four_or_five_factors_of_exponent_ge_three 5 l n (by decide) (by decide) hl3 hend
  have hl2 : l = 2 := by omega
  subst l
  by_cases hn : n ≤ 5
  · exact short_interval 5 2 n (by decide) (by decide) hend hn
  by_contra! h
  obtain ⟨p, m, hpk, hp, hm, hd⟩ :=
    small_width_large_prime (by decide : 3 ≤ 5) (by decide) (by omega : 5 < n)
  have hgrowth := modulus_growth_of_large_prime (by decide) (by decide) hpk hp hm hd (h p hpk.le hp)
  have hcount := prime_counting_bound_of_failure (by decide) hgrowth
    (r := 1) (by decide) (by decide) h
  have hf : ((range 5).filter Nat.Prime).card = 2 := by decide
  rw [hf] at hcount
  norm_num at hcount


theorem not_square_four_factors (n b : ℕ) :
    (∏ j ∈ Icc (n + 1) (n + 4), j) ≠ b ^ 2 := by
  intro hb
  let A := n ^ 2 + 5 * n + 5
  have hd : (∏ j ∈ Icc (n + 1) (n + 4), j) + 1 = A ^ 2 := by
    have h4 := prod_Icc_succ_top (a := n + 1) (b := n + 3) (by omega) (fun j => j)
    have h3 := prod_Icc_succ_top (a := n + 1) (b := n + 2) (by omega) (fun j => j)
    have h2 := prod_Icc_succ_top (a := n + 1) (b := n + 1) (by omega) (fun j => j)
    change (∏ j ∈ Icc (n + 1) (n + 4), j) = _ at h4
    change (∏ j ∈ Icc (n + 1) (n + 3), j) = _ at h3
    change (∏ j ∈ Icc (n + 1) (n + 2), j) = _ at h2
    rw [h4, h3, h2, Icc_self, prod_singleton]
    dsimp [A]
    ring
  rw [hb] at hd
  have hlt : b < A := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hb0 : b ≠ 0 := by
    intro hz
    apply (prod_ne_zero_iff.mpr (fun j hj => by have := (mem_Icc.mp hj).1; omega) :
        (∏ j ∈ Icc (n + 1) (n + 4), j) ≠ 0)
    simp [hb, hz]
  have hineq := Nat.pow_le_pow_left (show b + 1 ≤ A by omega) 2
  nlinarith only [hineq, hd, show 0 < b by omega]

theorem four_factors (l n : ℕ) (hl : 2 ≤ l) (hend : ErdosSelfridge.firstPrimeAtLeast 4 ≤ n + 4) :
    ∃ p, 4 ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + 4), m) p) := by
  by_cases hl3 : 3 ≤ l
  · exact four_or_five_factors_of_exponent_ge_three 4 l n (by decide) (by decide) hl3 hend
  have hl2 : l = 2 := by omega
  subst l
  by_cases hn : n ≤ 4
  · exact short_interval 4 2 n (by decide) (by decide) hend hn
  by_contra! h
  obtain ⟨p, m, hpk, hp, hm, hd⟩ :=
    small_width_large_prime (by decide : 3 ≤ 4) (by decide) (by omega : 4 < n)
  have hlarge := modulus_growth_of_large_prime (by decide) (by decide) hpk hp hm hd (h p hpk.le hp)
  let I := Icc (n + 1) (n + 4)
  let f (j : I) : Fin 2 × Fin 2 :=
    (⟨(j : ℕ).factorization 2 % 2, Nat.mod_lt _ (by decide)⟩,
      ⟨(j : ℕ).factorization 3 % 2, Nat.mod_lt _ (by decide)⟩)
  have hj0 (j : ℕ) (hj : j ∈ I) : j ≠ 0 := by
    have := (mem_Icc.mp hj).1
    omega
  have hout (j : ℕ) (hj : j ∈ I) (p : ℕ) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
      j.factorization p % 2 = 0 := by
    by_cases hp : p.Prime
    · have := hp.two_le
      rw [← powerFreePart_factorization]
      exact powerFreePart_of_failed_large_prime n 4 2 h hj (by omega)
    · simp [Nat.factorization_eq_zero_of_not_prime j hp]
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hlo (a : I) : n < (a : ℕ) := by have := (mem_Icc.mp a.property).1; omega
    have hhi (a : I) : (a : ℕ) ≤ n + 4 := (mem_Icc.mp a.property).2
    apply eq_of_close_equal_residues
      (k := 4) (r := 1) (by decide) hlarge (by decide) (by decide)
      (by simpa using hlo a) (by simpa using hhi a)
      (by simpa using hlo b) (by simpa using hhi b)
    intro p
    by_cases h₂ : p = 2
    · subst p
      exact congrArg (fun z : Fin 2 × Fin 2 => z.1.val) hab
    · by_cases h₃ : p = 3
      · subst p
        exact congrArg (fun z : Fin 2 × Fin 2 => z.2.val) hab
      · rw [hout _ a.property _ h₂ h₃, hout _ b.property _ h₂ h₃]
  have hcard : Fintype.card I = Fintype.card (Fin 2 × Fin 2) := by
    simp [I, Nat.card_Icc]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have sumFirst : (∑ j ∈ I, j.factorization 2 % 2) = 2 := by
    rw [← sum_coe_sort I]
    change (∑ j : I, (e j).1.val) = 2
    rw [Fintype.sum_equiv e _ (fun z => z.1.val) (fun _ => rfl)]
    decide
  have sumSecond : (∑ j ∈ I, j.factorization 3 % 2) = 2 := by
    rw [← sum_coe_sort I]
    change (∑ j : I, (e j).2.val) = 2
    rw [Fintype.sum_equiv e _ (fun z => z.2.val) (fun _ => rfl)]
    decide
  let A := ∏ j ∈ I, j
  have A0 : A ≠ 0 := prod_ne_zero_iff.mpr hj0
  have hmod (p : ℕ) : A.factorization p % 2 = 0 := by
    rw [show A.factorization p = ∑ j ∈ I, j.factorization p from Nat.factorization_prod_apply hj0]
    have hh : (∑ j ∈ I, j.factorization p) ≡ ∑ j ∈ I, j.factorization p % 2 [MOD 2] := by
      apply Nat.ModEq.sum
      intro j _
      simp [Nat.ModEq]
    change _ % 2 = _ % 2 at hh
    rw [hh]
    by_cases h₂ : p = 2
    · simp [h₂, sumFirst]
    · by_cases h₃ : p = 3
      · simp [h₃, sumSecond]
      · rw [sum_eq_zero (fun j hj => hout j hj p h₂ h₃), Nat.zero_mod]
  have hExp : powerFreeExponents 2 A = 0 := by
    ext p
    exact hmod p
  have hFree : powerFreePart 2 A = 1 := by
    simp [powerFreePart, hExp]
  have hPow := powerFreePart_mul_powerRoot 2 A A0
  rw [hFree, one_mul] at hPow
  exact not_square_four_factors n (powerRoot 2 A) hPow.symm


theorem powerFreePart_nonzero {l m : ℕ} (hm : m ≠ 0) :
    powerFreePart l m ≠ 0 :=
  fun h => hm (zero_dvd_iff.mp (h ▸ powerFreePart_dvd l m))

theorem powerFreePart_mul_residue {l x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (powerFreePart l x * powerFreePart l y).factorization p % l =
      (x * y).factorization p % l := by
  rw [Nat.factorization_mul (powerFreePart_nonzero hx) (powerFreePart_nonzero hy),
    Nat.factorization_mul hx hy]
  simp only [Finsupp.add_apply, powerFreePart_factorization]
  exact (Nat.add_mod _ _ _).symm


theorem full_product_powerFreePart_dvd_factorial_mul_primorial_pow (n k l : ℕ)
    (hk : 0 < k) (hl : 0 < l)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    (∏ j ∈ Icc (n + 1) (n + k), powerFreePart l j) ∣
      (k - 1).factorial * ∏ p ∈ (range k).filter Nat.Prime, p ^ (l - 1) := by
  classical
  let I := Icc (n + 1) (n + k)
  let P := (range k).filter Nat.Prime
  have hI : I.Nonempty := ⟨n + 1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have h0 (j : ℕ) (hj : j ∈ I) : powerFreePart l j ≠ 0 := by
    apply powerFreePart_nonzero
    have := (mem_Icc.mp hj).1
    omega
  have hP0 (q : ℕ) (hq : q ∈ P) : q ^ (l - 1) ≠ 0 :=
    pow_ne_zero _ (mem_filter.mp hq).2.ne_zero
  have hR0 : (∏ q ∈ P, q ^ (l - 1)) ≠ 0 := prod_ne_zero_iff.mpr hP0
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr h0)
    (mul_ne_zero (Nat.factorial_ne_zero _) hR0)).1
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p < k
    · have hp' : p ∈ P := mem_filter.mpr ⟨mem_range.mpr hpk, hp⟩
      obtain ⟨m, hm, hmmax⟩ := exists_max_image I (fun j => j.factorization p) hI
      have hF := factorization_after_max_removal_le hp hm hmmax
        (S := I.erase m) Subset.rfl (fun j _ => powerFreePart_dvd l j)
      have hF0 (j : ℕ) (hj : j ∈ I.erase m) : powerFreePart l j ≠ 0 :=
        h0 j (mem_of_mem_erase hj)
      rw [Nat.factorization_prod_apply hF0] at hF
      have hR : (∏ q ∈ P, q ^ (l - 1)).factorization p = l - 1 := by
        rw [Nat.factorization_prod_apply hP0]
        calc
          _ = (p ^ (l - 1)).factorization p := by
            apply sum_eq_single_of_mem p hp'
            intro q hq hqp
            rw [(mem_filter.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          _ = _ := Nat.factorization_pow_self hp
      change (∏ j ∈ I, powerFreePart l j).factorization p ≤
        ((k - 1).factorial * ∏ q ∈ P, q ^ (l - 1)).factorization p
      rw [Nat.factorization_prod_apply h0, Nat.factorization_mul (Nat.factorial_ne_zero _) hR0,
        Finsupp.add_apply, hR]
      rw [← sum_erase_add _ _ hm]
      have h := Nat.mod_lt (m.factorization p) hl
      rw [powerFreePart_factorization]
      omega
    · change (∏ j ∈ I, powerFreePart l j).factorization p ≤ _
      rw [Nat.factorization_prod_apply h0, sum_eq_zero]
      · exact Nat.zero_le _
      · exact fun j hj => powerFreePart_of_failed_large_prime n k l hf hj (by omega)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _


theorem scaled_prod_ge_of_card_below (A : Finset ℕ) (D a b : ℕ) (ha : 0 < a)
    (hA : ∀ j ∈ A, 0 < j)
    (hcount : ∀ x, a * (A.filter (· ≤ x)).card ≤ b * x + D) :
    a ^ (A.card - D) * (A.card - D).factorial ≤ b ^ (A.card - D) * A.prod id := by
  classical
  let e := A.orderEmbOfFin rfl
  have ranked (i : Fin A.card) : a * (i.val + 1) ≤ b * e i + D := by
    let f : Fin (i.val + 1) ↪ ℕ :=
      ⟨fun j => e ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩,
        fun j z h => Fin.ext (congrArg (fun z : Fin A.card => z.val) (e.injective h))⟩
    have hsub : Finset.univ.map f ⊆ A.filter (· ≤ e i) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp ha
      apply mem_filter.mpr
      exact ⟨A.orderEmbOfFin_mem rfl _, e.monotone (by
        change j.val ≤ i.val
        omega)⟩
    have h := card_le_card hsub
    simp only [card_map, card_univ, Fintype.card_fin] at h
    exact (Nat.mul_le_mul_left _ h).trans (hcount _)
  let m := A.card - D
  let g : Fin m ↪ ℕ :=
    ⟨fun j => e ⟨D + j.val, by have := j.isLt; dsimp [m] at this; omega⟩,
      fun j z h => Fin.ext (by
        have h' := congrArg Fin.val (e.injective h)
        change D + j.val = D + z.val at h'
        omega)⟩
  have hmono (i : Fin m) : a * (i.val + 1) ≤ b * g i := by
    have h := ranked ⟨D + i.val, by have := i.isLt; dsimp [m] at this; omega⟩
    change a * (D + i.val + 1) ≤ b * g i + D at h
    rw [show a * (D + i.val + 1) = a * D + a * (i.val + 1) by ring] at h
    have hD : D ≤ a * D := Nat.le_mul_of_pos_left _ ha
    omega
  have hA' : Finset.univ.map g ⊆ A := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp ha
    exact A.orderEmbOfFin_mem rfl _
  have hmul : (∏ i : Fin m, a * (i.val + 1)) = a ^ m * m.factorial := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]
  change a ^ m * m.factorial ≤ b ^ m * A.prod id
  rw [← hmul]
  calc
    (∏ i : Fin m, a * (i.val + 1)) ≤ ∏ i : Fin m, b * g i :=
      prod_le_prod (fun i _ => hmono i)
    _ = b ^ m * (Finset.univ.map g).prod id := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_map]
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le' hA' (fun _ hj _ => hA _ hj))


end ErdosSelfridge

end Conjectures.Goldbach.ErdosSelfridgeProof

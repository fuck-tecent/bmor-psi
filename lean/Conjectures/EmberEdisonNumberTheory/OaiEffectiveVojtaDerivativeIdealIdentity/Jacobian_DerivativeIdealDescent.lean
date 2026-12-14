import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaDerivativeIdealIdentity.Jacobian_DerivativeIdealFiltration
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}



section
variable (i : σ) (k : Fin s)

private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ k.val)) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))

private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ k.val)) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp

end

private theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p F e d (r - n * ((p : ℝ) ^ Fin.val k)) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

 

private theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val k)) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump a * ((p : ℝ) ^ Fin.val k)) (r - a * ((p : ℝ) ^ Fin.val l)) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val k)) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    
    have col (x : Fin (n + 1)) : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val k)) (r - a * ((p : ℝ) ^ Fin.val l)) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by
        have hxa : x.val ≤ a := (Nat.lt_succ_iff.mp x.isLt).trans (Nat.lt_succ_iff.mp hn)
        have hmul : (x.val : ℝ) * (p : ℝ) ^ l.val ≤ (a : ℝ) * (p : ℝ) ^ l.val :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxa) (by positivity)
        exact sub_le_sub_left hmul r)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val k)) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump^[t.card] a * ((p : ℝ) ^ Fin.val k)) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val l)) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)


 

private theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val k)) ((p : ℝ) ^ Fin.val k) f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val k)) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val k)) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, pow_ne_zero _ hq₀, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val k)), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

 

private theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e d (r - t.card * ((p : ℝ) ^ Fin.val k)) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        (add_mul), one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

 
private theorem descend (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val k)) ((p : ℝ) ^ Fin.val k) f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F (e + 1) (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val l)) ((p : ℝ) ^ Fin.val l) g := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_all hkl ha hf₀ hf
  obtain ⟨u, hu₀, hu, _, hbase⟩ := kill_base hq₀ hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  have hp := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, hu.root⟩

 





theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p F e (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      IdealRep p F ((p : ℝ) ^ (s - 1) * (rise (Fintype.card σ))^[k] a)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s - 1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp)
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

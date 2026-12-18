import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer006
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src067

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {a : ℕ} {k l : Fin s}

structure WCarrier (p : ℕ) [Fact p.Prime] (m : σ → ℕ) (d r : ℝ)
    (f g : WP σ s K) : Prop where
  ne : g ≠ 0
  box : WBox p m d g
  rep : WRep p m d r f g

namespace WCarrier

theorem mono (hf : WCarrier p m d r f g) (he : d ≤ e) (ht : r ≤ t) :
    WCarrier p m e t f g :=
  ⟨hf.ne, hf.box.mono he, hf.rep.mono he ht⟩

omit [DecidableEq σ] in
private theorem preserve (i : σ) (k : Fin s) {j : σ} {l : Fin s}
    (hf : D p j l g = 0) (n : ℕ) : D p j l ((D p i k)^[n] g) = 0 := by
  rw [(commute_D p j i l k).iterate_right n g, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (i : σ) (k : Fin s) (hf : g ≠ 0)
    (ha : (D p i k)^[a] g = 0) :
    ∃ n < a, (D p i k)^[n] g ≠ 0 ∧ ∀ j > n, (D p i k)^[j] g = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] g = 0
    · obtain ⟨n,hn,h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro j hj
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

variable [CharP K p]

theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : WCarrier p m (a*((p : ℝ) ^ Fin.val (k : Fin s))) r f g) :
    ∃ q, WCarrier p m (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r + a*((p : ℝ) ^ Fin.val (l : Fin s))) f q ∧
      D p i k q = 0 ∧ ∀ j, D p j k g = 0 → D p j k q = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne
    (iterate_D_eq_zero_of_energy i k (by omega) a hf.box.en)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] g)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) g n hne hkill
  have hM (x y : Fin (n + 1)) : WBox p m (a*((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
    (hf.box.iter i k _).iter i l _
  have hb : ((n:ℝ)+1)*(a*((p : ℝ) ^ Fin.val (k : Fin s))) ≤ jump a * ((p : ℝ) ^ Fin.val (k : Fin s)) := by
    rw [jump, Nat.cast_mul, Nat.cast_add_one, mul_assoc]
    gcongr; omega
  have hr (x : Fin (n+1)) : WRep p m (a*((p : ℝ) ^ Fin.val (k : Fin s))) (r + a*((p : ℝ) ^ Fin.val (l : Fin s))) f (M x 0) :=
    (hf.rep.iter i l x.val).mono le_rfl (by gcongr; omega)
  refine ⟨M.det, ⟨hne', (WBox.det hM).mono ?_, (WRep.det_col hM hr).mono hb le_rfl⟩, hz, ?_⟩
  · simpa using hb
  · intro j hj
    exact killed_det _ M (fun x y => preserve i l (preserve i k hj _) _)

theorem eliminate_set (hkl : k.val = l.val + 1) (hf : WBox p m (a*((p : ℝ) ^ Fin.val (k : Fin s))) f)
    (hne : f ≠ 0) (u : Finset σ) :
    ∃ q, WCarrier p m (jump^[u.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (jump^[u.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) f q ∧
      ∀ i ∈ u, D p i k q = 0 := by
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨f, ⟨hne, hf, WRep.refl (by positivity) (by positivity)⟩, by simp⟩
  | @insert i u hi ih =>
    obtain ⟨g,hg,hkill⟩ := ih
    obtain ⟨q,hq,hqi,hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hi, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

variable [NeZero s]

theorem kill_base (hf : WCarrier p m d r f g) (h : ∀ i, D p i k g = 0)
    (u : Finset σ) :
    ∃ q, WCarrier p m d (r + u.card * ((p : ℝ) ^ Fin.val (k : Fin s))) f q ∧ (∀ i, D p i k q = 0) ∧
      ∀ i ∈ u, D p i 0 q = 0 := by
  induction u using Finset.induction_on with
  | empty => exact ⟨g, by simpa, h, by simp⟩
  | @insert i u hi ih =>
    obtain ⟨q, hq, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hq.ne he
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_, ⟨hne, hq.box.iter i 0 n, (hq.rep.iter i 0 n).mono le_rfl ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n+1) (by omega)
      · exact preserve i 0 (hbase j h) n

theorem descend [Fintype σ] [PerfectRing K p] (hkl : k.val = l.val + 1)
    (ha : jump^[Fintype.card σ] a ≤ p) (hne : f ≠ 0) (hf : WBox p m (a*((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    ∃ q, q ≠ 0 ∧ WBox p m (jump^[Fintype.card σ] a * ((p : ℝ) ^ Fin.val (l : Fin s))) q ∧
      WRep p m (jump^[Fintype.card σ] a * ((p : ℝ) ^ Fin.val (k : Fin s)))
        (((Fintype.card σ:ℝ)+1)*((p : ℝ) ^ Fin.val (k : Fin s))) f (q^p) := by
  obtain ⟨g,hg,hkill⟩ := eliminate_set hkl hf hne Finset.univ
  obtain ⟨u,hu,_,hbase⟩ := kill_base hg (fun i => hkill i (Finset.mem_univ i)) Finset.univ
  obtain ⟨q,rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ] at hu
  have hb := hu.box
  rw [hkl, pow_succ', mul_left_comm] at hb
  refine ⟨q, (pow_ne_zero_iff (Fact.out (p := p.Prime)).ne_zero).mp hu.ne, hb.root,
    hu.rep.mono le_rfl ?_⟩
  rw [add_mul, one_mul, add_comm _ (_ * ((p : ℝ) ^ Fin.val (k : Fin s)))]
  exact add_le_add_right (by rw [hkl, pow_succ']; gcongr) _

end WCarrier
end Singmaster
end

end Src067

section Src068

namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt

private theorem selector_weight {σ : Type*} [DecidableEq σ] (i : σ) (t : σ →₀ ℕ) :
    Finsupp.weight (fun j : σ => if j = i then (1:ℝ) else 0) t = (t i : ℝ) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hi : i ∈ t.support
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [hj]
  · have hzero := Finsupp.notMem_support_iff.mp hi
    rw [hzero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    simp [hne]

theorem base_of_energy {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [NeZero s]
    [Fact p.Prime] {a : ℕ} {m : σ → ℕ} {f : WP σ s K}
    (ha : a < p) (he : Deg (energy p) (a:ℝ) f)
    (hd : ∀ i, Deg (scaledWt p (fun j => if j=i then 1 else 0)) ((a:ℝ)*(m i:ℝ)) f) :
    ∃ B : MvPolynomial σ K, rename (fun i => (i,(0:Fin s))) B = f ∧
      ∀ i, B.degreeOf i ≤ a*m i := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  obtain ⟨B,rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i,(0:Fin s)))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i,k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have hk' : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have hkp : (1:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast hk'
        have hpow : (p:ℝ) ≤ (p:ℝ)^k.val := by
          simpa only [pow_one] using pow_le_pow_right₀ hp hk'
        have hw : (p:ℝ)^k.val ≤ energy p (i,k) := by
          change (p:ℝ)^k.val ≤ (k.val:ℝ)*(p:ℝ)^k.val
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hkp (pow_nonneg (by positivity) _)
        have hb := he.le_of_mem_vars (energy_nonneg p) hik
        have ha' : (a:ℝ) < p := by exact_mod_cast ha
        exact (ha'.not_ge ((hpow.trans hw).trans hb)).elim)
  refine ⟨B,rfl,?_⟩
  intro i
  have h := (hd i).rename (v := fun j => if j = i then (1:ℝ) else 0) (j := Prod.fst)
    (fun j => by
      change (if j.1 = i then (1:ℝ) else 0) ≤
        (if j.1 = i then (1:ℝ) else 0) * (p:ℝ)^j.2.val
      split <;> simp [one_le_pow₀ hp])
  rw [rename_rename, show Prod.fst ∘ (fun i : σ => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  rw [degreeOf_le_iff]
  intro t ht
  have h' := h t ht
  change Finsupp.weight (fun j => if j = i then (1:ℝ) else 0) t ≤ _ at h'
  rw [selector_weight] at h'
  exact_mod_cast h'

theorem rename_base_pow_eq_eval₂_frobenius {σ K : Type*} [Field K] {p s : ℕ}
    [NeZero s] [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) :
    (rename (fun i => (i,(0:Fin s))) B)^(p^k) =
      eval₂ (C.comp (iterateFrobenius K p k)) (fun i => (X (i,(0:Fin s)))^(p^k)) B := by
  let F := (iterateFrobenius (WP σ s K) p k).comp
    (rename (fun i : σ => (i,(0:Fin s)))).toRingHom
  have hF : F = eval₂Hom (C.comp (iterateFrobenius K p k))
      (fun i => (X (i,(0:Fin s)))^(p^k)) := by
    apply ringHom_ext
    · intro c
      change (rename (fun i : σ => (i,(0:Fin s))) (C c))^(p^k) = _
      rw [rename_C, eval₂Hom_C, RingHom.comp_apply]
      exact (map_pow (C : K →+* WP σ s K) c (p^k)).symm
    · intro i
      change (rename (fun i : σ => (i,(0:Fin s))) (X i : MvPolynomial σ K))^(p^k) = _
      simp
  exact DFunLike.congr_fun hF B

theorem rename_base_pow_eq_aeval_map_frobenius {σ K : Type*} [Field K] {p s : ℕ}
    [NeZero s] [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) :
    (rename (fun i => (i,(0:Fin s))) B)^(p^k) =
      aeval (fun i => ((X (i,(0:Fin s))) : WP σ s K)^(p^k))
        (MvPolynomial.map (iterateFrobenius K p k) B) := by
  rw [rename_base_pow_eq_eval₂_frobenius, aeval_def, algebraMap_eq, eval₂_map]

theorem degreeOf_map_iterateFrobenius_le {σ K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) (i : σ) :
    (MvPolynomial.map (iterateFrobenius K p k) B).degreeOf i ≤ B.degreeOf i := by
  rw [degreeOf_le_iff]
  intro t ht
  exact (degreeOf_le_iff.mp le_rfl) t (support_map_subset _ _ ht)

end Singmaster

end Src068

section Src069

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {a : ℕ} {k l : Fin s}

def elimCost (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => jump^[n] a + elimCost n k (jump^[n] a)

variable [Fintype σ] [NeZero s] [CharP K p] [PerfectRing K p]

theorem witt_project_power {k : ℕ} (hk : k < s) (ha : elimCost (Fintype.card σ) k a < p)
    (hne : f ≠ 0) (hf : WBox p m (a*(p:ℝ)^k) f) :
    ∃ B : MvPolynomial σ K, B ≠ 0 ∧
      (∀ i, B.degreeOf i ≤ elimCost (Fintype.card σ) k a * m i) ∧
      WRep p m (elimCost (Fintype.card σ) k a * (p:ℝ)^k) ((((Fintype.card σ):ℝ)+1)*k*(p:ℝ)^k)
        f ((rename (fun i => (i,(0:Fin s))) B)^(p^k)) := by
  induction k generalizing a f with
  | zero =>
    rw [elimCost] at ha
    rw [pow_zero, mul_one] at hf
    obtain ⟨B,hB,hd⟩ := base_of_energy ha hf.en hf.axis
    refine ⟨B,fun hb => hne (hB.symm.trans (by rw [hb,map_zero])),hd,?_⟩
    rw [pow_zero p,pow_one,hB]
    exact WRep.refl (by positivity) (by positivity)
  | succ k ih =>
    let j := jump^[(Fintype.card σ)] a
    let c := elimCost (Fintype.card σ) k j
    change j+c < p at ha
    have hk' : k < s := by omega
    obtain ⟨g,hg,hbg,hr⟩ := WCarrier.descend
      (k := ⟨k+1,hk⟩) (l := ⟨k,hk'⟩) (a := a) rfl (show j ≤ p by omega) hne hf
    obtain ⟨B,hB,hd,hrep⟩ := ih (a := j) hk' (by change c < p; omega) hg hbg
    refine ⟨B,hB, fun i => (hd i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),?_⟩
    rw [pow_succ p k, pow_mul]
    refine (hr.trans hrep.pth).mono ?_ ?_
    · change (p:ℝ) * (c * (p:ℝ)^k) + j * (p:ℝ)^(k+1) ≤ (↑(j+c):ℝ) * (p:ℝ)^(k+1)
      rw [Nat.cast_add]; apply le_of_eq; ring
    · change (((Fintype.card σ):ℝ)+1)*(p:ℝ)^(k+1) + p*((((Fintype.card σ):ℝ)+1)*k*(p:ℝ)^k)
        ≤ (((Fintype.card σ):ℝ)+1)*↑(k+1)*(p:ℝ)^(k+1)
      rw [Nat.cast_add_one]; apply le_of_eq; ring

theorem witt_projection {m : Fin 2 → ℕ} {f : WP (Fin 2) s K}
    (ha : elimCost 2 (s-1) a < p)
    (hne : f ≠ 0) (hf : WBox p m (a*(p:ℝ)^(s-1)) f) :
    ∃ (B : MvPolynomial (Fin 2) K) (u : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K),
      B ≠ 0 ∧ (∀ i, B.degreeOf i ≤ elimCost 2 (s-1) a * m i) ∧
      (∀ b, WBox p m (elimCost 2 (s-1) a * (p:ℝ)^(s-1)) (u b)) ∧
      aeval (fun i => ((X (i,(0:Fin s))) : WP (Fin 2) s K)^(p^(s-1))) B =
        ∑ b ∈ invSupport p f with Finsupp.weight (wt p) b ≤ 4*s*(p:ℝ)^(s-1),
          u b * invDeriv p b f := by
  have hk : s-1 < s := Nat.sub_lt (NeZero.pos _) (by decide)
  obtain ⟨B,hB,hd,hr⟩ := witt_project_power hk (by simpa using ha) hne hf
  rw [Fintype.card_fin] at hd hr
  have ht : ((↑(2:ℕ):ℝ)+1)*↑(s-1)*(p:ℝ)^(s-1) ≤ 4*s*(p:ℝ)^(s-1) := by
    have hs : (↑(s-1):ℝ) ≤ s := Nat.cast_le.mpr (Nat.sub_le _ _)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) s]) (by positivity)
  obtain ⟨u,hu,hru⟩ := (hr.mono le_rfl ht).coefficients
  rw [rename_base_pow_eq_aeval_map_frobenius] at hru
  refine ⟨MvPolynomial.map (iterateFrobenius K p (s-1)) B, u, ?_, ?_, hu, hru⟩
  · intro hz
    exact hB (MvPolynomial.map_injective _ (RingHom.injective _) (hz.trans (map_zero _).symm))
  · exact fun i => (degreeOf_map_iterateFrobenius_le B _ _).trans (hd i)

end Singmaster
end

end Src069

section Src070

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

theorem WBox.shift {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime]
    {d : ℝ} {m : σ → ℕ} {f : WP σ s K} (hf : WBox p m d f) (z : σ → W p s K) :
    WBox p m d (Witt.shift z f) :=
  ⟨hf.en.shift_energy z,fun i => (hf.axis i).shift_scaled (fun _ => by split <;> norm_num) z⟩

variable {K : Type*} [Field K] {p s q : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {m : Fin 2 → ℕ} {f : WP (Fin 2) s K}

def slotOrder (p s q : ℕ) := (200*q+s)*p^(s-1)
def slotFactor (s q : ℕ) := 1600*s*q

structure WittSource (p : ℕ) [Fact p.Prime] (m : Fin 2 → ℕ)
    (q : ℕ) (f : WP (Fin 2) s K) : Prop where
  ne : f ≠ 0
  en : Deg (energy p) (slotFactor s q * (p:ℝ)^(s-1)) f
  axis : ∀ i, Deg (wAxis p i) (2*q*(p:ℝ)^(s-1) * m i) f
  order : ∀ a : Count.Exps s, weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1) →
    ∀ u : Fin 2 → ℕ, (∀ i, u i < 5*m i) →
      WPairLow p (slotOrder p s q : ℝ)
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))

theorem exists_witt_source (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : 2 ≤ s) (hq : 0 < q) (hm : ∀ i, 1200 ≤ m i)
    (hsq : s*(4*s+1) ≤ 200*q) (hsq' : s^2 ≤ 200*q)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, WittSource p m q f := by
  let J := Fin (5*m 0) × Fin (5*m 1)
  let z : J → Fin 2 → W p s K := fun j => ![(j.1.val:W p s K), (j.2.val:W p s K)]
  have hJ : Fintype.card J ≤ 25*m 0*m 1 := by
    simp only [J,Fintype.card_prod,Fintype.card_fin]
    apply le_of_eq
    ring
  obtain ⟨f,hne,he,hx,hy,hwin⟩ :=
    exists_slot_source_parameters z hs hq (hm 0) (hm 1) hsq hsq' hJ hscale
  refine ⟨f,hne,?_,?_,?_⟩
  · simpa only [slotFactor,Nat.cast_mul,Nat.cast_pow] using he
  · refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
    · rw [wAxis_zero_eq_xWt]
      convert hx using 1
      push_cast; ring
    · rw [wAxis_one_eq_yWt]
      convert hy using 1
      push_cast; ring
  · intro a ha u hu
    let j : J := (⟨u 0,hu 0⟩,⟨u 1,hu 1⟩)
    have hz : (fun i => (u i : W p s K)) = z j :=
      funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
    rw [hz,shift_invDeriv]
    have h0 : WPairLow p (slotParameterA p s q : ℝ) (shift (z j) f) :=
      (wPairLow_iff_window _ _).mpr (wPairLow_of_low_xBase_wChart (hwin j))
    apply WPairLow.mono (WPairLow.inv h0 a)
    unfold slotOrder slotParameterA
    push_cast
    have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s)
    linarith

omit [CharP K p] in
theorem WittSource.box (hf : WittSource p m q f) :
    WBox p m (slotFactor s q * (p:ℝ)^(s-1)) f := by
  refine ⟨hf.en,fun i => (hf.axis i).mono ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : 0 < s := NeZero.pos _
  unfold slotFactor
  exact_mod_cast Nat.mul_le_mul_right q (show 2 ≤ 1600*s by omega)

omit [CharP K p] in
theorem WittSource.translated (hf : WittSource p m q f) (a : Count.Exps s)
    (ha : weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1)) (u : Fin 2 → ℕ) (hu : ∀ i, u i ≤ 4*m i)
    (j : Fin 2 → ℕ) (hj : ∀ i, j i < m i) :
    WPairLow p (slotOrder p s q : ℝ)
      (shift (fun i => (j i : W p s K))
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))) := by
  rw [shift_shift]
  have h : (fun i => (u i : W p s K)) + (fun i => (j i : W p s K)) =
      (fun i => ((u i+j i:ℕ):W p s K)) := funext (fun i => (Nat.cast_add _ _).symm)
  rw [h]
  apply hf.order a ha (fun i => u i+j i)
  intro i
  specialize hu i; specialize hj i
  omega

end Singmaster
end

end Src070

section Src071

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable {S : Set (σ → W p s K)}

omit [NeZero s] in

theorem WBox.embed {n : Fin 2 → ℕ} (hf : WBox p n d f) (hd : 0 ≤ d)
    {x : Fin 2 → σ} (hx : Function.Injective x) (hm : ∀ j, n j ≤ m (x j))
    (u : Fin 2 → W p s K) :
    WBox p m d (waeval (fun j => wx (x j) - W.map C (u j)) f) := by
  constructor
  · exact hf.en.waeval_energy (fun _ => WEnergy.wx.sub WEnergy.map_C)
  · intro k
    have hX (j : Fin 2) :
        WDeg (wAxis p k) (if x j = k then 1 else 0)
          (wx (p := p) (s := s) (R := K) (x j) - W.map C (u j)) :=
      WDeg.wx_scaled.sub (WDeg.map_C.mono (by split <;> norm_num))
    by_cases hr : ∃ j, x j = k
    · obtain ⟨j,rfl⟩ := hr
      have h : Deg (wAxis p (x j)) (d*n j) (waeval
          (fun l => wx (x l) - W.map C (u l)) f) := by
        apply (hf.axis j).waeval_scaled
        intro l
        simpa only [hx.eq_iff] using hX l
      exact h.mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm j)) hd)
    · have h : Deg (scaledWt p (fun _ : Fin 2 => 0)) (d*m k) f := by
        intro a _
        simp only [Finsupp.weight_apply, Finsupp.sum, scaledWt, zero_mul, smul_zero,
          Finset.sum_const_zero]
        positivity
      apply h.waeval_scaled
      intro l
      simpa only [ite_eq_right (show x l ≠ k from fun e => hr ⟨l,e⟩)] using hX l

omit [NeZero s] [DecidableEq σ] in
theorem waeval_shift_cancel (x : Fin 2 → σ) (u : Fin 2 → W p s K) (f : WP (Fin 2) s K) :
    waeval (fun j => wx (x j) - W.map C (u j)) (shift u f) =
      waeval (fun j => wx (p := p) (R := K) (x j)) f := by
  rw [waeval_shift]
  apply waeval_congr
  intro j
  change W.map C (u j) + (wx (x j)-W.map C (u j)) = _
  rw [add_sub_cancel]

end Singmaster
end

end Src071

section Src072

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

theorem jetFactor_windows {n : Fin 2 → ℕ} {N H : ℕ}
    (hbH : b ≤ H) (hH : p^(s-1) ∣ H)
    (hr : b+s*((p:ℝ)^(s-1)/2) ≤ (H:ℝ))
    (hd : 0 ≤ d) (hN : d+2*H ≤ (N:ℝ)) (hi : 1 ≤ m i)
    (hf : WBox p n d f) (hlo : WPairLow p (H:ℝ) f)
    (A Z Y : Fin 2 → W p s (WP σ s K))
    (hA : ∀ j, WBound m 1 (A j)) (hZ : ∀ j, WBound m 1 (Z j))
    (hY : ∀ j, WBound m 1 (Y j))
    (hemb : ∀ g : WP (Fin 2) s K, WBox p n d g → WBox p m d (waeval Z g))
    (hres : ∀ z ∈ S, ∀ j,
      WLow (wt p) 1 (W.map (shift z) (A j * Z j - wx i * Y j))) :
    JetFactor S m i b ((p:ℝ)^(s-1)/2) (d+(4*s+3)*N)
      ((W.base (A 0))^(s*N) * (W.base (A 1))^(s*N) * waeval Z f) := by
  let E := s*N
  let T := fun j => (W.base (A j))^E
  have hHE : H ≤ E := by
    have hHN : (H:ℝ) ≤ N := by linarith [Nat.cast_nonneg (α:=ℝ) H]
    exact (Nat.cast_le.mp hHN).trans (Nat.le_mul_of_pos_left _ (NeZero.pos s))
  have hT (j : Fin 2) : WBox p m (E:ℝ) (T j) := by
    simpa only [T, mul_one] using ((hA j).base (by norm_num)).pow E
  have hhigh (j : Fin 2) (g : WP (Fin 2) s K) (hg : WBox p n d g) :
      JetFactor S m i b ((p:ℝ)^(s-1)/2) (d+(4*s+3)*N)
        (T 0 * T 1 * waeval Z (X (j,0)^H * g)) := by
    have hh := jetFactor_high_term S m i hi (A j) (Z j) (Y j) (hA j) (hZ j) (hY j)
      (fun z hz => hres z hz j) b H E hbH hHE hH
    have ht : T 0*T 1 = T j*T (1-j) := by
      fin_cases j
      · rfl
      · exact mul_comm _ _
    rw [map_mul,map_pow,waeval_X,ht]
    change JetFactor S m i b _ _ (T j*T (1-j)*((W.base (Z j))^H * waeval Z g))
    rw [mul_mul_mul_comm]
    refine (hh.mul_right ((hT (1-j)).mul (hemb g hg))).mono ?_ le_rfl
    unfold E
    rw [Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg N)]
  obtain ⟨g,h,hg,hh,heq⟩ := hf.slotWindow_split H
  rw [heq,map_add,map_add,mul_add,mul_add]
  refine JetFactor.add (JetFactor.add ?_ (hhigh 0 g hg)) (hhigh 1 h hh)
  have hl : WPairLow p (H:ℝ) (keep (slotWindow s H) f) := (wPairLow_iff_window H f).mp hlo
  exact WPairLow.clear (WPairLow.mono hl hr) (hf.en.keep _)
    ((deg_wt_keep_slotWindow hf.en H).mono hN) hd hi A Z Y hA hZ hY hres

end Singmaster
end

end Src072

section Src073

noncomputable section
namespace Singmaster

open Polynomial
open scoped Classical

def omitPoly (K : Type*) [Field K] (m : ℕ) (j : Fin m) : Polynomial K :=
  ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (l.val:K))

theorem omitPoly_natDegree (K : Type*) [Field K] (m : ℕ) (j : Fin m) :
    (omitPoly K m j).natDegree = m-1 := by
  rw [omitPoly, Polynomial.natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

theorem exists_omitPoly_partition {K : Type*} [Field K] {p m : ℕ}
    [Fact p.Prime] [CharP K p] (hm : 0 < m) (hmp : m ≤ p) (E : ℕ) :
    ∃ U : Fin m → Polynomial K, (∀ j, (U j).natDegree ≤ E) ∧
      ∑ j, (omitPoly K m j)^E * U j = 1 := by
  classical
  by_cases hE : E = 0
  · subst E
    let j : Fin m := ⟨0,hm⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · simp
  have hEp : 0 < E := Nat.pos_of_ne_zero hE
  let F (j : Fin m) : Polynomial K := X - C (j.val:K)
  have hF (j : Fin m) : Monic (F j) := monic_X_sub_C _
  have hc : Function.Injective (fun j : Fin m => (j.val:K)) := by
    intro j l h
    apply Fin.ext
    exact CharP.natCast_injOn_Iio K p (j.isLt.trans_le hmp) (l.isLt.trans_le hmp) h
  have hco := pairwise_coprime_X_sub_C hc
  have hBez (j : Fin m) : IsCoprime ((omitPoly K m j)^E) ((F j)^E) := by
    apply IsCoprime.pow
    apply IsCoprime.prod_left
    intro l hl
    exact hco (Finset.mem_erase.mp hl).1
  choose V W hVW using hBez
  let U (j : Fin m) := V j %ₘ ((F j)^E)
  have hdegF (j : Fin m) : ((F j)^E).natDegree = E := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdegU (j : Fin m) : (U j).natDegree < E := by
    by_cases hz : U j = 0
    · simp [hz,hEp]
    · rw [← hdegF j]
      exact Polynomial.natDegree_lt_natDegree hz
        (Polynomial.degree_modByMonic_lt _ ((hF j).pow E))
  let Q (j : Fin m) := (omitPoly K m j)^E * U j
  have hQ1 (j : Fin m) : (F j)^E ∣ Q j - 1 := by
    have hv := modByMonic_add_div (V j) ((F j)^E)
    change U j + (F j)^E * (V j /ₘ (F j)^E) = V j at hv
    have hw := hVW j
    change V j * (omitPoly K m j)^E + W j * (F j)^E = 1 at hw
    refine ⟨-((omitPoly K m j)^E * (V j /ₘ (F j)^E) + W j),?_⟩
    rw [← hw]
    change (omitPoly K m j)^E * U j - _ = _
    linear_combination (omitPoly K m j)^E * hv
  have hQ0 (j l : Fin m) (hjl : j ≠ l) : (F j)^E ∣ Q l := by
    have he : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hjl,Finset.mem_univ j⟩
    have hbase : F j ∣ omitPoly K m l := Finset.dvd_prod_of_mem F he
    exact (pow_dvd_pow_of_dvd hbase E).trans (dvd_mul_right _ _)
  let H := (∑ j, Q j) - 1
  have hHd (j : Fin m) : (F j)^E ∣ H := by
    have hsum := Finset.sum_erase_add Finset.univ Q (Finset.mem_univ j)
    dsimp [H]
    rw [← hsum, add_sub_assoc]
    apply dvd_add _ (hQ1 j)
    exact Finset.dvd_sum (fun l hl => hQ0 j l (Finset.mem_erase.mp hl).1.symm)
  have hprod : (∏ j, (F j)^E) ∣ H := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro j _ l _ h
      exact (IsCoprime.pow (hco h)).isRelPrime
    · intro j _
      exact hHd j
  have hdProd : (∏ j, (F j)^E).natDegree = m*E := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => pow_ne_zero _ (hF j).ne_zero)]
    simp [hdegF]
  have hD : ∀ j, (Q j).natDegree ≤ m*E-1 := by
    intro j
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_pow, omitPoly_natDegree]
    have hm' : E*(m-1)+E = m*E := by
      calc
        _ = E*(m-1)+E*1 := by rw [mul_one]
        _ = E*m := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
        _ = _ := Nat.mul_comm _ _
    have hu := hdegU j
    omega
  have hHlt : H.natDegree < m*E := by
    have hme := Nat.mul_pos hm hEp
    have hdSum := Polynomial.natDegree_sum_le_of_forall_le Finset.univ Q (fun j _ => hD j)
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans
      (max_le hdSum (by simp))) (by omega)
  have hHz : H = 0 := by
    by_contra hz
    have hd := Polynomial.natDegree_le_of_dvd hprod hz
    rw [hdProd] at hd
    exact hHlt.not_ge hd
  exact ⟨U,fun j => (hdegU j).le,sub_eq_zero.mp hHz⟩

theorem aeval_omitPoly_base (K : Type*) [Field K] {σ : Type*} {s : ℕ} [NeZero s]
    (i : σ) (m : ℕ) (j : Fin m) :
    Polynomial.aeval (MvPolynomial.X (i,(0:Fin s)) : MvPolynomial (σ × Fin s) K)
      (omitPoly K m j) =
    ∏ l ∈ Finset.univ.erase j,
      (MvPolynomial.X (i,(0:Fin s)) - MvPolynomial.C (l.val:K)) := by
  simp only [omitPoly,map_prod,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq]

end Singmaster
end

end Src073

section Src074

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [Field K] {σ : Type*} {s : ℕ}

def wOmit (p : ℕ) [Fact p.Prime] (i : σ) (n : ℕ) (j : Fin n) :
    W p s (WP σ s K) :=
  ∏ l ∈ Finset.univ.erase j, (wx i - W.map C (l.val : W p s K))

def wFalling (p : ℕ) [Fact p.Prime] (i : σ) (n : ℕ) :
    W p s (WP σ s K) :=
  ∏ l : Fin n, (wx i - W.map C (l.val : W p s K))

variable {p : ℕ} [Fact p.Prime]

theorem wOmit_mul (i : σ) (n : ℕ) (j : Fin n) :
    wOmit (K := K) (s := s) p i n j * (wx i - W.map C (j.val : W p s K)) =
      wFalling p i n := by
  exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)

theorem base_wOmit [NeZero s] (i : σ) (n : ℕ) (j : Fin n) :
    W.base (wOmit (K := K) (s := s) p i n j) =
      Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K) (omitPoly K n j) := by
  rw [aeval_omitPoly_base]
  simp only [wOmit, map_prod, map_sub, base_wx, map_natCast]

theorem base_wFalling [NeZero s] (i : σ) (n : ℕ) :
    W.base (wFalling (K := K) (s := s) p i n) =
      ∏ j : Fin n, (X (i,(0:Fin s)) - C (j.val:K)) := by
  simp only [wFalling, map_prod, map_sub, base_wx, map_natCast]

variable [DecidableEq σ] [CharP K p]

theorem wOmit_bound (m : σ → ℕ) (i : σ) (n : ℕ) (j : Fin n) (hn : n ≤ m i) :
    WBound m 1 (wOmit (K := K) (s := s) p i n j) := by
  apply WBound.falling
  exact (Finset.card_erase_le (s := Finset.univ) (a := j)).trans (by simpa using hn)

theorem wFalling_bound (m : σ → ℕ) (i : σ) (n : ℕ) (hn : n ≤ m i) :
    WBound m 1 (wFalling (K := K) (s := s) p i n) := by
  apply WBound.falling
  simpa using hn

omit [CharP K p] in

theorem wBox_aeval_base [NeZero s] (m : σ → ℕ) (i : σ) (hi : 1 ≤ m i)
    (V : Polynomial K) (E : ℕ) (hV : V.natDegree ≤ E) :
    WBox p m (E:ℝ) (Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K) V) := by
  let x : WP σ s K := X (i,(0:Fin s))
  have hx : WBox p m 1 x := by
    change WBox p m 1 (X (i,(0:Fin s)))
    rw [← base_wx (p := p) i]
    exact (WBound.wx i hi).base (by norm_num)
  change WBox p m (E:ℝ) (Polynomial.aeval x V)
  rw [V.as_sum_support_C_mul_X_pow, map_sum]
  apply WBox.sum
  intro j hj
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hh : j ≤ E := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans hV
  exact (((hx.pow j).C_mul (V.coeff j)).mono (by simpa using (Nat.cast_le.mpr hh : (j:ℝ) ≤ E)))

theorem exists_wOmit_partition [NeZero s] (m : σ → ℕ) (i : σ) (n : ℕ) (E : ℕ)
    (hn : 0 < n) (hnp : n ≤ p) (hnm : n ≤ m i) :
    ∃ U : Fin n → WP σ s K, (∀ j, WBox p m (E:ℝ) (U j)) ∧
      ∑ j, (W.base (wOmit p i n j))^E * U j = 1 := by
  obtain ⟨V,hV,hpart⟩ := exists_omitPoly_partition (K := K) hn hnp E
  let H : Polynomial K →ₐ[K] WP σ s K := Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K)
  refine ⟨fun j => H (V j), fun j => wBox_aeval_base m i (by omega) (V j) E (hV j), ?_⟩
  simpa only [map_sum,map_pow,map_mul,map_one,H,base_wOmit] using congrArg H hpart

end Singmaster
end

end Src074

section Src075

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]

theorem wLow_wFalling_residual_shift (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    WLow (wt p) 1 (W.map (shift z) (wFalling p x n - wx g * wx y)) := by
  let Q : MvPolynomial σ (W p s K) :=
    (∏ j : Fin n, (X x - C (j.val : W p s K))) - X g * X y
  have hQ : eval z Q = 0 := by
    simp only [Q, map_sub, map_prod, map_mul, eval_X, eval_C, hz, sub_self]
  have h := WLow.expandW_shift hQ
  simpa only [Q, map_sub, map_prod, map_mul, expandW_X, expandW_C, wFalling] using h

variable [CharP K p] [NeZero s]

theorem wFalling_base_pow_residual_low (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    Low (wt p) ((p^(s-1):ℕ):ℝ)
      (shift z ((∏ j : Fin n, (X (x,(0:Fin s))^(p^(s-1)) - C (j.val:K))) -
        X (g,(0:Fin s))^(p^(s-1)) * X (y,(0:Fin s))^(p^(s-1)))) := by
  let P := p^(s-1)
  have h0 := (wLow_wFalling_residual_shift x g y n z hz).slot_zero
  have h1 : Low (wt p) 1 (shift z
      ((∏ j : Fin n, (X (x,(0:Fin s)) - C (j.val:K))) - X (g,(0:Fin s)) * X (y,(0:Fin s)))) := by
    simpa only [← W.base_apply, W.base_map, map_sub, map_mul, base_wFalling, base_wx] using h0
  have h := h1.pow P
  rw [← map_pow, show P = p^(s-1) from rfl, sub_pow_char_pow, mul_pow, ← Finset.prod_pow] at h
  have hcast (r : ℕ) : (C (r:K) : WP σ s K)^(p^(s-1)) = C (r:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  simp only [sub_pow_char_pow, hcast,mul_one] at h
  exact h

theorem wFalling_base_pow_jet (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    Jet z (((p^(s-1):ℕ):ℝ)/2)
      (∏ j : Fin n, (X (x,(0:Fin s))^(p^(s-1)) - C (j.val:K)))
      (X (g,(0:Fin s))^(p^(s-1)) * X (y,(0:Fin s))^(p^(s-1))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : (0:ℝ) < ((p^(s-1):ℕ):ℝ) := by exact_mod_cast (pow_pos hp (s-1))
  exact (wFalling_base_pow_residual_low x g y n z hz).high (by linarith)

end Singmaster
end

end Src075

section Src076

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

variable {n : Fin 2 → ℕ} {x y : Fin 2 → σ}

def wCenters (p s : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (x : Fin 2 → σ) (i : σ) (y : Fin 2 → σ) (n : Fin 2 → ℕ) :
    Set (σ → W p s K) :=
  {z | ∀ j, (∏ k : Fin (n j), (z (x j) - (k.val : W p s K))) = z i * z (y j)}

omit [CharP K p] in

theorem jetFactor_patch {u v E : ℕ} {Q : WP σ s K}
    (A U : Fin u → WP σ s K) (B V : Fin v → WP σ s K)
    (hA : ∑ j, A j * U j = 1) (hB : ∑ k, B k * V k = 1)
    (hU : ∀ j, WBox p m (E:ℝ) (U j)) (hV : ∀ k, WBox p m (E:ℝ) (V k))
    (h : ∀ j k, JetFactor S m i b r d (A j * B k * Q)) :
    JetFactor S m i b r (2*E+d) Q := by
  have heq : Q = ∑ j, ∑ k, (U j * V k) * (A j * B k * Q) := by
    calc
      Q = (∑ j, A j*U j) * (∑ k, B k*V k) * Q := by rw [hA,hB,one_mul,one_mul]
      _ = _ := by
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq,two_mul]
  exact JetFactor.sum fun j _ => JetFactor.sum fun k _ =>
    (h j k).mul_left ((hU j).mul (hV k))

theorem jetFactor_global {N H : ℕ}
    (hbH : b ≤ H) (hH : p^(s-1) ∣ H)
    (hr : b+s*((p:ℝ)^(s-1)/2) ≤ (H:ℝ))
    (hd : 0 ≤ d) (hN : d+2*H ≤ (N:ℝ)) (hi : 1 ≤ m i)
    (hx : Function.Injective x) (hn : ∀ j, 0 < n j) (hnp : ∀ j, n j ≤ p)
    (hm : ∀ j, n j ≤ m (x j)) (hy : ∀ j, 1 ≤ m (y j))
    (hf : WBox p n d f)
    (hlo : ∀ j : Fin 2 → ℕ, (∀ a, j a < n a) →
      WPairLow p (H:ℝ) (shift (fun a => (j a : W p s K)) f)) :
    JetFactor (wCenters p s K x i y n) m i b ((p:ℝ)^(s-1)/2)
      (2*↑(s*N)+(d+(4*s+3)*N)) (waeval (p := p) (fun j => wx (x j)) f) := by
  obtain ⟨U,hU,hU1⟩ := exists_wOmit_partition (K := K) (s := s)
    m (x 0) (n 0) (s*N) (hn 0) (hnp 0) (hm 0)
  obtain ⟨V,hV,hV1⟩ := exists_wOmit_partition (K := K) (s := s)
    m (x 1) (n 1) (s*N) (hn 1) (hnp 1) (hm 1)
  refine jetFactor_patch (fun j => (W.base (wOmit (K := K) (s := s) p (x 0) (n 0) j))^(s*N)) U
    (fun k => (W.base (wOmit (K := K) (s := s) p (x 1) (n 1) k))^(s*N)) V hU1 hV1 hU hV ?_
  intro j k
  let J : ∀ a : Fin 2, Fin (n a) := Fin.cases j (fun z => Fin.cases k (fun z => Fin.elim0 z) z)
  let A := fun a => wOmit (K := K) (s := s) p (x a) (n a) (J a)
  let u := fun a => ((J a).val:W p s K)
  let Z := fun a => wx (x a) - W.map (C (σ := σ × Fin s)) (u a)
  let Y := fun a => wx (p := p) (R := K) (s := s) (y a)
  have hA (a : Fin 2) : WBound m 1 (A a) := wOmit_bound m _ _ _ (hm a)
  have hZ (a : Fin 2) : WBound m 1 (Z a) :=
    (WBound.wx (x a) ((hn a).trans_le (hm a))).sub ((WBound.map_C _).mono zero_le_one)
  have hY (a : Fin 2) : WBound m 1 (Y a) := WBound.wx _ (hy a)
  have hres : ∀ z ∈ wCenters p s K x i y n, ∀ a,
      WLow (wt p) 1 (W.map (shift z) (A a * Z a - wx i * Y a)) := by
    intro z hz a
    dsimp only [A,Z,u]
    rw [wOmit_mul]
    exact wLow_wFalling_residual_shift _ _ _ _ _ (hz a)
  have h := jetFactor_windows hbH hH hr hd hN hi (hf.shift u)
    (hlo (fun a => (J a).val) (fun a => (J a).isLt)) A Z Y hA hZ hY
    (fun g hg => hg.embed hd hx hm u) hres
  dsimp only [Z] at h
  rw [waeval_shift_cancel] at h
  exact h

end Singmaster
end

end Src076

section Src077

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

theorem deg_polynomial_aeval_X {η K : Type*} [CommRing K] (w : η → ℝ) (i : η)
    (hi : 0 ≤ w i) (U : Polynomial K) {N : ℕ} (hU : U.natDegree ≤ N) :
    Deg w ((N:ℝ)*w i) (Polynomial.aeval (X i : MvPolynomial η K) U) := by
  conv in (Polynomial.aeval (X i : MvPolynomial η K) U) => rw [U.as_sum_support]
  rw [map_sum]
  apply Deg.sum
  intro j hj
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hdeg : Deg w (j*w i) ((X i : MvPolynomial η K)^j) := (Deg.X le_rfl).pow j
  exact (hdeg.C_mul _).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Polynomial.le_natDegree_of_mem_supp j hj).trans hU)) hi)

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

theorem WBox.polynomial_aeval_base {m : Fin 2 → ℕ} {P : ℕ} (i : Fin 2)
    (U : Polynomial K) (hU : U.natDegree ≤ m i*P) :
    WBox p m (P:ℝ) (Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) U) := by
  constructor
  · have h0 : energy p (i,(0:Fin s)) = 0 := by simp [energy]
    have h := deg_polynomial_aeval_X (energy p) (i,(0:Fin s)) (energy_nonneg p _) U hU
    rw [h0,mul_zero] at h
    exact h.mono (Nat.cast_nonneg _)
  · intro j
    have h := deg_polynomial_aeval_X (wAxis p j) (i,(0:Fin s)) (wAxis_nonneg j _) U hU
    have he : wAxis p j (i,(0:Fin s)) = if i=j then 1 else 0 := by
      simp [wAxis,scaledWt,wt]
    rw [he] at h
    by_cases hij : i=j
    · subst j
      simpa [Nat.cast_mul,mul_comm] using h
    · rw [ite_eq_right hij,mul_zero] at h
      exact h.mono (by positivity)

theorem deg_scaledWt_polynomial_aeval_base {m : Fin 2 → ℕ} {P : ℕ}
    (v : Fin 2 → ℝ) (i : Fin 2) (hvi : 0 ≤ v i) {c : ℝ}
    (hvc : v i * m i ≤ c) (U : Polynomial K) (hU : U.natDegree ≤ m i*P) :
    Deg (scaledWt p v) (c*P) (Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) U) := by
  have he : scaledWt p v (i,(0:Fin s)) = v i := by simp [scaledWt,wt]
  have hp0 : 0 ≤ scaledWt p v (i,(0:Fin s)) := by simpa [he] using hvi
  have hh := deg_polynomial_aeval_X (scaledWt p v) (i,(0:Fin s)) hp0 U hU
  rw [he,Nat.cast_mul] at hh
  refine hh.mono ?_
  calc
    _ = (v i * m i)*P := by ring
    _ ≤ c*P := mul_le_mul_of_nonneg_right hvc (Nat.cast_nonneg _)

def wittRemainderTerm (a : Count.Exps s) (c : K) (U V : Polynomial K) :
    WP (Fin 2) s K :=
  Polynomial.aeval (X (0,0) : WP (Fin 2) s K) U * Polynomial.aeval (X (1,0) : WP (Fin 2) s K) V *
    monomial (slotTail a) c

theorem WBox.wittRemainderTerm {m : Fin 2 → ℕ} {P D : ℕ} {F : WP (Fin 2) s K}
    (hf : WBox p m ((D:ℝ)*P) F) {a : Count.Exps s} (ha : a ∈ F.support)
    (U V : Polynomial K) (hU : U.natDegree < m 0*P) (hV : V.natDegree < m 1*P) :
    WBox p m ((D+2:ℝ)*P) (Singmaster.wittRemainderTerm a (F.coeff a) U V) := by
  have hh := ((WBox.polynomial_aeval_base (p := p) (s := s) 0 U hU.le).mul
    (WBox.polynomial_aeval_base (p := p) (s := s) 1 V hV.le)).mul (hf.slotTail_monomial ha)
  unfold Singmaster.wittRemainderTerm
  convert hh using 1
  ring

theorem WBox.deg_scaledWt_wittRemainderTerm {m : Fin 2 → ℕ} {P D : ℕ} {F : WP (Fin 2) s K}
    (hf : WBox p m ((D:ℝ)*P) F) {a : Count.Exps s} (ha : a ∈ F.support)
    (U V : Polynomial K) (hU : U.natDegree < m 0*P) (hV : V.natDegree < m 1*P)
    (v : Fin 2 → ℝ) {ρ c : ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ)
    (hvc : ∀ i, v i * m i ≤ c) :
    Deg (scaledWt p v) ((ρ*D+2*c)*P) (Singmaster.wittRemainderTerm a (F.coeff a) U V) := by
  have h0 := deg_scaledWt_polynomial_aeval_base (p := p) (s := s) v 0 (hv 0).1 (hvc 0) U hU.le
  have h1 := deg_scaledWt_polynomial_aeval_base (p := p) (s := s) v 1 (hv 1).1 (hvc 1) V hV.le
  have h2 := hf.deg_scaledWt_slotTail_monomial ha v hv
  unfold Singmaster.wittRemainderTerm
  convert (h0.mul h1).mul h2 using 1
  ring

end Singmaster
end

end Src077

section Src078

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

theorem wAxisChunk_aeval (i : Fin 2) (m P : ℕ) :
    wAxisChunk K s i m P =
      Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) ((gridPoly K m)^P) := by
  simp only [wAxisChunk,gridPoly,map_prod,map_pow,map_sub,Polynomial.aeval_X,
    Polynomial.aeval_C,algebraMap_eq]

theorem wAxisChunk_box (n : Fin 2 → ℕ) (i : Fin 2) (P : ℕ) :
    WBox p n (P:ℝ) (wAxisChunk K s i (n i) P) := by
  rw [wAxisChunk_aeval]
  exact WBox.polynomial_aeval_base i _ (gridPoly_pow_natDegree K (n i) P).le

theorem wAxisChunk_deg_scaledWt (n : Fin 2 → ℕ) (i : Fin 2) (P : ℕ)
    (v : Fin 2 → ℝ) (hv : 0 ≤ v i) {c : ℝ} (hc : v i*n i ≤ c) :
    Deg (scaledWt p v) (c*P) (wAxisChunk K s i (n i) P) := by
  rw [wAxisChunk_aeval]
  exact deg_scaledWt_polynomial_aeval_base v i hv hc _ (gridPoly_pow_natDegree K (n i) P).le

variable [Fact p.Prime] [CharP K p]

theorem wAxisChunk_waeval_prime_power {σ : Type*}
    (x : Fin 2 → σ) (i : Fin 2) (m : ℕ) :
    waeval (p := p) (fun j => wx (x j)) (wAxisChunk K s i m (p^(s-1))) =
      ∏ j : Fin m, (X (x i,(0:Fin s))^(p^(s-1)) - C (j.val:K)) := by
  have hcast (r : ℕ) : (C (r:K) : WP σ s K)^(p^(s-1)) = C (r:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  simp only [wAxisChunk,map_pow,map_prod,map_sub,waeval_X,slot_wx,waeval_C,algebraMap_eq,
    ← Finset.prod_pow,sub_pow_char_pow,hcast]

theorem wAxisChunk_jetFactor {σ : Type} [DecidableEq σ]
    (x y : Fin 2 → σ) (g : σ) (n : Fin 2 → ℕ) (M : σ → ℕ) (i : Fin 2)
    (hy : 1 ≤ M (y i)) :
    JetFactor (wCenters p s K x g y n) M g (p^(s-1)) ((p:ℝ)^(s-1)/2)
      (((p^(s-1):ℕ):ℝ))
      (waeval (p := p) (fun j => wx (x j)) (wAxisChunk K s i (n i) (p^(s-1)))) := by
  refine ⟨X (y i,(0:Fin s))^(p^(s-1)),?_,?_⟩
  · have hb : WBox p M 1 (X (y i,(0:Fin s)) : WP σ s K) := by
      rw [← base_wx (p := p) (y i)]
      exact (WBound.wx _ hy).base (by norm_num)
    simpa only [mul_one] using hb.pow (p^(s-1))
  · intro z hz
    rw [wAxisChunk_waeval_prime_power, ← Nat.cast_pow]
    exact wFalling_base_pow_jet (x i) g (y i) (n i) z (hz i)

end Singmaster
end

end Src078

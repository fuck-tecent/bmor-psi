import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum

import Conjectures.Erdos.Ms142genPgroupAutSubgroupsAndHallCost.Core

namespace Ms14PGroupAux

local instance (p : ℕ) [hp : Fact (Nat.Prime p)] (k : ℕ) : NeZero (p ^ k) := zmod_pow_neZero k
local instance (p : ℕ) : Subsingleton (ZMod (p ^ 0)) := zmod_subsingleton_of_eq_one (pow_zero p)
local instance (p a : ℕ) : Subsingleton (ZMod (p ^ min 0 a)) := zmod_subsingleton_of_eq_one (by simp)
local instance (p a : ℕ) : Subsingleton (ZMod (p ^ min a 0)) := zmod_subsingleton_of_eq_one (by simp)

private lemma subgroup_zmod_pow {p n : ℕ} [hp : Fact (Nat.Prime p)] (K : AddSubgroup (ZMod (p ^ n))) :
    ∃ r ≤ n, ∀ x : ZMod (p ^ n), x ∈ K ↔ ∃ c : ℕ, x = c • ((p ^ r : ℕ) : ZMod (p ^ n)) := by
  classical
  letI := zmod_pow_neZero (p := p) n
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun r => ((p ^ r : ℕ) : ZMod (p ^ n)) ∈ K)
  have hSn : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), by
    simpa [ZMod.natCast_self] using K.zero_mem⟩⟩
  let r := S.min' hSn
  have hrS : r ∈ S := Finset.min'_mem S hSn
  have hrn : r ≤ n := by have := (Finset.mem_filter.mp hrS).1; rw [Finset.mem_range] at this; omega
  have hrK : ((p ^ r : ℕ) : ZMod (p ^ n)) ∈ K := (Finset.mem_filter.mp hrS).2
  refine ⟨r, hrn, fun x => ⟨fun hx => ?_, fun ⟨c, hc⟩ => hc ▸ K.nsmul_mem hrK c⟩⟩
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  · have hxval0 : x.val ≠ 0 := fun h => hx0 (by simpa [h] using (ZMod.natCast_zmod_val x).symm)
    let T : Finset ℕ := (Finset.range (n + 1)).filter (fun j => p ^ j ∣ x.val)
    have hTn : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by simp⟩⟩
    let k := T.max' hTn
    have hkT : k ∈ T := Finset.max'_mem T hTn
    have hkn_mem : k ≤ n := by have := (Finset.mem_filter.mp hkT).1; rw [Finset.mem_range] at this; omega
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hkT).2
    have hpm : ¬ p ∣ m := by
      rintro ⟨m', rfl⟩
      have hdvd : p ^ (k + 1) ∣ x.val := ⟨m', by rw [hm, pow_succ]; ring⟩
      have hk1n : k + 1 ≤ n := by
        have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hxval0) hdvd).trans x.val_lt.le
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
      have := Finset.le_max' T (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩)
      omega
    have hcop : Nat.Coprime m (p ^ n) := (hp.out.coprime_iff_not_dvd.mpr hpm).symm.pow_right n
    have hunit : IsUnit ((m : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime m (p ^ n)).mpr hcop
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    have hkK : ((p ^ k : ℕ) : ZMod (p ^ n)) ∈ K := by
      have : u.val • x = ((p ^ k : ℕ) : ZMod (p ^ n)) := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hm, Nat.cast_mul, mul_left_comm, hu, mul_one]
      exact this ▸ K.nsmul_mem hx u.val
    have hkn : k ≤ n := by
      have hlt := x.val_lt
      have hle : p ^ k ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hxval0) ⟨m, hm⟩
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hle.trans hlt.le)
    have hrk : r ≤ k := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkK⟩)
    refine ⟨p ^ (k - r) * m, ?_⟩
    have h1 : x.val = p ^ (k - r) * m * p ^ r := by
      rw [hm]
      calc p ^ k * m = (p ^ (k - r) * p ^ r) * m := by rw [← pow_add, Nat.sub_add_cancel hrk]
        _ = p ^ (k - r) * m * p ^ r := by ring
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← h1, ZMod.natCast_zmod_val]

private lemma subgroup_zmod_pow_card {p n r : ℕ} [hp : Fact (Nat.Prime p)] (hr : r ≤ n)
    (c : ℕ) : c • ((p ^ r : ℕ) : ZMod (p ^ n)) = 0 ↔ p ^ (n - r) ∣ c := by
  letI := zmod_pow_neZero (p := p) n
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    show p ^ n = p ^ (n - r) * p ^ r by rw [← pow_add, Nat.sub_add_cancel hr],
    mul_dvd_mul_iff_right (pow_pos hp.out.pos r).ne']

private lemma zmod_max_exp_elem {p a b : ℕ} [hp : Fact (Nat.Prime p)] (hba : b ≤ a)
    (B : AddSubgroup (ZMod (p ^ a) × ZMod (p ^ b))) :
    ∃ u v : ℕ, v ≤ u ∧ u ≤ a ∧ v ≤ b ∧ Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v))) := by
  classical
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  let S : Finset ℕ := (Finset.range (a + 1)).filter (fun u => ∀ x ∈ B, p ^ u • x = 0)
  have hSn : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self a),
    fun x _ => Prod.ext (zmod_pow_ann le_rfl x.1) (zmod_pow_ann hba x.2)⟩⟩
  let u := S.min' hSn
  have huS : u ∈ S := Finset.min'_mem S hSn
  have hua : u ≤ a := by have := (Finset.mem_filter.mp huS).1; rw [Finset.mem_range] at this; omega
  have huann : ∀ x ∈ B, p ^ u • x = 0 := (Finset.mem_filter.mp huS).2
  by_cases hu0 : u = 0
  · refine ⟨0, 0, le_rfl, Nat.zero_le a, Nat.zero_le b, ⟨?_⟩⟩
    have htriv : ∀ x : B, x = 0 := fun ⟨x, hx⟩ => Subtype.ext (by simpa [hu0] using huann x hx)
    exact
      { toFun := fun _ => (0, 0)
        invFun := fun _ => 0
        left_inv := fun x => (htriv x).symm
        right_inv := fun y => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
  · have hnot : ¬ ∀ x ∈ B, p ^ (u - 1) • x = 0 := by
      intro hall
      have := Finset.min'_le S (u - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)
      omega
    push_neg at hnot
    rcases hnot with ⟨⟨x1, x2⟩, hxB, hxne⟩
    have hmk_equiv : ∀ (m1 m2 v : ℕ) (g1 g2 : ZMod (p ^ a) × ZMod (p ^ b)),
        g1 ∈ B → g2 ∈ B →
        (∀ c : ℕ, c • g1 = 0 ↔ p ^ u ∣ c) →
        (∀ c : ℕ, c • g2 = 0 ↔ p ^ v ∣ c) →
        (∀ c1 c2 : ℕ, c1 • g1 + c2 • g2 = 0 → p ^ u ∣ c1 ∧ p ^ v ∣ c2) →
        (∀ y ∈ B, ∃ c1 c2 : ℕ, y = c1 • g1 + c2 • g2) →
        Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v))) := by
      intro _ _ v g1 g2 hg1 hg2 h1o h2o hind hgen
      letI := zmod_pow_neZero (p := p) u
      letI := zmod_pow_neZero (p := p) v
      let f1 : ZMod (p ^ u) →+ B := (zmod_hom_equiv_torsion (p ^ u) B).symm
        ⟨⟨g1, hg1⟩, Subtype.ext ((h1o (p ^ u)).mpr dvd_rfl)⟩
      let f2 : ZMod (p ^ v) →+ B := (zmod_hom_equiv_torsion (p ^ v) B).symm
        ⟨⟨g2, hg2⟩, Subtype.ext ((h2o (p ^ v)).mpr dvd_rfl)⟩
      let f : (ZMod (p ^ u) × ZMod (p ^ v)) →+ B := f1.coprod f2
      have hf_eval : ∀ c1 : ZMod (p ^ u), ∀ c2 : ZMod (p ^ v),
          (f (c1, c2)).1 = c1.val • g1 + c2.val • g2 := by
        intro c1 c2
        rfl
      refine ⟨(AddEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
      · rw [injective_iff_map_eq_zero]
        rintro ⟨c1, c2⟩ hc
        have h0 := congrArg Subtype.val hc
        rw [hf_eval] at h0
        rcases hind c1.val c2.val h0 with ⟨d1, d2⟩
        exact Prod.ext
          (by rw [← ZMod.natCast_zmod_val c1]; exact (ZMod.natCast_eq_zero_iff _ _).mpr d1)
          (by rw [← ZMod.natCast_zmod_val c2]; exact (ZMod.natCast_eq_zero_iff _ _).mpr d2)
      · rintro ⟨y, hy⟩
        rcases hgen y hy with ⟨c1, c2, rfl⟩
        refine ⟨((c1 : ZMod (p ^ u)), (c2 : ZMod (p ^ v))), Subtype.ext ?_⟩
        rw [hf_eval]
        have h1' : (c1 : ZMod (p ^ u)).val • g1 = c1 • g1 := by
          rw [ZMod.val_natCast]
          have := Nat.mod_add_div c1 (p ^ u)
          conv_rhs => rw [← this, add_smul, mul_comm, mul_smul, (h1o (p ^ u)).mpr dvd_rfl, smul_zero, add_zero]
        have h2' : (c2 : ZMod (p ^ v)).val • g2 = c2 • g2 := by
          rw [ZMod.val_natCast]
          have := Nat.mod_add_div c2 (p ^ v)
          conv_rhs => rw [← this, add_smul, mul_comm, mul_smul, (h2o (p ^ v)).mpr dvd_rfl, smul_zero, add_zero]
        rw [h1', h2']
    have hsplit_cases : p ^ (u - 1) • x1 ≠ 0 ∨ p ^ (u - 1) • x2 ≠ 0 := by
      by_contra h; push_neg at h; exact hxne (Prod.ext h.1 h.2)
    have hnorm : ∀ {n : ℕ} (hn : u ≤ n) (t : ZMod (p ^ n)),
        p ^ u • t = 0 → p ^ (u - 1) • t ≠ 0 →
        ∃ m : ℕ, m • t = ((p ^ (n - u) : ℕ) : ZMod (p ^ n)) := by
      intro n hn t htu ht1
      letI := zmod_pow_neZero (p := p) n
      have hdv : p ^ (n - u) ∣ t.val := by
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val t, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at htu
        have h1 : p ^ (n - u) * p ^ u ∣ t.val * p ^ u := by
          rw [← pow_add, Nat.sub_add_cancel hn, mul_comm]; exact htu
        exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos u) h1
      obtain ⟨w, hw⟩ := hdv
      have hpw : ¬ p ∣ w := by
        rintro ⟨w', rfl⟩
        apply ht1
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val t, hw, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have : p ^ (u - 1) * (p ^ (n - u) * (p * w')) = p ^ n * w' := by
          rw [show p ^ (u - 1) * (p ^ (n - u) * (p * w')) = (p ^ (u - 1) * p * p ^ (n - u)) * w' by ring,
            ← pow_succ, Nat.sub_add_cancel (by omega), ← pow_add, Nat.add_sub_cancel' hn]
        rw [this]; exact dvd_mul_right _ _
      have hcop : Nat.Coprime w (p ^ n) := (hp.out.coprime_iff_not_dvd.mpr hpw).symm.pow_right n
      rcases ((ZMod.isUnit_iff_coprime w (p ^ n)).mpr hcop).exists_left_inv with ⟨s, hs⟩
      refine ⟨s.val, ?_⟩
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      conv_lhs => rw [← ZMod.natCast_zmod_val t, hw, Nat.cast_mul, mul_left_comm, hs, mul_one]
    rcases hsplit_cases with h1ne | h2ne
    · rcases hnorm hua x1 (by simpa using congrArg Prod.fst (huann _ hxB)) h1ne with ⟨m, hm⟩
      let g1 := m • (x1, x2)
      have hg1B : g1 ∈ B := B.nsmul_mem hxB m
      have hg1_fst : g1.1 = ((p ^ (a - u) : ℕ) : ZMod (p ^ a)) := hm
      let K : AddSubgroup (ZMod (p ^ b)) := B.comap (AddMonoidHom.inr _ _)
      rcases subgroup_zmod_pow K with ⟨r, hrb, hrspec⟩
      let v := b - r
      let g2 : ZMod (p ^ a) × ZMod (p ^ b) := (0, ((p ^ r : ℕ) : ZMod (p ^ b)))
      have hg2B : g2 ∈ B := (hrspec _).mpr ⟨1, by simp⟩
      have h1o : ∀ c : ℕ, c • g1 = 0 ↔ p ^ u ∣ c := by
        intro c
        constructor
        · intro hc
          have hf : c • ((p ^ (a - u) : ℕ) : ZMod (p ^ a)) = 0 := by
            have := congrArg Prod.fst hc; rwa [Prod.smul_fst, hg1_fst] at this
          have := (subgroup_zmod_pow_card (by omega : a - u ≤ a) c).mp hf
          rwa [Nat.sub_sub_self hua] at this
        · rintro ⟨k, rfl⟩
          rw [mul_comm, mul_smul, huann g1 hg1B, smul_zero]
      have h2o : ∀ c : ℕ, c • g2 = 0 ↔ p ^ v ∣ c := by
        intro c
        simp only [g2, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_zero, Prod.fst_zero,
          Prod.snd_zero, true_and, subgroup_zmod_pow_card hrb, v]
      have hvu : v ≤ u := by
        have := (h2o (p ^ u)).mp (huann g2 hg2B)
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos u) this)
      refine ⟨u, v, hvu, hua, by omega, hmk_equiv 0 0 v g1 g2 hg1B hg2B h1o h2o ?_ ?_⟩
      · intro c1 c2 hc
        have hf := congrArg Prod.fst hc
        simp only [Prod.fst_add, Prod.smul_fst, hg1_fst, g2, smul_zero, add_zero, Prod.fst_zero] at hf
        have hd1 : p ^ u ∣ c1 := by
          have := (subgroup_zmod_pow_card (by omega : a - u ≤ a) c1).mp hf
          rwa [Nat.sub_sub_self hua] at this
        rw [(h1o c1).mpr hd1, zero_add] at hc
        exact ⟨hd1, (h2o c2).mp hc⟩
      · rintro ⟨y1, y2⟩ hyB
        have hy1d : p ^ (a - u) ∣ y1.val := by
          have hf : p ^ u • y1 = 0 := congrArg Prod.fst (huann _ hyB)
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y1, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hf
          have h1 : p ^ (a - u) * p ^ u ∣ y1.val * p ^ u := by
            rw [← pow_add, Nat.sub_add_cancel hua, mul_comm]; exact hf
          exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos u) h1
        obtain ⟨c1, hc1⟩ := hy1d
        have hrem : (0, y2 - c1 • g1.2) ∈ B := by
          have : (0, y2 - c1 • g1.2) = (y1, y2) - c1 • g1 := by
            apply Prod.ext
            · change (0 : ZMod (p ^ a)) = y1 - c1 • g1.1
              rw [hg1_fst, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc1, ZMod.natCast_zmod_val, sub_self]
            · rfl
          rw [this]; exact B.sub_mem hyB (B.nsmul_mem hg1B c1)
        rcases (hrspec (y2 - c1 • g1.2)).mp hrem with ⟨c2, hc2⟩
        refine ⟨c1, c2, ?_⟩
        apply Prod.ext
        · change y1 = c1 • g1.1 + c2 • (0 : ZMod (p ^ a))
          rw [smul_zero, add_zero, hg1_fst, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc1, ZMod.natCast_zmod_val]
        · change y2 = c1 • g1.2 + c2 • ((p ^ r : ℕ) : ZMod (p ^ b)); rw [← hc2]; abel
    · have hub : u ≤ b := by
        by_contra h
        apply h2ne
        rw [nsmul_eq_mul, show p ^ (u - 1) = p ^ (u - 1 - b) * p ^ b by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]
      rcases hnorm hub x2 (by simpa using congrArg Prod.snd (huann _ hxB)) h2ne with ⟨m, hm⟩
      let g1 := m • (x1, x2)
      have hg1B : g1 ∈ B := B.nsmul_mem hxB m
      have hg1_snd : g1.2 = ((p ^ (b - u) : ℕ) : ZMod (p ^ b)) := hm
      let K : AddSubgroup (ZMod (p ^ a)) := B.comap (AddMonoidHom.inl _ _)
      rcases subgroup_zmod_pow K with ⟨r, hra, hrspec⟩
      let v := a - r
      let g2 : ZMod (p ^ a) × ZMod (p ^ b) := (((p ^ r : ℕ) : ZMod (p ^ a)), 0)
      have hg2B : g2 ∈ B := (hrspec _).mpr ⟨1, by simp⟩
      have h1o : ∀ c : ℕ, c • g1 = 0 ↔ p ^ u ∣ c := by
        intro c
        constructor
        · intro hc
          have hs : c • ((p ^ (b - u) : ℕ) : ZMod (p ^ b)) = 0 := by
            have := congrArg Prod.snd hc; rwa [Prod.smul_snd, hg1_snd] at this
          have := (subgroup_zmod_pow_card (by omega : b - u ≤ b) c).mp hs
          rwa [Nat.sub_sub_self hub] at this
        · rintro ⟨k, rfl⟩; rw [mul_comm, mul_smul, huann g1 hg1B, smul_zero]
      have h2o : ∀ c : ℕ, c • g2 = 0 ↔ p ^ v ∣ c := by
        intro c
        simp only [g2, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_zero, Prod.fst_zero,
          Prod.snd_zero, and_true, subgroup_zmod_pow_card hra, v]
      have hvu : v ≤ u := by
        have := (h2o (p ^ u)).mp (huann g2 hg2B)
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos u) this)
      refine ⟨u, v, hvu, hua, by omega, hmk_equiv 0 0 v g1 g2 hg1B hg2B h1o h2o ?_ ?_⟩
      · intro c1 c2 hc
        have hs := congrArg Prod.snd hc
        simp only [Prod.snd_add, Prod.smul_snd, hg1_snd, g2, smul_zero, add_zero, Prod.snd_zero] at hs
        have hd1 : p ^ u ∣ c1 := by
          have := (subgroup_zmod_pow_card (by omega : b - u ≤ b) c1).mp hs
          rwa [Nat.sub_sub_self hub] at this
        rw [(h1o c1).mpr hd1, zero_add] at hc
        exact ⟨hd1, (h2o c2).mp hc⟩
      · rintro ⟨y1, y2⟩ hyB
        have hy2d : p ^ (b - u) ∣ y2.val := by
          have hs : p ^ u • y2 = 0 := congrArg Prod.snd (huann _ hyB)
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y2, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hs
          have h1 : p ^ (b - u) * p ^ u ∣ y2.val * p ^ u := by
            rw [← pow_add, Nat.sub_add_cancel hub, mul_comm]; exact hs
          exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos u) h1
        obtain ⟨c1, hc1⟩ := hy2d
        have hrem : (y1 - c1 • g1.1, 0) ∈ B := by
          have : (y1 - c1 • g1.1, 0) = (y1, y2) - c1 • g1 := by
            apply Prod.ext
            · rfl
            · change (0 : ZMod (p ^ b)) = y2 - c1 • g1.2
              rw [hg1_snd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc1, ZMod.natCast_zmod_val, sub_self]
          rw [this]; exact B.sub_mem hyB (B.nsmul_mem hg1B c1)
        rcases (hrspec (y1 - c1 • g1.1)).mp hrem with ⟨c2, hc2⟩
        refine ⟨c1, c2, ?_⟩
        apply Prod.ext
        · change y1 = c1 • g1.1 + c2 • ((p ^ r : ℕ) : ZMod (p ^ a)); rw [← hc2]; abel
        · change y2 = c1 • g1.2 + c2 • (0 : ZMod (p ^ b))
          rw [smul_zero, add_zero, hg1_snd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc1, ZMod.natCast_zmod_val]

private lemma type_unique {p u1 v1 u2 v2 : ℕ} [hp : Fact (Nat.Prime p)]
    (h1 : v1 ≤ u1) (h2 : v2 ≤ u2)
    (e : (ZMod (p ^ u1) × ZMod (p ^ v1)) ≃+ (ZMod (p ^ u2) × ZMod (p ^ v2))) :
    u1 = u2 ∧ v1 = v2 := by
  letI := zmod_pow_neZero (p := p) u1
  letI := zmod_pow_neZero (p := p) v1
  letI := zmod_pow_neZero (p := p) u2
  letI := zmod_pow_neZero (p := p) v2
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod, card_zmod_pow, card_zmod_pow, card_zmod_pow, card_zmod_pow,
    ← pow_add, ← pow_add] at hc
  have hsum : u1 + v1 = u2 + v2 := (Nat.pow_right_injective hp.out.two_le) hc
  have hann1 : ∀ k : ℕ, (∀ x : ZMod (p ^ u1) × ZMod (p ^ v1), p ^ k • x = 0) ↔ u1 ≤ k := by
    intro k
    constructor
    · intro h
      have hf := congrArg Prod.fst (h (1, 0))
      change (p ^ k : ℕ) • (1 : ZMod (p ^ u1)) = 0 at hf
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hf
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos k) hf)
    · rintro hk ⟨x, y⟩
      exact Prod.ext (zmod_pow_ann hk x) (zmod_pow_ann (by omega) y)
  have hann2 : ∀ k : ℕ, (∀ x : ZMod (p ^ u2) × ZMod (p ^ v2), p ^ k • x = 0) ↔ u2 ≤ k := by
    intro k
    constructor
    · intro h
      have hf := congrArg Prod.fst (h (1, 0))
      change (p ^ k : ℕ) • (1 : ZMod (p ^ u2)) = 0 at hf
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hf
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos k) hf)
    · rintro hk ⟨x, y⟩
      exact Prod.ext (zmod_pow_ann hk x) (zmod_pow_ann (by omega) y)
  have hu21 : u2 ≤ u1 := (hann2 u1).mp fun y => by
    have h := (hann1 u1).mpr le_rfl (e.symm y)
    rw [← map_nsmul] at h
    exact e.symm.injective (h.trans (map_zero _).symm)
  have hu12 : u1 ≤ u2 := (hann1 u2).mp fun x => by
    have h := (hann2 u2).mpr le_rfl (e x)
    rw [← map_nsmul] at h
    exact e.injective (h.trans (map_zero _).symm)
  omega

private lemma mu_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    [DecidableLE α] [DecidableLE β]
    (e : α ≃o β) (x y : α) :
    IncidenceAlgebra.mu ℤ x y = IncidenceAlgebra.mu ℤ (e x) (e y) := by
  let f : IncidenceAlgebra ℤ α :=
    ⟨fun a b => IncidenceAlgebra.mu ℤ (e a) (e b),
     fun a b h => (IncidenceAlgebra.mu ℤ).eq_zero_of_not_le' (fun hle => h (e.le_iff_le.mp hle))⟩
  have hzf : IncidenceAlgebra.zeta ℤ * f = 1 := by
    ext a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
    have h1 := congrArg (fun g : IncidenceAlgebra ℤ β => g (e a) (e b))
      (IncidenceAlgebra.zeta_mul_mu : IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ = (1 : IncidenceAlgebra ℤ β))
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h1
    have hite : (if a = b then (1 : ℤ) else 0) = (if e a = e b then (1 : ℤ) else 0) := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, fun h => hab (e.injective h)]
    rw [hite, ← h1]
    refine Finset.sum_bij (fun c _ => e c) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro c hc; simp only [Finset.mem_Icc] at hc ⊢; exact ⟨e.monotone hc.1, e.monotone hc.2⟩
    · intro d hd; simp only [Finset.mem_Icc] at hd
      exact ⟨e.symm d, Finset.mem_Icc.mpr ⟨by simpa using e.symm.monotone hd.1, by simpa using e.symm.monotone hd.2⟩, e.apply_symm_apply d⟩
    · intro c hc
      simp only [Finset.mem_Icc] at hc
      change (IncidenceAlgebra.zeta ℤ) a c * IncidenceAlgebra.mu ℤ (e c) (e b) =
        (IncidenceAlgebra.zeta ℤ) (e a) (e c) * IncidenceAlgebra.mu ℤ (e c) (e b)
      rw [IncidenceAlgebra.zeta_apply, IncidenceAlgebra.zeta_apply, if_pos hc.1, if_pos (e.monotone hc.1)]
  have hmu : f = IncidenceAlgebra.mu ℤ := by
    calc f = 1 * f := (one_mul f).symm
      _ = (IncidenceAlgebra.mu ℤ * IncidenceAlgebra.zeta ℤ) * f := by rw [IncidenceAlgebra.mu_mul_zeta]
      _ = IncidenceAlgebra.mu ℤ * (IncidenceAlgebra.zeta ℤ * f) := mul_assoc _ _ _
      _ = IncidenceAlgebra.mu ℤ := by rw [hzf, mul_one]
  exact (congrArg (fun g : IncidenceAlgebra ℤ α => g x y) hmu).symm

private lemma inner_mobius_sum {p a b u v : ℕ} [hp : Fact (Nat.Prime p)] (hvu : v ≤ u)
    (B : AddSubgroup (ZMod (p ^ a) × ZMod (p ^ b)))
    (eB : B ≃+ (ZMod (p ^ u) × ZMod (p ^ v))) :
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    letI := Classical.propDecidable
    letI := Fintype.ofFinite (AddSubgroup A)
    letI : LocallyFiniteOrder (AddSubgroup A) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
      |IncidenceAlgebra.mu ℤ D B|) =
      if u = 0 then 1 else if v = 0 then 2 else 2 * (1 + (p : ℤ)) := by
  classical
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  letI := Fintype.ofFinite (AddSubgroup A)
  letI : LocallyFiniteOrder (AddSubgroup A) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI := zmod_pow_neZero (p := p) u
  letI := zmod_pow_neZero (p := p) v
  let G := Multiplicative (ZMod (p ^ u) × ZMod (p ^ v))
  letI := Fintype.ofFinite (Subgroup G)
  letI : LocallyFiniteOrder (Subgroup G) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  have hPG : IsPGroup p G := IsPGroup.of_card (n := u + v) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, card_zmod_pow, card_zmod_pow, pow_add])
  have hall := (Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum p G hPG).2
  rcases hall with ⟨htcard, htsum, _⟩
  let iso1 : {D : AddSubgroup A // D ≤ B} ≃o AddSubgroup B :=
    { toFun := fun D => D.1.comap B.subtype
      invFun := fun K => ⟨K.map B.subtype, by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx⟩
      left_inv := fun ⟨D, hD⟩ => Subtype.ext (by
        ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨y, hy, hyD, h⟩ => h ▸ hyD, fun hxD => ⟨x, hD hxD, hxD, rfl⟩⟩)
      right_inv := fun K => by
        ext ⟨x, hx⟩
        change (∃ y ∈ K, y.1 = x) ↔ ⟨x, hx⟩ ∈ K
        exact ⟨fun ⟨y, hyK, hyx⟩ => by rcases y with ⟨y, hy⟩; dsimp only at hyx; subst hyx; exact hyK,
          fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
      map_rel_iff' := fun {D1 D2} => by
        constructor
        · intro h x hx1; exact h (show ⟨x, D1.2 hx1⟩ ∈ D1.1.comap B.subtype from hx1)
        · intro h ⟨x, hx⟩ hx1; exact h hx1 }
  let iso2 : AddSubgroup B ≃o AddSubgroup (ZMod (p ^ u) × ZMod (p ^ v)) :=
    { toFun := fun K => K.map eB.toAddMonoidHom
      invFun := fun L => L.map eB.symm.toAddMonoidHom
      left_inv := fun K => by
        ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => (by rw [← hxy, ← hyz, eB.symm_apply_apply]; exact hz),
          fun hx => ⟨eB x, ⟨x, hx, rfl⟩, eB.symm_apply_apply x⟩⟩
      right_inv := fun L => by
        ext y; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨x, ⟨z, hz, hxz⟩, hyx⟩ => (by rw [← hyx, ← hxz, eB.apply_symm_apply]; exact hz),
          fun hy => ⟨eB.symm y, ⟨y, hy, rfl⟩, eB.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {K1 K2} => by
        constructor
        · rintro h x hx; rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩; exact eB.injective hyx ▸ hy
        · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
  let iso : {D : AddSubgroup A // D ≤ B} ≃o Subgroup G :=
    iso1.trans (iso2.trans AddSubgroup.toSubgroup)
  have hsub_mu : ∀ D : {D : AddSubgroup A // D ≤ B},
      IncidenceAlgebra.mu ℤ D.1 B = IncidenceAlgebra.mu ℤ D ⟨B, le_rfl⟩ := by
    intro D
    have hIcc : ∀ x y : {D : AddSubgroup A // D ≤ B},
        Finset.Icc x y = (Finset.Icc x.1 y.1).subtype (fun z => z ≤ B) := by
      intro x y; ext z; simp
    let f : IncidenceAlgebra ℤ {D : AddSubgroup A // D ≤ B} :=
      ⟨fun x y => IncidenceAlgebra.mu ℤ x.1 y.1,
       fun x y h => (IncidenceAlgebra.mu ℤ).eq_zero_of_not_le' h⟩
    have hzf : IncidenceAlgebra.zeta ℤ * f = 1 := by
      ext x y
      rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
      have h1 := congrArg (fun g : IncidenceAlgebra ℤ (AddSubgroup A) => g x.1 y.1)
        (IncidenceAlgebra.zeta_mul_mu : IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ = (1 : IncidenceAlgebra ℤ (AddSubgroup A)))
      rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h1
      have hite : (if x = y then (1 : ℤ) else 0) = (if x.1 = y.1 then (1 : ℤ) else 0) := by
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [if_neg hxy, if_neg (fun h => hxy (Subtype.ext h))]
      rw [hite, ← h1]
      refine Finset.sum_bij (fun c _ => c.1)
        (fun c hc => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc).1, (Finset.mem_Icc.mp hc).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_Icc.mp hz).2.trans y.2⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩, rfl⟩)
        (fun c hc => by
          simp only [Finset.mem_Icc] at hc
          change (IncidenceAlgebra.zeta ℤ) x c * IncidenceAlgebra.mu ℤ c.1 y.1 =
            (IncidenceAlgebra.zeta ℤ) x.1 c.1 * IncidenceAlgebra.mu ℤ c.1 y.1
          rw [IncidenceAlgebra.zeta_apply, IncidenceAlgebra.zeta_apply,
            if_pos (show x ≤ c from hc.1), if_pos (show x.1 ≤ c.1 from hc.1)])
    have hmu : f = IncidenceAlgebra.mu ℤ := by
      calc f = 1 * f := (one_mul f).symm
        _ = (IncidenceAlgebra.mu ℤ * IncidenceAlgebra.zeta ℤ) * f := by rw [IncidenceAlgebra.mu_mul_zeta]
        _ = IncidenceAlgebra.mu ℤ * (IncidenceAlgebra.zeta ℤ * f) := mul_assoc _ _ _
        _ = IncidenceAlgebra.mu ℤ := by rw [hzf, mul_one]
    exact congrArg (fun g : IncidenceAlgebra ℤ {D : AddSubgroup A // D ≤ B} => g D ⟨B, le_rfl⟩) hmu
  have hiso_top : iso ⟨B, le_rfl⟩ = ⊤ := by
    ext g
    simp only [Subgroup.mem_top, iff_true]
    change (Multiplicative.toAdd g) ∈ (B.comap B.subtype).map eB.toAddMonoidHom
    exact ⟨eB.symm (Multiplicative.toAdd g), (eB.symm (Multiplicative.toAdd g)).2, eB.apply_symm_apply _⟩
  have hsum_eq : ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
      |IncidenceAlgebra.mu ℤ D B|) =
      (Finset.univ : Finset (Subgroup G)).sum (fun H => |IncidenceAlgebra.mu ℤ H ⊤|) := by
    refine Finset.sum_bij (fun D hD => iso ⟨D, (Finset.mem_filter.mp hD).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun D₁ h₁ D₂ h₂ h => congrArg Subtype.val (iso.injective h))
      (fun H _ => ⟨(iso.symm H).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso.symm H).2⟩, iso.apply_symm_apply H⟩)
      (fun D hD => by rw [hsub_mu ⟨D, (Finset.mem_filter.mp hD).2⟩, mu_orderIso iso, hiso_top])
  dsimp only
  rw [hsum_eq, htsum]
  have hpt : Nat.card {x : G // x ^ p = 1} = p ^ (min 1 u + min 1 v) := by
    have he1 : {x : G // x ^ p = 1} ≃
        {x : ZMod (p ^ u) // p ^ 1 • x = 0} × {y : ZMod (p ^ v) // p ^ 1 • y = 0} :=
      { toFun := fun ⟨x, hx⟩ =>
          have hx' : p • (Multiplicative.toAdd x) = (0, 0) := hx
          (⟨(Multiplicative.toAdd x).1, by rw [pow_one]; exact congrArg Prod.fst hx'⟩,
           ⟨(Multiplicative.toAdd x).2, by rw [pow_one]; exact congrArg Prod.snd hx'⟩)
        invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨Multiplicative.ofAdd (x, y), by
          change p • (x, y) = (0, 0); exact Prod.ext (by rwa [pow_one] at hx) (by rwa [pow_one] at hy)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Nat.card_congr he1, Nat.card_prod,
      Nat.card_congr (zmod_torsion_equiv (p := p) (m := 1) (n := u)),
      Nat.card_congr (zmod_torsion_equiv (p := p) (m := 1) (n := v)),
      card_zmod_pow, card_zmod_pow, pow_add]
  have ht_eq : padicValNat p (Nat.card {x : G // x ^ p = 1}) = min 1 u + min 1 v := by
    exact Nat.pow_right_injective hp.out.two_le (htcard.symm.trans hpt)
  rw [ht_eq]
  by_cases hu0 : u = 0
  · subst hu0
    have hv0 : v = 0 := by omega
    subst hv0
    simp
  · by_cases hv0 : v = 0
    · subst hv0
      rw [if_neg hu0, if_pos rfl, show min 1 u + min 1 0 = 1 by omega]
      simp
    · rw [if_neg hu0, if_neg hv0, show min 1 u + min 1 v = 2 by omega]
      simp [Finset.prod_range_succ]

private lemma geom_sum_bound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * (Finset.range n).sum (fun k => p ^ k) ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have : (p - 1) * p ^ n = p ^ n * p - p ^ n := by
      rw [Nat.sub_mul, one_mul, mul_comm]
    have hle : p ^ n ≤ p ^ n * p := Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma geom_sum_mul_p1 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p + 1) * (Finset.range n).sum (fun k => p ^ k) ≤ 3 * p ^ n := by
  have h1 := geom_sum_bound hp n
  have h2 : p + 1 ≤ 3 * (p - 1) := by omega
  calc (p + 1) * (Finset.range n).sum (fun k => p ^ k)
      ≤ 3 * (p - 1) * (Finset.range n).sum (fun k => p ^ k) := Nat.mul_le_mul_right _ h2
    _ = 3 * ((p - 1) * (Finset.range n).sum (fun k => p ^ k)) := by ring
    _ ≤ 3 * p ^ n := Nat.mul_le_mul_left 3 h1

private lemma linear_le_pow {p : ℕ} (hp : 2 ≤ p) (b : ℕ) :
    1 + 2 * (p + 1) * b ≤ 4 * p ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    cases b with
    | zero => simp; omega
    | succ b' =>
      rw [pow_succ]
      have hge : p ^ (b' + 1) ≥ p := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (b' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith

private lemma double_mobius_bound (p a b : ℕ) [hp : Fact (Nat.Prime p)] (hba : b ≤ a) :
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    letI := Classical.propDecidable
    letI := Fintype.ofFinite (AddSubgroup A)
    letI : LocallyFiniteOrder (AddSubgroup A) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    ((Finset.univ : Finset (AddSubgroup A)).sum (fun B =>
      ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
        |IncidenceAlgebra.mu ℤ D B|)) ≤
      (((28 + 8 * (a - b)) * p ^ b : ℕ) : ℤ)) := by
  classical
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  letI := Fintype.ofFinite (AddSubgroup A)
  letI : LocallyFiniteOrder (AddSubgroup A) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  let types : Finset (ℕ × ℕ) := ((Finset.range (a + 1)) ×ˢ (Finset.range (b + 1))).filter (fun uv => uv.2 ≤ uv.1)
  let cnt : ℕ × ℕ → ℕ := fun uv =>
    if uv.1 = uv.2 then 1 else if uv.1 ≤ b then p ^ (uv.1 - uv.2 - 1) * (p + 1) else p ^ (b - uv.2)
  let wt : ℕ × ℕ → ℕ := fun uv =>
    if uv.1 = 0 then 1 else if uv.2 = 0 then 2 else 2 * (1 + p)
  have hpart : (Finset.univ : Finset (AddSubgroup A)) =
      types.biUnion (fun uv => (Finset.univ : Finset (AddSubgroup A)).filter
        (fun B : AddSubgroup A => Nonempty (B ≃+ (ZMod (p ^ uv.1) × ZMod (p ^ uv.2))))) := by
    ext B; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, types,
      Finset.mem_product, Finset.mem_range]
    rcases zmod_max_exp_elem hba B with ⟨u, v, hvu, hua, hvb, he⟩
    exact ⟨(u, v), ⟨⟨by omega, by omega⟩, hvu⟩, he⟩
  have hdisj : Set.PairwiseDisjoint (types : Set (ℕ × ℕ)) (fun uv =>
      (Finset.univ : Finset (AddSubgroup A)).filter
        (fun B : AddSubgroup A => Nonempty (B ≃+ (ZMod (p ^ uv.1) × ZMod (p ^ uv.2))))) := by
    intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hne
    exact Finset.disjoint_left.mpr fun B hB1 hB2 => by
      rcases (Finset.mem_filter.mp hB1).2 with ⟨e1⟩
      rcases (Finset.mem_filter.mp hB2).2 with ⟨e2⟩
      rcases type_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 (e1.symm.trans e2) with ⟨rfl, rfl⟩
      exact hne rfl
  have heq_sum : (Finset.univ : Finset (AddSubgroup A)).sum (fun B =>
      ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
        |IncidenceAlgebra.mu ℤ D B|)) =
      ((types.sum (fun uv => cnt uv * wt uv) : ℕ) : ℤ) := by
    conv_lhs => arg 1; rw [hpart]
    rw [Finset.sum_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    rcases Finset.mem_filter.mp huv with ⟨hpr, hvu⟩
    rcases Finset.mem_product.mp hpr with ⟨hua, hvb⟩
    rw [Finset.mem_range] at hua hvb
    have hinner : ∀ B ∈ (Finset.univ : Finset (AddSubgroup A)).filter
        (fun B : AddSubgroup A => Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v)))),
        ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
          |IncidenceAlgebra.mu ℤ D B|) = (wt (u, v) : ℤ) := by
      intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨eB⟩
      rw [inner_mobius_sum hvu B eB]
      dsimp only [wt]; split_ifs <;> push_cast <;> rfl
    have hsum1 : ((Finset.univ : Finset (AddSubgroup A)).filter
        (fun B : AddSubgroup A => Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v))))).sum
        (fun B => ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
          |IncidenceAlgebra.mu ℤ D B|)) =
        ((((Finset.univ : Finset (AddSubgroup A)).filter
          (fun B : AddSubgroup A => Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v))))).card * wt (u, v) : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    rw [hsum1, Nat.cast_mul]
    congr 1
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_subgroup_type p a b u v hvu (by omega) (by omega)]
      dsimp only [cnt]; congr 1
  dsimp only
  rw [heq_sum]
  exact_mod_cast (by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hsplit_u : types.sum (fun uv => cnt uv * wt uv) =
        (Finset.range (b + 1)).sum (fun v =>
          (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v))) := by
      have ht_eq : types = ((Finset.range (b + 1)).sigma (fun v => Finset.Icc v a)).map
          ⟨fun x => (x.2, x.1), fun ⟨v1, u1⟩ ⟨v2, u2⟩ h => by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩ := by
        ext ⟨u, v⟩
        simp only [types, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_map,
          Finset.mem_sigma, Finset.mem_Icc, Function.Embedding.coeFn_mk, Prod.mk.injEq, Sigma.exists]
        constructor
        · rintro ⟨⟨hua, hvb⟩, hvu⟩; exact ⟨v, u, ⟨hvb, hvu, by omega⟩, rfl⟩
        · rintro ⟨v', u', ⟨hv', ⟨hvu', hu'⟩⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨Nat.lt_succ_of_le hu', hv'⟩, hvu'⟩
      rw [ht_eq, Finset.sum_map, Finset.sum_sigma]
      rfl
    rw [hsplit_u]
    have hv0_split : (Finset.range (b + 1)).sum (fun v => (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v))) =
        (Finset.Icc 0 a).sum (fun u => cnt (u, 0) * wt (u, 0)) +
        (Finset.Icc 1 b).sum (fun v => (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v))) := by
      rw [Finset.range_eq_Ico, show Finset.Ico 0 (b + 1) = insert 0 (Finset.Icc 1 b) by ext v; simp; omega,
        Finset.sum_insert (by simp)]
    rw [hv0_split]
    have hs_v0 : (Finset.Icc 0 a).sum (fun u => cnt (u, 0) * wt (u, 0)) ≤
        1 + 6 * p ^ b + 2 * (a - b) * p ^ b := by
      have hsp1 : Finset.Icc 0 a = Finset.Icc 0 b ∪ Finset.Ioc b a := by ext u; simp; omega
      have hsp2 : Finset.Icc 0 b = insert 0 (Finset.Icc 1 b) := by ext u; simp; omega
      rw [hsp1, Finset.sum_union (by rw [Finset.disjoint_left]; intro u; simp; omega),
        hsp2, Finset.sum_insert (by simp)]
      have h0 : cnt (0, 0) * wt (0, 0) = 1 := by simp [cnt, wt]
      have h1 : (Finset.Icc 1 b).sum (fun u => cnt (u, 0) * wt (u, 0)) ≤ 6 * p ^ b := by
        calc (Finset.Icc 1 b).sum (fun u => cnt (u, 0) * wt (u, 0))
            = (Finset.range b).sum (fun k => p ^ k * (p + 1) * 2) := by
              refine Finset.sum_bij (fun u _ => u - 1) (fun u hu => by simp at hu ⊢; omega)
                (fun u1 h1 u2 h2 he => by simp at h1 h2; omega)
                (fun k hk => ⟨k + 1, by simp at hk ⊢; omega, by omega⟩)
                (fun u hu => by simp at hu; simp [cnt, wt, show u ≠ 0 by omega, hu.2])
          _ = 2 * ((p + 1) * (Finset.range b).sum (fun k => p ^ k)) := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ 2 * (3 * p ^ b) := Nat.mul_le_mul_left 2 (geom_sum_mul_p1 hp2 b)
          _ = 6 * p ^ b := by ring
      have h2 : (Finset.Ioc b a).sum (fun u => cnt (u, 0) * wt (u, 0)) = 2 * (a - b) * p ^ b := by
        have he : ∀ u ∈ Finset.Ioc b a, cnt (u, 0) * wt (u, 0) = p ^ b * 2 := by
          intro u hu; simp at hu; simp [cnt, wt, show u ≠ 0 by omega, show ¬ u ≤ b by omega]
        rw [Finset.sum_congr rfl he, Finset.sum_const, Nat.card_Ioc, smul_eq_mul]; ring
      linarith
    have hs_vp : (Finset.Icc 1 b).sum (fun v => (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v))) ≤
        2 * (p + 1) * b + 18 * p ^ b + 6 * (a - b) * p ^ b := by
      have hinner : ∀ v ∈ Finset.Icc 1 b,
          (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v)) ≤
            2 * (p + 1) + 6 * (p + 1) * p ^ (b - v) + 2 * (p + 1) * (a - b) * p ^ (b - v) := by
        intro v hv; simp at hv
        have hsp1 : Finset.Icc v a = insert v (Finset.Ioc v b ∪ Finset.Ioc b a) := by
          ext u; simp; omega
        rw [hsp1, Finset.sum_insert (by simp; omega), Finset.sum_union (by rw [Finset.disjoint_left]; intro u; simp; omega)]
        have hdiag : cnt (v, v) * wt (v, v) = 2 * (p + 1) := by
          simp [cnt, wt, show v ≠ 0 by omega]; ring
        have hmid : (Finset.Ioc v b).sum (fun u => cnt (u, v) * wt (u, v)) ≤ 6 * (p + 1) * p ^ (b - v) := by
          calc (Finset.Ioc v b).sum (fun u => cnt (u, v) * wt (u, v))
              = (Finset.range (b - v)).sum (fun k => p ^ k * (p + 1) * (2 * (1 + p))) := by
                refine Finset.sum_bij (fun u _ => u - v - 1) (fun u hu => by simp at hu ⊢; omega)
                  (fun u1 h1 u2 h2 he => by simp at h1 h2; omega)
                  (fun k hk => ⟨k + v + 1, by simp at hk ⊢; omega, by omega⟩)
                  (fun u hu => by simp at hu; simp [cnt, wt, show u ≠ v by omega, hu.2, show u ≠ 0 by omega, show v ≠ 0 by omega])
            _ = 2 * (p + 1) * ((p + 1) * (Finset.range (b - v)).sum (fun k => p ^ k)) := by
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ 2 * (p + 1) * (3 * p ^ (b - v)) := Nat.mul_le_mul_left _ (geom_sum_mul_p1 hp2 (b - v))
            _ = 6 * (p + 1) * p ^ (b - v) := by ring
        have hhi : (Finset.Ioc b a).sum (fun u => cnt (u, v) * wt (u, v)) = 2 * (p + 1) * (a - b) * p ^ (b - v) := by
          have he : ∀ u ∈ Finset.Ioc b a, cnt (u, v) * wt (u, v) = p ^ (b - v) * (2 * (1 + p)) := by
            intro u hu; simp at hu; simp [cnt, wt, show u ≠ v by omega, show ¬ u ≤ b by omega, show u ≠ 0 by omega, show v ≠ 0 by omega]
          rw [Finset.sum_congr rfl he, Finset.sum_const, Nat.card_Ioc, smul_eq_mul]; ring
        linarith
      have hsum_bv : (Finset.Icc 1 b).sum (fun v => p ^ (b - v)) = (Finset.range b).sum (fun k => p ^ k) := by
        refine Finset.sum_bij (fun v _ => b - v) (fun v hv => by simp at hv ⊢; omega)
          (fun v1 h1 v2 h2 he => by simp at h1 h2; omega)
          (fun k hk => ⟨b - k, by simp at hk ⊢; omega, by simp at hk; omega⟩)
          (fun _ _ => rfl)
      have hbound_bv : (p + 1) * (Finset.Icc 1 b).sum (fun v => p ^ (b - v)) ≤ 3 * p ^ b := by
        rw [hsum_bv]; exact geom_sum_mul_p1 hp2 b
      calc (Finset.Icc 1 b).sum (fun v => (Finset.Icc v a).sum (fun u => cnt (u, v) * wt (u, v)))
          ≤ (Finset.Icc 1 b).sum (fun v => 2 * (p + 1) + 6 * (p + 1) * p ^ (b - v) + 2 * (p + 1) * (a - b) * p ^ (b - v)) :=
            Finset.sum_le_sum hinner
        _ = 2 * (p + 1) * b + (6 + 2 * (a - b)) * ((p + 1) * (Finset.Icc 1 b).sum (fun v => p ^ (b - v))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, add_assoc]
            congr 1
            · ring
            · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
        _ ≤ 2 * (p + 1) * b + (6 + 2 * (a - b)) * (3 * p ^ b) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hbound_bv) _
        _ = 2 * (p + 1) * b + 18 * p ^ b + 6 * (a - b) * p ^ b := by ring
    have hlin := linear_le_pow hp2 b
    linarith : types.sum (fun uv => cnt uv * wt uv) ≤ (28 + 8 * (a - b)) * p ^ b)

private lemma main_part1 (p : ℕ) [Fact (Nat.Prime p)] (a b : ℕ) (hba : b ≤ a) :
    letI := Classical.propDecidable
    letI : NeZero (p ^ a) := ⟨pow_ne_zero a (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    letI := Fintype.ofFinite (AddSubgroup A)
    letI : LocallyFiniteOrder (AddSubgroup A) :=
      LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    let autFormula : ℕ :=
      if a = 0 then 1
      else if b = 0 then p ^ (a - 1) * (p - 1)
      else if a = b then p ^ (4 * a - 4) * (p ^ 2 - 1) * (p ^ 2 - p)
      else p ^ (a + 3 * b - 2) * (p - 1) ^ 2
    let DFormula : ℕ :=
      if a = b then 1 else p ^ (a - b - 1) * (p + 1)
    Nat.card (A ≃+ A) = autFormula ∧
    Nat.card A * (p ^ b) ^ 2 ≤ 4 * Nat.card (A ≃+ A) ∧
    (p = 2 → 0 < b → b < a → Nat.card A * (p ^ b) ^ 2 = 4 * Nat.card (A ≃+ A)) ∧
    Nat.card {ψ : (Fin 2 → ZMod (p ^ a)) →+ A // Function.Surjective ψ} =
      Nat.card (A ≃+ A) * DFormula ∧
    (∀ u v : ℕ, v ≤ u → u ≤ a → v ≤ b →
      Nat.card {B : AddSubgroup A // Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v)))} =
        if u = v then 1
        else if u ≤ b then p ^ (u - v - 1) * (p + 1)
        else p ^ (b - v)) ∧
    ((Finset.univ : Finset (AddSubgroup A)).sum (fun B =>
      ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
        |IncidenceAlgebra.mu ℤ D B|)) ≤
      (((28 + 8 * (a - b)) * p ^ b : ℕ) : ℤ)) := by
  refine ⟨?_, (aut_lower_and_eq p a b hba).1, (aut_lower_and_eq p a b hba).2, ?_, ?_, ?_⟩
  · convert card_aut_formula p a b hba
  · convert card_surj_formula p a b hba
  · intro u v hvu hua hvb
    convert card_subgroup_type p a b u v hvu hua hvb
  · convert double_mobius_bound p a b hba

private lemma rat_inv_geom_sum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (Finset.range n).sum (fun b => (1 : ℚ) / ((p ^ b : ℕ) : ℚ)) ≤ 2 := by
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h1 : (Finset.range n).sum (fun b => (1 : ℚ) / ((p ^ b : ℕ) : ℚ)) ≤
      (Finset.range n).sum (fun b => (1 / 2 : ℚ) ^ b) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [one_div_pow, Nat.cast_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hpq b)
  refine h1.trans ?_
  clear h1 hpq p hp
  have hhalf : ∀ n : ℕ, (Finset.range n).sum (fun b => (1 / 2 : ℚ) ^ b) = 2 - 2 * (1 / 2 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hhalf]; linarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) n]

private lemma main_part2 (p : ℕ) [hp : Fact (Nat.Prime p)] (e r : ℕ) :
    letI := Classical.propDecidable
    let B1 : ℕ → ℕ := fun b =>
      letI : NeZero (p ^ (e - b)) := ⟨pow_ne_zero (e - b) (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
      letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
      let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
      letI := Fintype.ofFinite (AddSubgroup Ab)
      letI : LocallyFiniteOrder (AddSubgroup Ab) :=
        LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
      (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
        ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
          Int.natAbs (IncidenceAlgebra.mu ℤ D B)))
    let DA : ℕ → ℚ := fun b =>
      let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
      (Nat.card {ψ : (Fin 2 → ZMod (p ^ (e - b))) →+ Ab // Function.Surjective ψ} : ℚ) /
        (Nat.card (Ab ≃+ Ab) : ℚ)
    (Finset.range (e / 2 + 1)).sum (fun b =>
      ((2 + B1 b : ℕ) : ℚ) /
        (((p ^ (e * r) * Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) : ℕ) : ℚ))) ≤
      ((240 + 64 * e : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) ∧
    (Finset.range (e / 2 + 1)).sum (fun b => ((2 + B1 b : ℕ) : ℚ) * DA b) ≤
      ((120 + 32 * e : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) := by
  classical
  dsimp only
  have hp2 : 2 ≤ p := hp.out.two_le
  have hppos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
  have hB1 : ∀ b ∈ Finset.range (e / 2 + 1),
      2 + (letI := Fintype.ofFinite (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))
           letI : LocallyFiniteOrder (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
             LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
           (Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).sum (fun B =>
             ((Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).filter (fun D => D ≤ B)).sum (fun D =>
               Int.natAbs (IncidenceAlgebra.mu ℤ D B)))) ≤ (30 + 8 * e) * p ^ b := by
    intro b hb
    have hba : b ≤ e - b := by rw [Finset.mem_range] at hb; omega
    let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
    letI := Fintype.ofFinite (AddSubgroup Ab)
    letI : LocallyFiniteOrder (AddSubgroup Ab) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    have hdm := double_mobius_bound p (e - b) b hba
    have hcast : (((Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
        ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
          Int.natAbs (IncidenceAlgebra.mu ℤ D B))) : ℕ) : ℤ) ≤
        (((28 + 8 * (e - b - b)) * p ^ b : ℕ) : ℤ) := by
      convert hdm using 1
      simp only [Nat.cast_sum, Int.natCast_natAbs]
      congr 1
    have hnat : (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
        ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
          Int.natAbs (IncidenceAlgebra.mu ℤ D B))) ≤ (28 + 8 * (e - b - b)) * p ^ b :=
      Int.ofNat_le.mp hcast
    have h1pb : 1 ≤ p ^ b := Nat.one_le_pow b p hp.out.pos
    have hsub : e - b - b ≤ e := by omega
    have hgoal : 2 + (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
        ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
          Int.natAbs (IncidenceAlgebra.mu ℤ D B))) ≤ (30 + 8 * e) * p ^ b := by nlinarith
    convert hgoal
  have hgeom := rat_inv_geom_sum hp2 (e / 2 + 1)
  constructor
  · have hterm : ∀ b ∈ Finset.range (e / 2 + 1),
        let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
        letI := Fintype.ofFinite (AddSubgroup Ab)
        letI : LocallyFiniteOrder (AddSubgroup Ab) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
        ((2 + (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
          ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
            Int.natAbs (IncidenceAlgebra.mu ℤ D B))) : ℕ) : ℚ) /
          (((p ^ (e * r) * Nat.card (Ab ≃+ Ab) : ℕ) : ℚ)) ≤
        ((4 * (30 + 8 * e) : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) * ((1 : ℚ) / ((p ^ b : ℕ) : ℚ)) := by
      intro b hb
      have hbe : b ≤ e := by rw [Finset.mem_range] at hb; omega
      have hba : b ≤ e - b := by rw [Finset.mem_range] at hb; omega
      haveI := zmod_pow_neZero (p := p) (e - b)
      haveI := zmod_pow_neZero (p := p) b
      haveI := Fintype.ofFinite ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b)))
      have haut_pos : 0 < Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        Nat.card_pos_iff.mpr ⟨⟨AddEquiv.refl _⟩, inferInstance⟩
      have hlow := (aut_lower_and_eq p (e - b) b hba).1
      rw [Nat.card_prod, card_zmod_pow, card_zmod_pow] at hlow
      have hlow' : p ^ (e + 2 * b) ≤ 4 * Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) := by
        convert hlow using 1
        rw [sq, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hlowq : ((p ^ (e + 2 * b) : ℕ) : ℚ) ≤
          4 * (Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) : ℚ) := by
        exact_mod_cast hlow'
      letI : Fintype (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        Fintype.ofFinite (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))
      letI : LocallyFiniteOrder (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
      have hbq : ((2 + (Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).sum (fun B =>
          ((Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).filter (fun D => D ≤ B)).sum (fun D =>
            Int.natAbs (IncidenceAlgebra.mu ℤ D B))) : ℕ) : ℚ) ≤ ((30 + 8 * e : ℕ) : ℚ) * ((p ^ b : ℕ) : ℚ) := by
        exact_mod_cast hB1 b hb
      dsimp only
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at hlowq hbq ⊢
      have hexp : (p : ℚ) ^ (e * r) * (p : ℚ) ^ (e + 2 * b) = (p : ℚ) ^ (e * (r + 1)) * (p : ℚ) ^ b * (p : ℚ) ^ b := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have hnn : 0 ≤ (p : ℚ) ^ (e * r) := by positivity
      have hnn2 : 0 ≤ 30 + 8 * (e : ℚ) := by positivity
      have hnn3 : 0 ≤ (p : ℚ) ^ (e * (r + 1)) * (p : ℚ) ^ b := by positivity
      calc (2 + ∑ x : AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)),
              ∑ x_1 ∈ (Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).filter (fun D => D ≤ x),
                ((IncidenceAlgebra.mu ℤ x_1 x).natAbs : ℚ)) * ((p : ℚ) ^ (e * (r + 1)) * (p : ℚ) ^ b)
          ≤ ((30 + 8 * (e : ℚ)) * (p : ℚ) ^ b) * ((p : ℚ) ^ (e * (r + 1)) * (p : ℚ) ^ b) :=
            mul_le_mul_of_nonneg_right hbq hnn3
        _ = (30 + 8 * (e : ℚ)) * ((p : ℚ) ^ (e * r) * (p : ℚ) ^ (e + 2 * b)) := by rw [hexp]; ring
        _ ≤ (30 + 8 * (e : ℚ)) * ((p : ℚ) ^ (e * r) *
              (4 * (Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) : ℚ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlowq hnn) hnn2
        _ = 4 * (30 + 8 * (e : ℚ)) * ((p : ℚ) ^ (e * r) *
              (Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) : ℚ)) := by ring
    calc _ ≤ (Finset.range (e / 2 + 1)).sum (fun b =>
            ((4 * (30 + 8 * e) : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) * ((1 : ℚ) / ((p ^ b : ℕ) : ℚ))) :=
          Finset.sum_le_sum hterm
      _ = ((4 * (30 + 8 * e) : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) *
            (Finset.range (e / 2 + 1)).sum (fun b => (1 : ℚ) / ((p ^ b : ℕ) : ℚ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 * (30 + 8 * e) : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((240 + 64 * e : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) := by push_cast; ring
  · have hterm : ∀ b ∈ Finset.range (e / 2 + 1),
        let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
        letI := Fintype.ofFinite (AddSubgroup Ab)
        letI : LocallyFiniteOrder (AddSubgroup Ab) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
        ((2 + (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
          ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
            Int.natAbs (IncidenceAlgebra.mu ℤ D B))) : ℕ) : ℚ) *
          ((Nat.card {ψ : (Fin 2 → ZMod (p ^ (e - b))) →+ Ab // Function.Surjective ψ} : ℚ) /
            (Nat.card (Ab ≃+ Ab) : ℚ)) ≤
        ((2 * (30 + 8 * e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) * ((1 : ℚ) / ((p ^ b : ℕ) : ℚ)) := by
      intro b hb
      have hba : b ≤ e - b := by rw [Finset.mem_range] at hb; omega
      have hbe : b ≤ e := by omega
      haveI := zmod_pow_neZero (p := p) (e - b)
      haveI := zmod_pow_neZero (p := p) b
      haveI := Fintype.ofFinite ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b)))
      have haut_pos : 0 < Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        Nat.card_pos_iff.mpr ⟨⟨AddEquiv.refl _⟩, inferInstance⟩
      dsimp only
      rw [card_surj_formula p (e - b) b hba, Nat.cast_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr haut_pos.ne')]
      have hD_le : (if e - b = b then 1 else p ^ (e - b - b - 1) * (p + 1)) ≤ 2 * p ^ (e - b - b) := by
        split_ifs with heq
        · have := Nat.one_le_pow (e - b - b) p hp.out.pos; omega
        · have : p ^ (e - b - b) = p ^ (e - b - b - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [this]
          have hp1 : p + 1 ≤ 2 * p := by omega
          calc p ^ (e - b - b - 1) * (p + 1)
              ≤ p ^ (e - b - b - 1) * (2 * p) := Nat.mul_le_mul_left _ hp1
            _ = 2 * (p ^ (e - b - b - 1) * p) := by ring
      have hDq : ((if e - b = b then 1 else p ^ (e - b - b - 1) * (p + 1) : ℕ) : ℚ) ≤
          2 * ((p ^ (e - b - b) : ℕ) : ℚ) := by exact_mod_cast hD_le
      letI : Fintype (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        Fintype.ofFinite (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))
      letI : LocallyFiniteOrder (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b))) :=
        LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
      have hbq : ((2 + (Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).sum (fun B =>
          ((Finset.univ : Finset (AddSubgroup (ZMod (p ^ (e - b)) × ZMod (p ^ b)))).filter (fun D => D ≤ B)).sum (fun D =>
            Int.natAbs (IncidenceAlgebra.mu ℤ D B))) : ℕ) : ℚ) ≤ ((30 + 8 * e : ℕ) : ℚ) * ((p ^ b : ℕ) : ℚ) := by
        exact_mod_cast hB1 b hb
      have hprod_le := mul_le_mul hbq hDq (by positivity) (by positivity)
      refine hprod_le.trans (le_of_eq ?_)
      push_cast
      have hpb : (p : ℚ) ^ b ≠ 0 := (pow_pos hppos b).ne'
      have hexp : (p : ℚ) ^ b * (p : ℚ) ^ (e - b - b) * (p : ℚ) ^ b = (p : ℚ) ^ e := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      field_simp [hpb]
      rw [← hexp]; ring
    calc _ ≤ (Finset.range (e / 2 + 1)).sum (fun b =>
            ((2 * (30 + 8 * e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) * ((1 : ℚ) / ((p ^ b : ℕ) : ℚ))) :=
          Finset.sum_le_sum hterm
      _ = ((2 * (30 + 8 * e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) *
            (Finset.range (e / 2 + 1)).sum (fun b => (1 : ℚ) / ((p ^ b : ℕ) : ℚ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * (30 + 8 * e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((120 + 32 * e : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) := by push_cast; ring

end Ms14PGroupAux

theorem Conjectures.Erdos.Ms142genPgroupAutSubgroupsAndHallCost : (letI := Classical.propDecidable;
(∀ (p : ℕ) [Fact (Nat.Prime p)] (a b : ℕ), b ≤ a →
  letI : NeZero (p ^ a) := ⟨pow_ne_zero a (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
  letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  letI := Fintype.ofFinite (AddSubgroup A)
  letI : LocallyFiniteOrder (AddSubgroup A) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  let autFormula : ℕ :=
    if a = 0 then 1
    else if b = 0 then p ^ (a - 1) * (p - 1)
    else if a = b then p ^ (4 * a - 4) * (p ^ 2 - 1) * (p ^ 2 - p)
    else p ^ (a + 3 * b - 2) * (p - 1) ^ 2
  let DFormula : ℕ :=
    if a = b then 1 else p ^ (a - b - 1) * (p + 1)
  Nat.card (A ≃+ A) = autFormula ∧
  Nat.card A * (p ^ b) ^ 2 ≤ 4 * Nat.card (A ≃+ A) ∧
  (p = 2 → 0 < b → b < a → Nat.card A * (p ^ b) ^ 2 = 4 * Nat.card (A ≃+ A)) ∧
  Nat.card {ψ : (Fin 2 → ZMod (p ^ a)) →+ A // Function.Surjective ψ} =
    Nat.card (A ≃+ A) * DFormula ∧
  (∀ u v : ℕ, v ≤ u → u ≤ a → v ≤ b →
    Nat.card {B : AddSubgroup A // Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v)))} =
      if u = v then 1
      else if u ≤ b then p ^ (u - v - 1) * (p + 1)
      else p ^ (b - v)) ∧
  ((Finset.univ : Finset (AddSubgroup A)).sum (fun B =>
    ((Finset.univ : Finset (AddSubgroup A)).filter (fun D => D ≤ B)).sum (fun D =>
      |IncidenceAlgebra.mu ℤ D B|)) ≤
    (((28 + 8 * (a - b)) * p ^ b : ℕ) : ℤ))) ∧
(∀ (p : ℕ) [Fact (Nat.Prime p)] (e r : ℕ),
  let B1 : ℕ → ℕ := fun b =>
    letI : NeZero (p ^ (e - b)) := ⟨pow_ne_zero (e - b) (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))⟩
    let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
    letI := Fintype.ofFinite (AddSubgroup Ab)
    letI : LocallyFiniteOrder (AddSubgroup Ab) :=
      LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    (Finset.univ : Finset (AddSubgroup Ab)).sum (fun B =>
      ((Finset.univ : Finset (AddSubgroup Ab)).filter (fun D => D ≤ B)).sum (fun D =>
        Int.natAbs (IncidenceAlgebra.mu ℤ D B)))
  let DA : ℕ → ℚ := fun b =>
    let Ab := ZMod (p ^ (e - b)) × ZMod (p ^ b)
    (Nat.card {ψ : (Fin 2 → ZMod (p ^ (e - b))) →+ Ab // Function.Surjective ψ} : ℚ) /
      (Nat.card (Ab ≃+ Ab) : ℚ)
  (Finset.range (e / 2 + 1)).sum (fun b =>
    ((2 + B1 b : ℕ) : ℚ) /
      (((p ^ (e * r) * Nat.card ((ZMod (p ^ (e - b)) × ZMod (p ^ b)) ≃+ (ZMod (p ^ (e - b)) × ZMod (p ^ b))) : ℕ) : ℚ))) ≤
    ((240 + 64 * e : ℕ) : ℚ) / ((p ^ (e * (r + 1)) : ℕ) : ℚ) ∧
  (Finset.range (e / 2 + 1)).sum (fun b => ((2 + B1 b : ℕ) : ℚ) * DA b) ≤
    ((120 + 32 * e : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ))) := by
  exact ⟨Ms14PGroupAux.main_part1, Ms14PGroupAux.main_part2⟩

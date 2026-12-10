import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.RoughEngine1

open scoped BigOperators

namespace TA31D

universe u

private theorem bucketsOf_lt_re :
    ∀ g ∈ ([1, 3, 4, 8, 12, 16, 24, 48] : List ℕ),
      ∀ i ∈ List.range (bucketsOf g).length, (bucketsOf g).getD i 0 < g := by decide

def U16Sub (F W L : ℕ) (u : U16) : Prop :=
  u.u00 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 0 0) ∧
  u.u01 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 0 1) ∧
  u.u02 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 0 2) ∧
  u.u03 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 0 3) ∧
  u.u10 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 1 0) ∧
  u.u11 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 1 1) ∧
  u.u12 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 1 2) ∧
  u.u13 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 1 3) ∧
  u.u20 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 2 0) ∧
  u.u21 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 2 1) ∧
  u.u22 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 2 2) ∧
  u.u23 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 2 3) ∧
  u.u30 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 3 0) ∧
  u.u31 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 3 1) ∧
  u.u32 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 3 2) ∧
  u.u33 % (2 ^ (16 * L) - 1) = packW 16 L (subCount16 F W L 3 3)

theorem stage2Fused_of_sub {F W P q S : ℕ} {u : U16} (hQ : QValidGen q P W) (h16S : 16 ∣ S)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j))
    (hu : U16Sub F W (lOf q) u) :
    stage2Fused (mkQCtxF q id) S u = packW 16 (qLanes q) (laneSurv F W S q) := by
  have hQ' := hQ
  obtain ⟨hg_cases, hL0, hq, hinv, _, _, _, _, hW2M, hW1M_or, _⟩ := hQ
  set g := gOf q; set L := lOf q; set M := 2 ^ (16 * L) - 1
  set sh := (invStep g L * (3 * S / g)) % L
  have hSe : S % 2 = 0 := by omega
  have hg_dvd : g ∣ 48 := by rcases hg_cases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hsh_lt : sh < L := Nat.mod_lt _ hL0
  have hsub : ∀ off s, off < 4 → s < 4 → ∀ k < L, subCount16 F W L off s k < 2 ^ 16 - 1 := fun off s hoff hs k hk =>
    subCount16_lt_65535_of_not_dvd5 hL0 hSe hoff hs hk hW2M hW1M_or hF5
  let sc : ℕ → ℕ → ℕ → ℕ := fun o s k => subCount16 F W L o s ((k + L - shQGen q o s) % L)
  have hmr1 : ∀ o s x, o < 4 → s < 4 → x % M = packW 16 L (subCount16 F W L o s) →
      (Nat.shiftLeft x (Nat.mul 16 (shQGen q o s))) % M = packW 16 L (sc o s) % M := by
    intro o s x ho hs hx
    change (x <<< (16 * shQGen q o s)) % M = _
    rw [Nat.shiftLeft_eq, Nat.mul_mod, hx, Nat.mul_mod_mod, ← Nat.shiftLeft_eq]
    have hshQ_lt : shQGen q o s < L := by unfold shQGen; exact Nat.mod_lt _ hL0
    exact packW_shl_mod_mersenne hL0 hshQ_lt (fun k hk => (hsub o s ho hs k hk).trans (by decide))
  have haddM : ∀ a b fa fb, a % M = packW 16 L fa % M → b % M = packW 16 L fb % M →
      (Nat.add a b) % M = packW 16 L (fun k => fa k + fb k) % M := fun a b fa fb ha hb => by
    change (a + b) % M = _
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod, packW_add]
  have hmr2 : ∀ o0 s0 o1 s1 x0 x1, o0 < 4 → s0 < 4 → o1 < 4 → s1 < 4 →
      x0 % M = packW 16 L (subCount16 F W L o0 s0) → x1 % M = packW 16 L (subCount16 F W L o1 s1) →
      (shAdd2 (Nat.mul 16 (shQGen q o0 s0)) (Nat.mul 16 (shQGen q o1 s1)) x0 x1) % M =
        packW 16 L (fun k => sc o0 s0 k + sc o1 s1 k) % M := fun o0 s0 o1 s1 x0 x1 ho0 hs0 ho1 hs1 hx0 hx1 =>
    haddM _ _ _ _ (hmr1 o0 s0 x0 ho0 hs0 hx0) (hmr1 o1 s1 x1 ho1 hs1 hx1)
  have hmr4 : ∀ o0 s0 o1 s1 o2 s2 o3 s3 x0 x1 x2 x3,
      o0 < 4 → s0 < 4 → o1 < 4 → s1 < 4 → o2 < 4 → s2 < 4 → o3 < 4 → s3 < 4 →
      x0 % M = packW 16 L (subCount16 F W L o0 s0) → x1 % M = packW 16 L (subCount16 F W L o1 s1) →
      x2 % M = packW 16 L (subCount16 F W L o2 s2) → x3 % M = packW 16 L (subCount16 F W L o3 s3) →
      (shAdd4 (Nat.mul 16 (shQGen q o0 s0)) (Nat.mul 16 (shQGen q o1 s1)) (Nat.mul 16 (shQGen q o2 s2)) (Nat.mul 16 (shQGen q o3 s3)) x0 x1 x2 x3) % M =
        packW 16 L (fun k => (sc o0 s0 k + sc o1 s1 k) + (sc o2 s2 k + sc o3 s3 k)) % M := fun o0 s0 o1 s1 o2 s2 o3 s3 x0 x1 x2 x3 ho0 hs0 ho1 hs1 ho2 hs2 ho3 hs3 hx0 hx1 hx2 hx3 =>
    haddM _ _ _ _ (haddM _ _ _ _ (hmr1 o0 s0 x0 ho0 hs0 hx0) (hmr1 o1 s1 x1 ho1 hs1 hx1))
                  (haddM _ _ _ _ (hmr1 o2 s2 x2 ho2 hs2 hx2) (hmr1 o3 s3 x3 ho3 hs3 hx3))
  have hg_mem : g ∈ ([1, 3, 4, 8, 12, 16, 24, 48] : List ℕ) := by
    rcases hg_cases with h | h | h | h | h | h | h | h <;> simp [h]
  have hbuck : ∀ (bi x : ℕ) (fb : ℕ → ℕ), bi < (bucketsOf g).length →
      x % M = packW 16 L fb % M →
      (∀ k, fb k = ∑ r ∈ (Finset.range 16).filter (fun r => val6 0 r % g = (bucketsOf g).getD bi 0), sc (r % 4) (r / 4) k) →
      modSh (Nat.mul 16 sh) M x = packW 16 L (fun k => laneSurv F W S q (bi * L + k)) := by
    intro bi x fb hbi hx hfb
    have hb_lt : (bucketsOf g).getD bi 0 < g := bucketsOf_lt_re g hg_mem bi (List.mem_range.mpr hbi)
    have hlane : ∀ k < L, fb ((k + L - sh) % L) = laneSurv F W S q (bi * L + k) := fun k hk => by
      rw [hfb]; unfold laneSurv laneRes; dsimp only
      have hdiv : (bi * L + k) / L = bi := by rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (bi * L + k) % L = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [hdiv, hmod]
      exact (survCount_eq_finset_sum hg_dvd rfl rfl hq hL0 hinv h16S hb_lt hk).symm
    have hflt : ∀ k < L, fb k < 2 ^ 16 - 1 := fun k hk => by
      set k' := (k + sh) % L
      have hk' : k' < L := Nat.mod_lt _ hL0
      have hback : (k' + L - sh) % L = k := by
        dsimp only [k']
        by_cases hlt : k + sh < L
        · rw [Nat.mod_eq_of_lt hlt, show k + sh + L - sh = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hm : (k + sh) % L = k + sh - L := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm, show k + sh - L + L - sh = k by omega, Nat.mod_eq_of_lt hk]
      have h1 := hlane k' hk'
      rw [hback] at h1; rw [h1]
      have hidx : bi * L + k' < qLanes q := by
        unfold qLanes; change bi * L + k' < (bucketsOf g).length * L
        have : bi * L + L ≤ (bucketsOf g).length * L := by
          calc bi * L + L = (bi + 1) * L := by ring
            _ ≤ (bucketsOf g).length * L := Nat.mul_le_mul_right L hbi
        omega
      exact survCount_lt_65535_of_not_dvd5 hQ' h16S hidx hF5
    change modSh (16 * sh) (2 ^ (16 * L) - 1) x = _
    rw [modSh_packW hL0 hsh_lt hx hflt]
    unfold packW; refine Finset.sum_congr rfl fun k hk => congrArg (· * _) (hlane k (Finset.mem_range.mp hk))
  have hmodM_eq : Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 L)) 1 = M := by
    change (1 <<< (16 * L)) - 1 = 2 ^ (16 * L) - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
  obtain ⟨u00, u01, u02, u03, u10, u11, u12, u13, u20, u21, u22, u23, u30, u31, u32, u33⟩ := hu
  have d0 : 0 < 4 := by decide
  have d1 : 1 < 4 := by decide
  have d2 : 2 < 4 := by decide
  have d3 : 3 < 4 := by decide
  have hsh_eq : Nat.mod (Nat.mul (invStep (gOf q) (lOf q)) (Nat.div (Nat.mul 3 S) (gOf q))) (lOf q) = sh := rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hmodM_eq, hsh_eq, show lOf q = L from rfl]
  change (if Nat.beq g 1 then _ else if Nat.beq g 3 then _ else if Nat.beq g 4 then _ else
          if Nat.beq g 8 then _ else if Nat.beq g 12 then _ else if Nat.beq g 16 then _ else
          if Nat.beq g 24 then _ else _) = _
  have hqL : qLanes q = (bucketsOf g).length * L := rfl
  rw [hqL]
  have hf_sc : ∀ (m b : ℕ) (S : Finset ℕ) (_ : (Finset.range 16).filter (fun r => val6 0 r % m = b) = S)
      (k : ℕ), ∑ r ∈ (Finset.range 16).filter (fun r => val6 0 r % m = b), sc (r % 4) (r / 4) k = ∑ r ∈ S, sc (r % 4) (r / 4) k :=
    fun _ _ _ hS _ => by rw [hS]
  have hbk1 : bucketsOf 1 = [0] := rfl
  have hbk3 : bucketsOf 3 = [1, 2] := rfl
  have hbk4 : bucketsOf 4 = [1, 3] := rfl
  have hbk8 : bucketsOf 8 = [1, 3, 5, 7] := rfl
  have hbk12 : bucketsOf 12 = [1, 5, 7, 11] := rfl
  have hbk16 : bucketsOf 16 = [1, 3, 5, 7, 9, 11, 13, 15] := rfl
  have hbk24 : bucketsOf 24 = [1, 5, 7, 11, 13, 17, 19, 23] := rfl
  have hbk48 : bucketsOf 48 = [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47] := rfl
  rcases hg_cases with hg1 | hg3 | hg4 | hg8 | hg12 | hg16 | hg24 | hg48
  · simp only [hg1, Nat.beq_refl, ite_true, show (bucketsOf 1).length = 1 from rfl, Nat.one_mul]
    have h0 := hmr4 0 0 0 1 0 2 0 3 _ _ _ _ d0 d0 d0 d1 d0 d2 d0 d3 u00 u01 u02 u03
    have h1 := hmr4 1 0 1 1 1 2 1 3 _ _ _ _ d1 d0 d1 d1 d1 d2 d1 d3 u10 u11 u12 u13
    have h2 := hmr4 2 0 2 1 2 2 2 3 _ _ _ _ d2 d0 d2 d1 d2 d2 d2 d3 u20 u21 u22 u23
    have h3 := hmr4 3 0 3 1 3 2 3 3 _ _ _ _ d3 d0 d3 d1 d3 d2 d3 d3 u30 u31 u32 u33
    have hall := haddM _ _ _ _ (haddM _ _ _ _ h0 h1) (haddM _ _ _ _ h2 h3)
    have hfilt : (Finset.range 16).filter (fun r => val6 0 r % 1 = 0) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide
    have hb := hbuck 0 _ _ (by simp [hg1, hbk1]) hall (fun k => by
      simp only [hg1, hbk1, List.getD_cons_zero, hf_sc _ _ _ hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    simpa [Nat.zero_mul, Nat.zero_add] using hb
  · simp only [hg3, Nat.beq_refl, ite_true, ite_false, show Nat.beq 3 1 = false from rfl, Bool.false_eq_true, show (bucketsOf 3).length = 2 from rfl]
    have h0 := hmr4 0 0 0 1 0 2 0 3 _ _ _ _ d0 d0 d0 d1 d0 d2 d0 d3 u00 u01 u02 u03
    have h2 := hmr4 2 0 2 1 2 2 2 3 _ _ _ _ d2 d0 d2 d1 d2 d2 d2 d3 u20 u21 u22 u23
    have h1 := hmr4 1 0 1 1 1 2 1 3 _ _ _ _ d1 d0 d1 d1 d1 d2 d1 d3 u10 u11 u12 u13
    have h3 := hmr4 3 0 3 1 3 2 3 3 _ _ _ _ d3 d0 d3 d1 d3 d2 d3 d3 u30 u31 u32 u33
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 3 = 1) = {0,2,4,6,8,10,12,14} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 3 = 2) = {1,3,5,7,9,11,13,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg3, hbk3]) (haddM _ _ _ _ h0 h2) (fun k => by simp only [hg3, hbk3, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb1 := hbuck 1 _ _ (by simp [hg3, hbk3]) (haddM _ _ _ _ h1 h3) (fun k => by simp only [hg3, hbk3, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    rw [hb0, hb1]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat2 (L := L) (f := laneSurv F W S q)
  · simp only [hg4, Nat.beq_refl, ite_true, ite_false, show Nat.beq 4 1 = false from rfl, show Nat.beq 4 3 = false from rfl, Bool.false_eq_true, show (bucketsOf 4).length = 2 from rfl]
    have h0 := hmr4 0 0 0 1 0 2 0 3 _ _ _ _ d0 d0 d0 d1 d0 d2 d0 d3 u00 u01 u02 u03
    have h1 := hmr4 1 0 1 1 1 2 1 3 _ _ _ _ d1 d0 d1 d1 d1 d2 d1 d3 u10 u11 u12 u13
    have h2 := hmr4 2 0 2 1 2 2 2 3 _ _ _ _ d2 d0 d2 d1 d2 d2 d2 d3 u20 u21 u22 u23
    have h3 := hmr4 3 0 3 1 3 2 3 3 _ _ _ _ d3 d0 d3 d1 d3 d2 d3 d3 u30 u31 u32 u33
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 4 = 1) = {0,1,4,5,8,9,12,13} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 4 = 3) = {2,3,6,7,10,11,14,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg4, hbk4]) (haddM _ _ _ _ h0 h1) (fun k => by simp only [hg4, hbk4, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb1 := hbuck 1 _ _ (by simp [hg4, hbk4]) (haddM _ _ _ _ h2 h3) (fun k => by simp only [hg4, hbk4, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    rw [hb0, hb1]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat2 (L := L) (f := laneSurv F W S q)
  · simp only [hg8, Nat.beq_refl, ite_true, ite_false, show Nat.beq 8 1 = false from rfl, show Nat.beq 8 3 = false from rfl, show Nat.beq 8 4 = false from rfl, Bool.false_eq_true, show (bucketsOf 8).length = 4 from rfl]
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 8 = 1) = {0,5,8,13} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 8 = 3) = {3,6,11,14} := by decide
    have hf2 : (Finset.range 16).filter (fun r => val6 0 r % 8 = 5) = {1,4,9,12} := by decide
    have hf3 : (Finset.range 16).filter (fun r => val6 0 r % 8 = 7) = {2,7,10,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg8, hbk8]) (hmr4 0 0 1 1 0 2 1 3 _ _ _ _ d0 d0 d1 d1 d0 d2 d1 d3 u00 u11 u02 u13) (fun k => by simp only [hg8, hbk8, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb1 := hbuck 1 _ _ (by simp [hg8, hbk8]) (hmr4 3 0 2 1 3 2 2 3 _ _ _ _ d3 d0 d2 d1 d3 d2 d2 d3 u30 u21 u32 u23) (fun k => by simp only [hg8, hbk8, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb2 := hbuck 2 _ _ (by simp [hg8, hbk8]) (hmr4 1 0 0 1 1 2 0 3 _ _ _ _ d1 d0 d0 d1 d1 d2 d0 d3 u10 u01 u12 u03) (fun k => by simp only [hg8, hbk8, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf2]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb3 := hbuck 3 _ _ (by simp [hg8, hbk8]) (hmr4 2 0 3 1 2 2 3 3 _ _ _ _ d2 d0 d3 d1 d2 d2 d3 d3 u20 u31 u22 u33) (fun k => by simp only [hg8, hbk8, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf3]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    rw [hb0, hb1, hb2, hb3]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat4 (L := L) (f := laneSurv F W S q)
  · simp only [hg12, Nat.beq_refl, ite_true, ite_false, show Nat.beq 12 1 = false from rfl, show Nat.beq 12 3 = false from rfl, show Nat.beq 12 4 = false from rfl, show Nat.beq 12 8 = false from rfl, Bool.false_eq_true, show (bucketsOf 12).length = 4 from rfl]
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 12 = 1) = {0,4,8,12} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 12 = 5) = {1,5,9,13} := by decide
    have hf2 : (Finset.range 16).filter (fun r => val6 0 r % 12 = 7) = {2,6,10,14} := by decide
    have hf3 : (Finset.range 16).filter (fun r => val6 0 r % 12 = 11) = {3,7,11,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg12, hbk12]) (hmr4 0 0 0 1 0 2 0 3 _ _ _ _ d0 d0 d0 d1 d0 d2 d0 d3 u00 u01 u02 u03) (fun k => by simp only [hg12, hbk12, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb1 := hbuck 1 _ _ (by simp [hg12, hbk12]) (hmr4 1 0 1 1 1 2 1 3 _ _ _ _ d1 d0 d1 d1 d1 d2 d1 d3 u10 u11 u12 u13) (fun k => by simp only [hg12, hbk12, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb2 := hbuck 2 _ _ (by simp [hg12, hbk12]) (hmr4 2 0 2 1 2 2 2 3 _ _ _ _ d2 d0 d2 d1 d2 d2 d2 d3 u20 u21 u22 u23) (fun k => by simp only [hg12, hbk12, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf2]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    have hb3 := hbuck 3 _ _ (by simp [hg12, hbk12]) (hmr4 3 0 3 1 3 2 3 3 _ _ _ _ d3 d0 d3 d1 d3 d2 d3 d3 u30 u31 u32 u33) (fun k => by simp only [hg12, hbk12, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf3]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv]; ring)
    rw [hb0, hb1, hb2, hb3]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat4 (L := L) (f := laneSurv F W S q)
  · simp only [hg16, Nat.beq_refl, ite_true, ite_false, show Nat.beq 16 1 = false from rfl, show Nat.beq 16 3 = false from rfl, show Nat.beq 16 4 = false from rfl, show Nat.beq 16 8 = false from rfl, show Nat.beq 16 12 = false from rfl, Bool.false_eq_true, show (bucketsOf 16).length = 8 from rfl]
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 1) = {0,5} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 3) = {6,11} := by decide
    have hf2 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 5) = {1,12} := by decide
    have hf3 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 7) = {2,7} := by decide
    have hf4 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 9) = {8,13} := by decide
    have hf5 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 11) = {3,14} := by decide
    have hf6 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 13) = {4,9} := by decide
    have hf7 : (Finset.range 16).filter (fun r => val6 0 r % 16 = 15) = {10,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg16, hbk16]) (hmr2 0 0 1 1 _ _ d0 d0 d1 d1 u00 u11) (fun k => by simp only [hg16, hbk16, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb1 := hbuck 1 _ _ (by simp [hg16, hbk16]) (hmr2 2 1 3 2 _ _ d2 d1 d3 d2 u21 u32) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb2 := hbuck 2 _ _ (by simp [hg16, hbk16]) (hmr2 1 0 0 3 _ _ d1 d0 d0 d3 u10 u03) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf2]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb3 := hbuck 3 _ _ (by simp [hg16, hbk16]) (hmr2 2 0 3 1 _ _ d2 d0 d3 d1 u20 u31) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf3]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb4 := hbuck 4 _ _ (by simp [hg16, hbk16]) (hmr2 0 2 1 3 _ _ d0 d2 d1 d3 u02 u13) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf4]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb5 := hbuck 5 _ _ (by simp [hg16, hbk16]) (hmr2 3 0 2 3 _ _ d3 d0 d2 d3 u30 u23) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf5]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb6 := hbuck 6 _ _ (by simp [hg16, hbk16]) (hmr2 0 1 1 2 _ _ d0 d1 d1 d2 u01 u12) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf6]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb7 := hbuck 7 _ _ (by simp [hg16, hbk16]) (hmr2 2 2 3 3 _ _ d2 d2 d3 d3 u22 u33) (fun k => by simp only [hg16, hbk16, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf7]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat8 (L := L) (f := laneSurv F W S q)
  · simp only [hg24, Nat.beq_refl, ite_true, ite_false, show Nat.beq 24 1 = false from rfl, show Nat.beq 24 3 = false from rfl, show Nat.beq 24 4 = false from rfl, show Nat.beq 24 8 = false from rfl, show Nat.beq 24 12 = false from rfl, show Nat.beq 24 16 = false from rfl, Bool.false_eq_true, show (bucketsOf 24).length = 8 from rfl]
    have hf0 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 1) = {0,8} := by decide
    have hf1 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 5) = {1,9} := by decide
    have hf2 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 7) = {2,10} := by decide
    have hf3 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 11) = {3,11} := by decide
    have hf4 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 13) = {4,12} := by decide
    have hf5 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 17) = {5,13} := by decide
    have hf6 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 19) = {6,14} := by decide
    have hf7 : (Finset.range 16).filter (fun r => val6 0 r % 24 = 23) = {7,15} := by decide
    have hb0 := hbuck 0 _ _ (by simp [hg24, hbk24]) (hmr2 0 0 0 2 _ _ d0 d0 d0 d2 u00 u02) (fun k => by simp only [hg24, hbk24, List.getD_cons_zero, hf_sc _ _ _ hf0]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb1 := hbuck 1 _ _ (by simp [hg24, hbk24]) (hmr2 1 0 1 2 _ _ d1 d0 d1 d2 u10 u12) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf1]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb2 := hbuck 2 _ _ (by simp [hg24, hbk24]) (hmr2 2 0 2 2 _ _ d2 d0 d2 d2 u20 u22) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf2]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb3 := hbuck 3 _ _ (by simp [hg24, hbk24]) (hmr2 3 0 3 2 _ _ d3 d0 d3 d2 u30 u32) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf3]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb4 := hbuck 4 _ _ (by simp [hg24, hbk24]) (hmr2 0 1 0 3 _ _ d0 d1 d0 d3 u01 u03) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf4]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb5 := hbuck 5 _ _ (by simp [hg24, hbk24]) (hmr2 1 1 1 3 _ _ d1 d1 d1 d3 u11 u13) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf5]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb6 := hbuck 6 _ _ (by simp [hg24, hbk24]) (hmr2 2 1 2 3 _ _ d2 d1 d2 d3 u21 u23) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf6]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    have hb7 := hbuck 7 _ _ (by simp [hg24, hbk24]) (hmr2 3 1 3 3 _ _ d3 d1 d3 d3 u31 u33) (fun k => by simp only [hg24, hbk24, List.getD_cons_succ, List.getD_cons_zero, hf_sc _ _ _ hf7]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceMod, Nat.reduceDiv])
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat8 (L := L) (f := laneSurv F W S q)
  · simp only [hg48, ite_false, show Nat.beq 48 1 = false from rfl, show Nat.beq 48 3 = false from rfl, show Nat.beq 48 4 = false from rfl, show Nat.beq 48 8 = false from rfl, show Nat.beq 48 12 = false from rfl, show Nat.beq 48 16 = false from rfl, show Nat.beq 48 24 = false from rfl, Bool.false_eq_true, show (bucketsOf 48).length = 16 from rfl]
    have hf48 : ∀ i < 16, (Finset.range 16).filter (fun r => val6 0 r % 48 = (bucketsOf 48).getD i 0) = {i} := by decide
    have hb48 : ∀ bi o s x, bi < 16 → o < 4 → s < 4 → 4 * s + o = bi → x % M = packW 16 L (subCount16 F W L o s) →
        modSh (Nat.mul 16 sh) M (Nat.shiftLeft x (Nat.mul 16 (shQGen q o s))) = packW 16 L (fun k => laneSurv F W S q (bi * L + k)) := by
      intro bi o s x hbi ho hs h4 hx
      refine hbuck bi _ _ (by simp [hg48, hbk48]; omega) (hmr1 o s x ho hs hx) (fun k => ?_)
      rw [hg48, hf48 bi hbi, Finset.sum_singleton, show bi % 4 = o by omega, show bi / 4 = s by omega]
    rw [hb48 0 0 0 _ (by decide) d0 d0 rfl u00, hb48 1 1 0 _ (by decide) d1 d0 rfl u10,
        hb48 2 2 0 _ (by decide) d2 d0 rfl u20, hb48 3 3 0 _ (by decide) d3 d0 rfl u30,
        hb48 4 0 1 _ (by decide) d0 d1 rfl u01, hb48 5 1 1 _ (by decide) d1 d1 rfl u11,
        hb48 6 2 1 _ (by decide) d2 d1 rfl u21, hb48 7 3 1 _ (by decide) d3 d1 rfl u31,
        hb48 8 0 2 _ (by decide) d0 d2 rfl u02, hb48 9 1 2 _ (by decide) d1 d2 rfl u12,
        hb48 10 2 2 _ (by decide) d2 d2 rfl u22, hb48 11 3 2 _ (by decide) d3 d2 rfl u32,
        hb48 12 0 3 _ (by decide) d0 d3 rfl u03, hb48 13 1 3 _ (by decide) d1 d3 rfl u13,
        hb48 14 2 3 _ (by decide) d2 d3 rfl u23, hb48 15 3 3 _ (by decide) d3 d3 rfl u33]
    simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using packW_concat16 (L := L) (f := laneSurv F W S q)

theorem u16Sub_stdU16 {F W P q S : ℕ} (hQ : QValidGen q P W) (hW1M : W ≤ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    U16Sub F W (lOf q) (stdU16 F W P) := by
  obtain ⟨_, hL0, _, _, hP0, h16L, hPle, hWP, hW2M, hW1M_or, _⟩ := hQ
  have hSe : S % 2 = 0 := by omega
  have hWP' : W ≤ 14 * P := by rwa [min_eq_left hW1M] at hWP
  have hs : ∀ off s, off < 4 → s < 4 →
      (((packW 4 (P / 4) (folded4 F W P off) >>> (4 * s)) &&& repK 14 15 16) % (2 ^ (16 * lOf q) - 1)) =
        packW 16 (lOf q) (subCount16 F W (lOf q) off s) := fun off s hoff hs' =>
    stage2_sub_eq_gen hL0 hP0 h16L hPle hWP'
      (fun k hk => subCount16_lt_65535_of_not_dvd5 hL0 hSe hoff hs' hk hW2M hW1M_or hF5) hoff hs'
  have h0 : ∀ off, off < 4 → (Nat.land (packW 4 (P / 4) (folded4 F W P off)) (repK 14 15 16)) % (2 ^ (16 * lOf q) - 1) =
      packW 16 (lOf q) (subCount16 F W (lOf q) off 0) := fun off hoff => by simpa using hs off 0 hoff (by decide)
  exact ⟨h0 0 (by decide), hs 0 1 (by decide) (by decide), hs 0 2 (by decide) (by decide), hs 0 3 (by decide) (by decide),
         h0 1 (by decide), hs 1 1 (by decide) (by decide), hs 1 2 (by decide) (by decide), hs 1 3 (by decide) (by decide),
         h0 2 (by decide), hs 2 1 (by decide) (by decide), hs 2 2 (by decide) (by decide), hs 2 3 (by decide) (by decide),
         h0 3 (by decide), hs 3 1 (by decide) (by decide), hs 3 2 (by decide) (by decide), hs 3 3 (by decide) (by decide)⟩

theorem u16Sub_2M {F0 F1 P q S : ℕ} (hF0 : F0 < 2 ^ 1048576)
    (hQ : QValidGen q P 2097152) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    U16Sub (F0 + (F1 <<< 1048576)) 2097152 (lOf q)
      (addRotU16Val (mkRot2M P) (stdU16 F0 1048576 P) (stdU16 F1 1048576 P)) := by
  obtain ⟨_, hL0, _, _, hP0, h16L, hPle, hWP, hW2M, hW1M_or, _⟩ := hQ
  have hSe : S % 2 = 0 := by omega
  have hWP' : 1048576 ≤ 14 * P := by rwa [show min 2097152 1048576 = 1048576 from rfl] at hWP
  have hs : ∀ off s, off < 4 → s < 4 →
      (((packW 4 (P / 4) (folded4 F0 1048576 P off) >>> (4 * s)) &&& repK 14 15 16) +
        rot16 (mkRot2M P) (((packW 4 (P / 4) (folded4 F1 1048576 P off) >>> (4 * s)) &&& repK 14 15 16))) % (2 ^ (16 * lOf q) - 1) =
        packW 16 (lOf q) (subCount16 (F0 + (F1 <<< 1048576)) 2097152 (lOf q) off s) := fun off s hoff hs' =>
    stage2_sub_eq_2M hF0 hL0 hP0 h16L hPle hWP'
      (fun k hk => subCount16_lt_65535_of_not_dvd5 hL0 hSe hoff hs' hk hW2M hW1M_or hF5) hoff hs'
  have h0 : ∀ off, off < 4 →
      (Nat.land (packW 4 (P / 4) (folded4 F0 1048576 P off)) (repK 14 15 16) +
        rot16 (mkRot2M P) (Nat.land (packW 4 (P / 4) (folded4 F1 1048576 P off)) (repK 14 15 16))) % (2 ^ (16 * lOf q) - 1) =
      packW 16 (lOf q) (subCount16 (F0 + (F1 <<< 1048576)) 2097152 (lOf q) off 0) := fun off hoff => by
    simpa using hs off 0 hoff (by decide)
  exact ⟨h0 0 (by decide), hs 0 1 (by decide) (by decide), hs 0 2 (by decide) (by decide), hs 0 3 (by decide) (by decide),
         h0 1 (by decide), hs 1 1 (by decide) (by decide), hs 1 2 (by decide) (by decide), hs 1 3 (by decide) (by decide),
         h0 2 (by decide), hs 2 1 (by decide) (by decide), hs 2 2 (by decide) (by decide), hs 2 3 (by decide) (by decide),
         h0 3 (by decide), hs 3 1 (by decide) (by decide), hs 3 2 (by decide) (by decide), hs 3 3 (by decide) (by decide)⟩

theorem stage2Fused_stdU16 {F W P q S : ℕ} (hQ : QValidGen q P W) (hW1M : W ≤ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    stage2Fused (mkQCtxF q id) S (stdU16 F W P) = packW 16 (qLanes q) (laneSurv F W S q) :=
  stage2Fused_of_sub hQ h16S hF5 (u16Sub_stdU16 hQ hW1M h16S hF5)

theorem stage2Fused_2M {F0 F1 P q S : ℕ} (hF0 : F0 < 2 ^ 1048576) (hQ : QValidGen q P 2097152) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    stage2Fused (mkQCtxF q id) S (addRotU16Val (mkRot2M P) (stdU16 F0 1048576 P) (stdU16 F1 1048576 P)) =
      packW 16 (qLanes q) (laneSurv (F0 + (F1 <<< 1048576)) 2097152 S q) :=
  stage2Fused_of_sub hQ h16S hF5 (u16Sub_2M hF0 hQ h16S hF5)

theorem u16Sub_modU16 {F W L M : ℕ} {u : U16} (hdvd : L ∣ M) (hu : U16Sub F W L u) :
    U16Sub F W L (modU16Val (2 ^ (16 * M) - 1) u) := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := hu
  have hm := fun x => mod_mersenne_dvd (x := x) (Nat.mul_dvd_mul_left 16 hdvd)
  unfold U16Sub modU16Val; dsimp only
  simp only [hm]; exact ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩

theorem stage2Fused_mod_stdU16 {F W P q M S : ℕ} (hQ : QValidGen q P W) (hW1M : W ≤ 1048576) (h16S : 16 ∣ S)
    (hdvd : lOf q ∣ M) (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    stage2Fused (mkQCtxF q id) S (modU16Val (2 ^ (16 * M) - 1) (stdU16 F W P)) = packW 16 (qLanes q) (laneSurv F W S q) :=
  stage2Fused_of_sub hQ h16S hF5 (u16Sub_modU16 hdvd (u16Sub_stdU16 hQ hW1M h16S hF5))

theorem stage2Fused_mod_2M {F0 F1 P q M S : ℕ} (hF0 : F0 < 2 ^ 1048576) (hQ : QValidGen q P 2097152) (h16S : 16 ∣ S)
    (hdvd : lOf q ∣ M) (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    stage2Fused (mkQCtxF q id) S (modU16Val (2 ^ (16 * M) - 1) (addRotU16Val (mkRot2M P) (stdU16 F0 1048576 P) (stdU16 F1 1048576 P))) =
      packW 16 (qLanes q) (laneSurv (F0 + (F1 <<< 1048576)) 2097152 S q) :=
  stage2Fused_of_sub hQ h16S hF5 (u16Sub_modU16 hdvd (u16Sub_2M hF0 hQ h16S hF5))

theorem packQListU_eq {F W P S : ℕ} (hW1M : W ≤ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    ∀ (qs : List ℕ) (off acc : ℕ),
      (∀ q ∈ qs, QValidGen q P W) →
      packQListU S (stdU16 F W P) (qs.map fun q => mkQCtxF q id) off acc =
        acc + (packW 16 (qListLanes qs) (qListSurv F W S qs) <<< off) := by
  intro qs; induction qs with
  | nil => intro off acc _; simp [packQListU, qListLanes, packW]
  | cons q rest ih =>
    intro off acc hqs
    simp only [List.map_cons, packQListU, forceNat_eq]
    have hq : QValidGen q P W := hqs q List.mem_cons_self
    have hrest : ∀ q' ∈ rest, QValidGen q' P W := fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')
    rw [stage2Fused_stdU16 hq hW1M h16S hF5]
    have hl : (mkQCtxF q id).lanes = qLanes q := by unfold mkQCtxF; simp [forceNat_eq]
    rw [hl]
    change packQListU S (stdU16 F W P) (rest.map fun q => mkQCtxF q id) (off + 16 * qLanes q)
        (acc + (packW 16 (qLanes q) (laneSurv F W S q) <<< off)) = _
    rw [ih _ _ hrest, packW_qList_cons, shiftLeft_add_distrib, shiftLeft_shiftLeft, Nat.add_comm (16 * qLanes q) off, Nat.add_assoc]

theorem packGrpFromV_eq {F W P S : ℕ} (hW1M : W ≤ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j)) (qs : List ℕ)
    (hqs : ∀ q ∈ qs, QValidGen q P W) :
    packGrpFromV (repK 14 15 16) S (qs.map fun q => mkQCtxF q id)
      (packW 4 (P / 4) (folded4 F W P 0)) (packW 4 (P / 4) (folded4 F W P 1))
      (packW 4 (P / 4) (folded4 F W P 2)) (packW 4 (P / 4) (folded4 F W P 3)) =
      packW 16 (qListLanes qs) (qListSurv F W S qs) := by
  unfold packGrpFromV; simp only [forceNat_eq]
  change packQListU S (stdU16 F W P) (qs.map fun q => mkQCtxF q id) 0 0 = _
  rw [packQListU_eq hW1M h16S hF5 qs 0 0 hqs, Nat.zero_add, Nat.shiftLeft_zero]


/-! ### `stdRoughCtx` projections for all 6 uniform 2M groups -/

private theorem ctx_ps : stdRoughCtx.ps = precomputeGroups blockLen grp562 := by rw [stdRoughCtx_eq]
private theorem ctx_mTab : stdRoughCtx.mTab = mantissaPacked := by rw [stdRoughCtx_eq]
private theorem ctx_maskAll : stdRoughCtx.maskAll = allBits blockLen := by rw [stdRoughCtx_eq]
private theorem ctx_m4 : stdRoughCtx.m4 = repK 18 1 4 := by rw [stdRoughCtx_eq]
private theorem ctx_m16 : stdRoughCtx.m16 = repK 14 15 16 := by rw [stdRoughCtx_eq]
private theorem ctx_rotA : stdRoughCtx.rotA = mkRot2M 100064 := by rw [stdRoughCtx_eq]
private theorem ctx_rotB : stdRoughCtx.rotB = mkRot2M 130784 := by rw [stdRoughCtx_eq]
private theorem ctx_rotC : stdRoughCtx.rotC = mkRot2M 82928  := by rw [stdRoughCtx_eq]
private theorem ctx_rotD : stdRoughCtx.rotD = mkRot2M 104912 := by rw [stdRoughCtx_eq]
private theorem ctx_rotE : stdRoughCtx.rotE = mkRot2M 138128 := by rw [stdRoughCtx_eq]
private theorem ctx_rotF : stdRoughCtx.rotF = mkRot2M 166448 := by rw [stdRoughCtx_eq]
private theorem ctx_m30 : stdRoughCtx.m30 = repK 8 (allBits 30) 128 := by rw [stdRoughCtx_eq]
private theorem ctx_m32_128 : stdRoughCtx.m32_128 = repK 7 0xffffffff 128 := by rw [stdRoughCtx_eq]
private theorem ctx_m64_128 : stdRoughCtx.m64_128 = repK 7 0xffffffffffffffff 128 := by rw [stdRoughCtx_eq]
private theorem ctx_m32_256 : stdRoughCtx.m32_256 = repK 8 0xffffffff 128 := by rw [stdRoughCtx_eq]
private theorem ctx_m64_256 : stdRoughCtx.m64_256 = repK 8 0xffffffffffffffff 128 := by rw [stdRoughCtx_eq]
private theorem ctx_sp16_128 : stdRoughCtx.sp16_128 = mkSpreadList 16 128 7 7 := by rw [stdRoughCtx_eq]
private theorem ctx_sp16_256 : stdRoughCtx.sp16_256 = mkSpreadList 16 128 8 8 := by rw [stdRoughCtx_eq]
private theorem ctx_sp32_128 : stdRoughCtx.sp32_128 = mkSpreadList 32 128 7 7 := by rw [stdRoughCtx_eq]
private theorem ctx_sp32_256 : stdRoughCtx.sp32_256 = mkSpreadList 32 128 8 8 := by rw [stdRoughCtx_eq]

private theorem cL128 {a b c : ℕ} (h : b = c) : Nat.land a (allBits (128 * b)) = Nat.land a (allBits (128 * c)) := h ▸ rfl
private theorem cA32 {b c : ℕ} (h : b = c) : allBits (32 * b) = allBits (32 * c) := h ▸ rfl
private theorem ctx_splA : stdRoughCtx.splA = grpSpline 0 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndA : stdRoughCtx.bndA = grpBandSc 0 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32A : stdRoughCtx.g32A = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 0)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63A : stdRoughCtx.g63A = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 0)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32A : stdRoughCtx.msk32A = allBits (32 * grpLen 0) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gA : stdRoughCtx.gA = ⟨100064, 2 ^ 100064 - 1, 2 ^ (2 * 100064) - 1, 2 ^ (4 * 100064) - 1, 2 ^ (8 * 100064) - 1, (grpQList 0).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_A : qListLanes (grpQList 0) = grpLen 0 := by decide
private theorem ctx_splB : stdRoughCtx.splB = grpSpline 1 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndB : stdRoughCtx.bndB = grpBandSc 1 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32B : stdRoughCtx.g32B = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 1)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63B : stdRoughCtx.g63B = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 1)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32B : stdRoughCtx.msk32B = allBits (32 * grpLen 1) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gB : stdRoughCtx.gB = ⟨130784, 2 ^ 130784 - 1, 2 ^ (2 * 130784) - 1, 2 ^ (4 * 130784) - 1, 2 ^ (8 * 130784) - 1, (grpQList 1).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_B : qListLanes (grpQList 1) = grpLen 1 := by decide
private theorem ctx_splC : stdRoughCtx.splC = grpSpline 2 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndC : stdRoughCtx.bndC = grpBandSc 2 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32C : stdRoughCtx.g32C = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 2)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63C : stdRoughCtx.g63C = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 2)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32C : stdRoughCtx.msk32C = allBits (32 * grpLen 2) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gC : stdRoughCtx.gC = ⟨82928, 2 ^ 82928 - 1, 2 ^ (2 * 82928) - 1, 2 ^ (4 * 82928) - 1, 2 ^ (8 * 82928) - 1, (grpQList 2).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_C : qListLanes (grpQList 2) = grpLen 2 := by decide
private theorem ctx_splD : stdRoughCtx.splD = grpSpline 3 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndD : stdRoughCtx.bndD = grpBandSc 3 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32D : stdRoughCtx.g32D = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 3)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63D : stdRoughCtx.g63D = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 3)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32D : stdRoughCtx.msk32D = allBits (32 * grpLen 3) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gD : stdRoughCtx.gD = ⟨104912, 2 ^ 104912 - 1, 2 ^ (2 * 104912) - 1, 2 ^ (4 * 104912) - 1, 2 ^ (8 * 104912) - 1, (grpQList 3).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_D : qListLanes (grpQList 3) = grpLen 3 := by decide
private theorem ctx_splE : stdRoughCtx.splE = grpSpline 4 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndE : stdRoughCtx.bndE = grpBandSc 4 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32E : stdRoughCtx.g32E = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 4)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63E : stdRoughCtx.g63E = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 4)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32E : stdRoughCtx.msk32E = allBits (32 * grpLen 4) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gE : stdRoughCtx.gE = ⟨138128, 2 ^ 138128 - 1, 2 ^ (2 * 138128) - 1, 2 ^ (4 * 138128) - 1, 2 ^ (8 * 138128) - 1, (grpQList 4).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_E : qListLanes (grpQList 4) = grpLen 4 := by decide
private theorem ctx_splF : stdRoughCtx.splF = grpSpline 5 := by rw [stdRoughCtx_eq]; rfl
private theorem ctx_bndF : stdRoughCtx.bndF = grpBandSc 5 := by rw [stdRoughCtx_eq]; dsimp only; unfold grpBandSc; simp only [Nat.reduceEqDiff, ite_false, ite_true]
private theorem ctx_g32F : stdRoughCtx.g32F = Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen 5)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_g63F : stdRoughCtx.g63F = Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen 5)) := by rw [stdRoughCtx_eq]; dsimp only; exact cL128 rfl
private theorem ctx_msk32F : stdRoughCtx.msk32F = allBits (32 * grpLen 5) := by rw [stdRoughCtx_eq]; dsimp only; exact cA32 rfl
private theorem ctx_gF : stdRoughCtx.gF = ⟨166448, 2 ^ 166448 - 1, 2 ^ (2 * 166448) - 1, 2 ^ (4 * 166448) - 1, 2 ^ (8 * 166448) - 1, (grpQList 5).map fun q => mkQCtxF q id⟩ := by rw [stdRoughCtx_eq]; rfl
private theorem qL_F : qListLanes (grpQList 5) = grpLen 5 := by decide

private theorem qvalid_pre_of {q P W : ℕ} (h65 : QValidGen q P 65536) (hqL : 2 ≤ qLanes q) (hW : W ≤ 65536) :
    QValidGen q P W := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, _⟩ := h65
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  have : min 65536 1048576 = 65536 := rfl
  rw [this] at h8; exact le_trans (min_le_left _ _) (le_trans hW h8)

private theorem qvalid_pre_A {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 0, QValidGen q 100064 W := by
  intro q hq; rw [show grpQList 0 = [53, 59] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW
private theorem qvalid_pre_B {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 1, QValidGen q 130784 W := by
  intro q hq; rw [show grpQList 1 = [61, 67] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW
private theorem qvalid_pre_C {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 2, QValidGen q 82928 W := by
  intro q hq; rw [show grpQList 2 = [71, 73] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW
private theorem qvalid_pre_D {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 3, QValidGen q 104912 W := by
  intro q hq; rw [show grpQList 3 = [79, 83] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW
private theorem qvalid_pre_E {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 4, QValidGen q 138128 W := by
  intro q hq; rw [show grpQList 4 = [89, 97] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW
private theorem qvalid_pre_F {W : ℕ} (hW : W ≤ 65536) : ∀ q ∈ grpQList 5, QValidGen q 166448 W := by
  intro q hq; rw [show grpQList 5 = [101, 103] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact qvalid_pre_of (by unfold QValidGen; decide) (by decide) hW

private theorem qvalid_post_A : ∀ q ∈ grpQList 0, QValidGen q 100064 2097152 := by
  intro q hq; rw [show grpQList 0 = [53, 59] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)
private theorem qvalid_post_B : ∀ q ∈ grpQList 1, QValidGen q 130784 2097152 := by
  intro q hq; rw [show grpQList 1 = [61, 67] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)
private theorem qvalid_post_C : ∀ q ∈ grpQList 2, QValidGen q 82928 2097152 := by
  intro q hq; rw [show grpQList 2 = [71, 73] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)
private theorem qvalid_post_D : ∀ q ∈ grpQList 3, QValidGen q 104912 2097152 := by
  intro q hq; rw [show grpQList 3 = [79, 83] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)
private theorem qvalid_post_E : ∀ q ∈ grpQList 4, QValidGen q 138128 2097152 := by
  intro q hq; rw [show grpQList 4 = [89, 97] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)
private theorem qvalid_post_F : ∀ q ∈ grpQList 5, QValidGen q 166448 2097152 := by
  intro q hq; rw [show grpQList 5 = [101, 103] from rfl] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> (unfold QValidGen; decide)

private theorem eval_fold1 {F W S P g d : ℕ} (hW1M : W ≤ 1048576) (h16S : 16 ∣ S) (hW4 : 4 ∣ W)
    (hF5 : ∀ i < W, F.testBit i = true → ¬ 5 ∣ val6 0 (S + i))
    (hP4 : 4 ∣ P) (hP0 : 0 < P) (hWP : W ≤ 2 * P)
    (hL : qListLanes (grpQList g) = grpLen g) (hLd : grpLen g ≤ 2 ^ d)
    (hqs : ∀ q ∈ grpQList g, QValidGen q P W) :
    spreadList (mkSpreadList 16 128 d d)
      (packGrp16Fold1 (repK 14 15 16) S
        ⟨P, 2 ^ P - 1, 2 ^ (2 * P) - 1, 2 ^ (4 * P) - 1, 2 ^ (8 * P) - 1,
          (grpQList g).map fun q => mkQCtxF q id⟩
        (packW 4 (W / 4) (streamF F W 0)) (packW 4 (W / 4) (streamF F W 1))
        (packW 4 (W / 4) (streamF F W 2)) (packW 4 (W / 4) (streamF F W 3))) =
    packW 128 (grpLen g) (fLane F W S g) := by
  unfold packGrp16Fold1; simp only [forceNat_eq]
  rw [fold1_eq hP4 hP0 (by decide) hW4 hWP, fold1_eq hP4 hP0 (by decide) hW4 hWP,
    fold1_eq hP4 hP0 (by decide) hW4 hWP, fold1_eq hP4 hP0 (by decide) hW4 hWP,
    packGrpFromV_eq hW1M h16S hF5 (grpQList g) hqs, qListSurv_packW_eq_fLane hL]
  exact spreadList_packW (by decide) (by decide) hLd (fun j hj => fLane_lt16_of_qvalid h16S hF5 hL hqs hj)

private theorem mkU16_gA {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gA.P stdRoughCtx.gA.m1 stdRoughCtx.gA.m2 stdRoughCtx.gA.m4 stdRoughCtx.gA.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 100064) := by
  rw [ctx_gA]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 100064) (by decide) (by decide) (by decide) (by decide) k
private theorem mkU16_gB {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gB.P stdRoughCtx.gB.m1 stdRoughCtx.gB.m2 stdRoughCtx.gB.m4 stdRoughCtx.gB.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 130784) := by
  rw [ctx_gB]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 130784) (by decide) (by decide) (by decide) (by decide) k
private theorem mkU16_gC {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gC.P stdRoughCtx.gC.m1 stdRoughCtx.gC.m2 stdRoughCtx.gC.m4 stdRoughCtx.gC.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 82928) := by
  rw [ctx_gC]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 82928) (by decide) (by decide) (by decide) (by decide) k
private theorem mkU16_gD {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gD.P stdRoughCtx.gD.m1 stdRoughCtx.gD.m2 stdRoughCtx.gD.m4 stdRoughCtx.gD.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 104912) := by
  rw [ctx_gD]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 104912) (by decide) (by decide) (by decide) (by decide) k
private theorem mkU16_gE {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gE.P stdRoughCtx.gE.m1 stdRoughCtx.gE.m2 stdRoughCtx.gE.m4 stdRoughCtx.gE.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 138128) := by
  rw [ctx_gE]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 138128) (by decide) (by decide) (by decide) (by decide) k
private theorem mkU16_gF {{α : Sort u}} {{F : ℕ}} (k : U16 → α) :
    mkU16Tree4 (repK 14 15 16) stdRoughCtx.gF.P stdRoughCtx.gF.m1 stdRoughCtx.gF.m2 stdRoughCtx.gF.m4 stdRoughCtx.gF.m8
      (packW 4 (1048576 / 4) (streamF F 1048576 0)) (packW 4 (1048576 / 4) (streamF F 1048576 1))
      (packW 4 (1048576 / 4) (streamF F 1048576 2)) (packW 4 (1048576 / 4) (streamF F 1048576 3)) k =
    k (stdU16 F 1048576 166448) := by
  rw [ctx_gF]; exact mkU16Tree4_eq (F := F) (W := 1048576) (P := 166448) (by decide) (by decide) (by decide) (by decide) k

private theorem packA_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 848 S stdRoughCtx.gA
      (addRotU16Val (mkRot2M 100064) (stdU16 F0 1048576 100064) (stdU16 F1 1048576 100064)) =
    packW 16 (grpLen 0) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 0) := by
  rw [ctx_gA, show grpQList 0 = [53, 59] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_A; rw [show grpQList 0 = [53, 59] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 53 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 59 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_A, show grpQList 0 = [53, 59] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 53 = 848 from rfl]
private theorem packB_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 976 S stdRoughCtx.gB
      (addRotU16Val (mkRot2M 130784) (stdU16 F0 1048576 130784) (stdU16 F1 1048576 130784)) =
    packW 16 (grpLen 1) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 1) := by
  rw [ctx_gB, show grpQList 1 = [61, 67] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_B; rw [show grpQList 1 = [61, 67] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 61 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 67 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_B, show grpQList 1 = [61, 67] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 61 = 976 from rfl]
private theorem packC_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 1136 S stdRoughCtx.gC
      (addRotU16Val (mkRot2M 82928) (stdU16 F0 1048576 82928) (stdU16 F1 1048576 82928)) =
    packW 16 (grpLen 2) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 2) := by
  rw [ctx_gC, show grpQList 2 = [71, 73] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_C; rw [show grpQList 2 = [71, 73] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 71 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 73 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_C, show grpQList 2 = [71, 73] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 71 = 1136 from rfl]
private theorem packD_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 1264 S stdRoughCtx.gD
      (addRotU16Val (mkRot2M 104912) (stdU16 F0 1048576 104912) (stdU16 F1 1048576 104912)) =
    packW 16 (grpLen 3) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 3) := by
  rw [ctx_gD, show grpQList 3 = [79, 83] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_D; rw [show grpQList 3 = [79, 83] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 79 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 83 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_D, show grpQList 3 = [79, 83] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 79 = 1264 from rfl]
private theorem packE_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 1424 S stdRoughCtx.gE
      (addRotU16Val (mkRot2M 138128) (stdU16 F0 1048576 138128) (stdU16 F1 1048576 138128)) =
    packW 16 (grpLen 4) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 4) := by
  rw [ctx_gE, show grpQList 4 = [89, 97] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_E; rw [show grpQList 4 = [89, 97] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 89 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 97 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_E, show grpQList 4 = [89, 97] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 89 = 1424 from rfl]
private theorem packF_2M_eq {{F0 F1 S : ℕ}} (hF0 : F0 < 2 ^ 1048576) (h16S : 16 ∣ S)
    (hF5 : ∀ j < 2097152, (F0 + (F1 <<< 1048576)).testBit j = true → ¬ 5 ∣ val6 0 (S + j)) :
    packPair_2M 1616 S stdRoughCtx.gF
      (addRotU16Val (mkRot2M 166448) (stdU16 F0 1048576 166448) (stdU16 F1 1048576 166448)) =
    packW 16 (grpLen 5) (fLane (F0 + (F1 <<< 1048576)) 2097152 S 5) := by
  rw [ctx_gF, show grpQList 5 = [101, 103] from rfl]
  unfold packPair_2M; simp only [List.map_cons, List.map_nil, forceNat_eq]
  have hq := qvalid_post_F; rw [show grpQList 5 = [101, 103] from rfl] at hq
  rw [stage2Fused_2M hF0 (hq 101 (by decide)) h16S hF5, stage2Fused_2M hF0 (hq 103 (by decide)) h16S hF5]
  rw [← qListSurv_packW_eq_fLane qL_F, show grpQList 5 = [101, 103] from rfl, packW_flat_zero _ _ _ _ _ (by decide)]
  dsimp only [packW_flat]; rw [show 16 * qLanes 101 = 1616 from rfl]

theorem countSubPre_sound (F S W : ℕ) (hW0 : 0 < W) (hW16 : 16 ∣ W) (hWle : W ≤ 65536)
    (h16S : 16 ∣ S) :
    ∀ k st, S + k * W ≤ nBlk * blockLen →
      (∀ j < k * W, F.testBit j = true ↔ cutoff < (val6 0 (S + j)).minFac) →
      State6At S st →
      State6At (S + k * W) (countSubPre stdRoughCtx F S W (allBits W) k st) := by
  intro k
  induction k generalizing F S with
  | zero => intro st _ _ hSt; simpa [countSubPre] using hSt
  | succ k ih =>
    intro st hSk hF hSt
    unfold countSubPre; simp only [forceNat_eq]
    have hW4 : 4 ∣ W := dvd_trans (by decide : 4 ∣ 16) hW16
    have hW1M : W ≤ 1048576 := by omega
    have hWe : W % 2 = 0 := by omega
    have hSe : S % 2 = 0 := by omega
    have hSW : S + W ≤ nBlk * blockLen := by nlinarith
    set subF := Nat.land F (allBits W)
    have hsubF_lt : subF < 2 ^ W := subF_lt
    have hsubF : ∀ j < W, subF.testBit j = true ↔ cutoff < (val6 0 (S + j)).minFac := fun j hj => by
      dsimp only [subF]
      change (F &&& allBits W).testBit j = true ↔ _
      rw [allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
      exact hF j (by nlinarith)
    have hF5 := not_dvd5_of_rough hsubF
    have hf0 : Nat.land subF stdRoughCtx.m4 = packW 4 (W / 4) (streamF subF W 0) := by
      rw [ctx_m4]; exact split4_eq (off := 0) (by omega) hW4 (by decide) hsubF_lt
    have hf1 : Nat.land (Nat.shiftRight subF 1) stdRoughCtx.m4 = packW 4 (W / 4) (streamF subF W 1) := by
      rw [ctx_m4]; exact split4_eq (off := 1) (by omega) hW4 (by decide) hsubF_lt
    have hf2 : Nat.land (Nat.shiftRight subF 2) stdRoughCtx.m4 = packW 4 (W / 4) (streamF subF W 2) := by
      rw [ctx_m4]; exact split4_eq (off := 2) (by omega) hW4 (by decide) hsubF_lt
    have hf3 : Nat.land (Nat.shiftRight subF 3) stdRoughCtx.m4 = packW 4 (W / 4) (streamF subF W 3) := by
      rw [ctx_m4]; exact split4_eq (off := 3) (by omega) hW4 (by decide) hsubF_lt
    rw [hf0, hf1, hf2, hf3]
    have htL_eq : tabLo3 stdRoughCtx.mTab S = tabLo S := by rw [ctx_mTab, tabLo3_eq (by clear * - hSW; unfold nBlk blockLen at hSW; omega)]
    have htH_eq : tabHi3 stdRoughCtx.mTab (Nat.add S W) = tabHi (S + W) := by
      rw [ctx_mTab]; change tabHi3 mantissaPacked (S + W) = tabHi (S + W)
      exact tabHi3_eq (by clear * - hSW; unfold nBlk blockLen at hSW; omega)
    rw [htL_eq, htH_eq]
    obtain ⟨hA, hB, hC, hD, hE, hF_s⟩ := hSt
    have hstep : ∀ g P, GrpState g S P →
        GrpState g (S + W) (P + mulWeight (packW 128 (grpLen g) (fLane subF W S g)) (tabLo S) (tabHi (S + W) - tabLo S)) := by
      intro g P hG'
      exact grpState_add hG' hW0 hSe hWe hSW hsubF (fun j _ => fLane_le subF W S g j) (fun c hc hg => fLane_eq_cls hc hg)
    rw [ctx_sp16_256, ctx_m16, ctx_gA, ctx_gB, ctx_gC, ctx_gD, ctx_gE, ctx_gF]
    rw [eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_A (by decide) (qvalid_pre_A hWle),
        eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_B (by decide) (qvalid_pre_B hWle),
        eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_C (by decide) (qvalid_pre_C hWle),
        eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_D (by decide) (qvalid_pre_D hWle),
        eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_E (by decide) (qvalid_pre_E hWle),
        eval_fold1 hW1M h16S hW4 hF5 (by decide) (by decide) (by omega) qL_F (by decide) (qvalid_pre_F hWle)]
    have hSt1 : State6At (S + W) _ :=
      state6At_mk (hstep 0 _ hA) (hstep 1 _ hB) (hstep 2 _ hC) (hstep 3 _ hD) (hstep 4 _ hE) (hstep 5 _ hF_s)
    have hF' : ∀ j < k * W, (Nat.shiftRight F W).testBit j = true ↔ cutoff < (val6 0 (S + W + j)).minFac := fun j hj => by
      change (F >>> W).testBit j = true ↔ _
      rw [Nat.testBit_shiftRight, show S + W + j = S + (W + j) by omega]
      exact hF (W + j) (by nlinarith)
    have h16SW : 16 ∣ (S + W) := Nat.dvd_add h16S hW16
    have hrec := ih (Nat.shiftRight F W) (S + W) h16SW _ (by nlinarith) hF' hSt1
    rwa [show S + W + k * W = S + (k + 1) * W by ring] at hrec

theorem stepBlockPre_sound {t : ℕ} {st : State6} (ht : t < unifStart) (hSt : State6At (t * blockLen) st) :
    State6At ((t + 1) * blockLen) (stepBlockPre stdRoughCtx t st) := by
  unfold stepBlockPre; simp only [forceNat_eq]
  have hW_props : 0 < widthPre t ∧ 16 ∣ widthPre t ∧ widthPre t ≤ 65536 ∧
      (blockLen / widthPre t) * widthPre t = blockLen := by
    unfold widthPre blockLen; by_cases ht0 : t = 0
    · subst ht0; decide
    · have hf : Nat.beq t 0 = false := by cases t with | zero => exact absurd rfl ht0 | succ _ => rfl
      rw [hf]; decide
  obtain ⟨hW0, hW16, hWle, hNW⟩ := hW_props
  rw [ctx_ps, ctx_maskAll]
  have hF : ∀ j < (blockLen / widthPre t) * widthPre t,
      (blockSurv (Nat.mul 524288 t) (precomputeGroups blockLen grp562) (allBits blockLen)).testBit j = true ↔
        cutoff < (val6 0 (blockLen * t + j)).minFac := fun j hj => by
    rw [hNW] at hj; rw [blockSurv_testBit hj, val6_base]
    have heq : j + 2 * Nat.mul 524288 t = blockLen * t + j := by unfold blockLen; change j + 2 * (524288 * t) = _; ring
    rw [heq]
  have h16S : 16 ∣ (blockLen * t) := dvd_mul_of_dvd_left (by unfold blockLen; decide) t
  have hSt' : State6At (blockLen * t) st := by rwa [Nat.mul_comm]
  have hres := countSubPre_sound _ (blockLen * t) (widthPre t) hW0 hW16 hWle h16S
    (blockLen / widthPre t) st (by rw [hNW]; unfold unifStart at ht; unfold nBlk blockLen; omega) hF hSt'
  rwa [hNW, show blockLen * t + blockLen = (t + 1) * blockLen by ring] at hres

private theorem stepBlock1MK_sound {t : ℕ}
    {k : U16 → U16 → U16 → U16 → U16 → U16 → Bool}
    (hok : stepBlock1MK stdRoughCtx t k = true) :
    ∃ F, F < 2 ^ blockLen ∧
      (∀ j < 1048576, F.testBit j = true ↔ cutoff < (val6 0 (t * blockLen + j)).minFac) ∧
      k (stdU16 F 1048576 100064) (stdU16 F 1048576 130784) (stdU16 F 1048576 82928)
        (stdU16 F 1048576 104912) (stdU16 F 1048576 138128) (stdU16 F 1048576 166448) = true := by
  unfold stepBlock1MK at hok; repeat rw [forceNat_eq] at hok
  rw [ctx_ps, ctx_maskAll] at hok
  set F := blockSurv (Nat.mul 524288 t) (precomputeGroups blockLen grp562) (allBits blockLen)
  have hF_lt : F < 2 ^ blockLen := by
    dsimp only [F]; unfold blockSurv; rw [forceNat_eq, allBits_eq]
    apply lt_pow_two_of_testBit_eq_false; intro i hi
    dsimp only
    change ((_ &&& (2 ^ blockLen - 1)) ^^^ (2 ^ blockLen - 1)).testBit i = false
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]; rfl
  have hF : ∀ j < blockLen, F.testBit j = true ↔ cutoff < (val6 0 (blockLen * t + j)).minFac := fun j hj => by
    dsimp only [F]; rw [blockSurv_testBit hj, val6_base]
    have heq : j + 2 * Nat.mul 524288 t = blockLen * t + j := by unfold blockLen; change j + 2 * (524288 * t) = _; ring
    rw [heq]
  have hf0 : Nat.land F stdRoughCtx.m4 = packW 4 (1048576 / 4) (streamF F 1048576 0) := by
    rw [ctx_m4]; exact split4_eq (off := 0) (by decide) (by decide) (by decide) hF_lt
  have hf1 : Nat.land (Nat.shiftRight F 1) stdRoughCtx.m4 = packW 4 (1048576 / 4) (streamF F 1048576 1) := by
    rw [ctx_m4]; exact split4_eq (off := 1) (by decide) (by decide) (by decide) hF_lt
  have hf2 : Nat.land (Nat.shiftRight F 2) stdRoughCtx.m4 = packW 4 (1048576 / 4) (streamF F 1048576 2) := by
    rw [ctx_m4]; exact split4_eq (off := 2) (by decide) (by decide) (by decide) hF_lt
  have hf3 : Nat.land (Nat.shiftRight F 3) stdRoughCtx.m4 = packW 4 (1048576 / 4) (streamF F 1048576 3) := by
    rw [ctx_m4]; exact split4_eq (off := 3) (by decide) (by decide) (by decide) hF_lt
  rw [hf0, hf1, hf2, hf3, ctx_m16, mkU16_gA, mkU16_gB, mkU16_gC, mkU16_gD, mkU16_gE, mkU16_gF] at hok
  exact ⟨F, hF_lt, fun j hj => by rw [Nat.mul_comm]; exact hF j hj, hok⟩

theorem roughRange_join {t0 t1 t2 : ℕ} (h1 : RoughRange t0 t1) (h2 : RoughRange t1 t2) :
    RoughRange t0 t2 := by
  intro c hc i hiF hiL hgt hle
  by_cases hmid : clsW c * i ≤ t1 * blockLen
  · exact h1 c hc i hiF hiL hgt hmid
  · exact h2 c hc i hiF hiL (Nat.lt_of_not_le hmid) hle

theorem roughRange_pre {t : ℕ} (ht : t < unifStart) : RoughRange t (t + 1) := by
  intro c hc i hiF _ _ hle
  obtain ⟨hWc, hFc, _⟩ := clsMeta_grp hc rfl
  have hglt : clsGrp c < 6 := clsGrp_lt6 hc
  have h1 : (t + 1) * blockLen < grpW (clsGrp c) * grpFirst (clsGrp c) := by
    have ht16 : t + 1 ≤ 16 := by unfold unifStart at ht; omega
    have h2 : 16 * blockLen < grpW (clsGrp c) * grpFirst (clsGrp c) :=
      (by decide : ∀ g < 6, 16 * blockLen < grpW g * grpFirst g) (clsGrp c) hglt
    exact lt_of_le_of_lt (Nat.mul_le_mul_right blockLen ht16) h2
  have h2 : grpW (clsGrp c) * grpFirst (clsGrp c) ≤ clsW c * i := by
    rw [hWc]; exact Nat.mul_le_mul_left _ (hFc ▸ hiF)
  exact absurd (le_trans h2 hle) (not_le.mpr h1)

theorem blockLoopPreGo_sound :
    ∀ n t st (check : State6 → Bool),
      t + n ≤ unifStart → State6At (t * blockLen) st →
      blockLoopPreGo stdRoughCtx n t st check = true →
      ∃ stEnd, StepOK t (t + n) stEnd ∧ check stEnd = true := by
  intro n
  induction n with
  | zero =>
    intro t st check _ hSt hok
    exact ⟨st, ⟨hSt, fun _ _ _ _ _ h1 h2 => by rw [Nat.add_zero] at h2; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩, hok⟩
  | succ n ih =>
    intro t st check hle hSt hok
    unfold blockLoopPreGo at hok; simp only [forceNat_eq] at hok
    have hSt1 := stepBlockPre_sound (by omega) hSt
    have hR1 := roughRange_pre (t := t) (by omega)
    obtain ⟨sEnd, hStep, hChk⟩ := ih (t + 1) _ check (by omega) hSt1 hok
    have htn : t + (n + 1) = t + 1 + n := by omega
    refine ⟨sEnd, ⟨htn ▸ hStep.1, ?_⟩, hChk⟩
    rw [htn]; exact roughRange_join hR1 hStep.2

theorem loopPre_step {n t t' : ℕ} {st st' : State6}
    (ht' : t + n = t') (hle : t' ≤ unifStart)
    (hSt : State6At (t * blockLen) st)
    (hok : blockLoopPre n t st (fun s => state6Eq s st') = true) :
    StepOK t t' st' := by
  unfold blockLoopPre at hok; rw [mkRoughCtx_eq] at hok
  obtain ⟨sEnd, hStep, hEq⟩ := blockLoopPreGo_sound n t st (fun s => state6Eq s st') (ht'.symm ▸ hle) hSt hok
  have hs := state6Eq_eq hEq; subst hs; subst ht'; exact hStep

set_option maxRecDepth 16384 in
theorem loop2K_sound :
    ∀ n2 k pA pB pC pD pE pF scA scB scC scD scE scF (check : State6 → Bool),
      2 * (k + n2) ≤ nBlk →
      State6At ((2 * k) * blockLen) ⟨pA, pB, pC, pD, pE, pF⟩ →
      SplCacheOK 0 scA → SplCacheOK 1 scB → SplCacheOK 2 scC →
      SplCacheOK 3 scD → SplCacheOK 4 scE → SplCacheOK 5 scF →
      loop2K stdRoughCtx n2 k pA pB pC pD pE pF scA scB scC scD scE scF check = true →
      ∃ stEnd, StepOK (2 * k) (2 * (k + n2)) stEnd ∧ check stEnd = true := by
  intro n2
  induction n2 with
  | zero =>
    intro k pA pB pC pD pE pF scA scB scC scD scE scF check _ hSt _ _ _ _ _ _ hok
    unfold loop2K at hok
    exact ⟨⟨pA, pB, pC, pD, pE, pF⟩,
      ⟨by simpa using hSt, fun _ _ _ _ _ h1 h2 => by rw [Nat.add_zero] at h2; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩, hok⟩
  | succ n2 ih =>
    intro k pA pB pC pD pE pF scA scB scC scD scE scF check hk hSt hscA hscB hscC hscD hscE hscF hok
    unfold loop2K at hok; repeat rw [forceNat_eq] at hok
    obtain ⟨hA, hB, hC, hD, hE, hF_s⟩ := hSt
    obtain ⟨F0, hF0_lt, hF0, hok⟩ := stepBlock1MK_sound hok
    obtain ⟨F1, _, hF1, hok⟩ := stepBlock1MK_sound hok
    have hS0_eq : 2097152 * k = (2 * k) * blockLen := by unfold blockLen; ring
    have hS2_eq : 2097152 * k + 2097152 = (2 * k + 2) * blockLen := by unfold blockLen; ring
    have hS2_le : 2097152 * k + 2097152 ≤ nBlk * blockLen := by rw [hS2_eq]; exact Nat.mul_le_mul_right blockLen (by omega)
    have h16S : 16 ∣ (2097152 * k) := dvd_mul_of_dvd_left (by decide) k
    have hSe : (2097152 * k) % 2 = 0 := by omega
    have hF0_lt' : F0 < 2 ^ 1048576 := by unfold blockLen at hF0_lt; exact hF0_lt
    set F2 := F0 + (F1 <<< 1048576)
    have hF2 : ∀ j < 2097152, F2.testBit j = true ↔ cutoff < (val6 0 (2097152 * k + j)).minFac := fun j hj => by
      dsimp only [F2]; rw [testBit_add_shl hF0_lt']
      by_cases hj1 : j < 1048576
      · simp only [hj1, ite_true]; rw [hS0_eq]; exact hF0 j hj1
      · simp only [hj1, ite_false]; rw [show 2097152 * k + j = (2 * k + 1) * blockLen + (j - 1048576) by unfold blockLen; omega]
        exact hF1 (j - 1048576) (by omega)
    have hF5_2 := not_dvd5_of_rough hF2
    repeat rw [forceNat_eq] at hok
    have htL0 : tabLo3 stdRoughCtx.mTab (Nat.mul 2097152 k) = tabLo (2097152 * k) := by
      rw [ctx_mTab]; change tabLo3 mantissaPacked (2097152 * k) = tabLo (2097152 * k)
      exact tabLo3_eq (by clear * - hS2_le; unfold nBlk blockLen at hS2_le; omega)
    have htH1 : tabHi3 stdRoughCtx.mTab (Nat.add (Nat.mul 2097152 k) 2097152) = tabHi (2097152 * k + 2097152) := by
      rw [ctx_mTab]; change tabHi3 mantissaPacked (2097152 * k + 2097152) = tabHi (2097152 * k + 2097152)
      exact tabHi3_eq (by clear * - hS2_le; unfold nBlk blockLen at hS2_le; omega)
    rw [htL0, htH1] at hok
    rw [ctx_rotA, ctx_rotB, ctx_rotC, ctx_rotD, ctx_rotE, ctx_rotF,
        addRotU16_eq, addRotU16_eq, addRotU16_eq, addRotU16_eq, addRotU16_eq, addRotU16_eq] at hok
    rw [show Nat.mul 2097152 k = 2097152 * k from rfl,
        packA_2M_eq hF0_lt' h16S hF5_2, packB_2M_eq hF0_lt' h16S hF5_2,
        packC_2M_eq hF0_lt' h16S hF5_2, packD_2M_eq hF0_lt' h16S hF5_2,
        packE_2M_eq hF0_lt' h16S hF5_2, packF_2M_eq hF0_lt' h16S hF5_2,
        ctx_sp16_128, ctx_sp16_256] at hok
    repeat rw [forceNat_eq] at hok
    have hsp2 : ∀ g d P, grpLen g ≤ 2 ^ d → qListLanes (grpQList g) = grpLen g →
        (∀ q ∈ grpQList g, QValidGen q P 2097152) →
        spreadList (mkSpreadList 16 128 d d) (packW 16 (grpLen g) (fLane F2 2097152 (2097152 * k) g)) =
          packW 128 (grpLen g) (fLane F2 2097152 (2097152 * k) g) := fun g d P hLd hL hqs =>
      spreadList_packW (by decide) (by decide) hLd (fun j hj => fLane_lt16_of_qvalid h16S hF5_2 hL hqs hj)
    rw [hsp2 0 7 _ (by decide) qL_A qvalid_post_A, hsp2 1 7 _ (by decide) qL_B qvalid_post_B,
        hsp2 2 8 _ (by decide) qL_C qvalid_post_C, hsp2 3 8 _ (by decide) qL_D qvalid_post_D,
        hsp2 4 8 _ (by decide) qL_E qvalid_post_E, hsp2 5 8 _ (by decide) qL_F qvalid_post_F] at hok
    have hadd2 : ∀ g P, GrpState g ((2 * k) * blockLen) P →
        GrpState g ((2 * k + 2) * blockLen)
          (Nat.add P (mulWeight (packW 128 (grpLen g) (fLane F2 2097152 (2097152 * k) g))
            (tabLo (2097152 * k)) (Nat.sub (tabHi (2097152 * k + 2097152)) (tabLo (2097152 * k))))) := by
      intro g P hG'
      rw [← hS0_eq] at hG'
      have h := grpState_add hG' (by decide : 0 < 2097152) hSe (by decide) hS2_le hF2
        (fun j _ => fLane_le F2 2097152 (2097152 * k) g j) (fun c hc hg => fLane_eq_cls hc hg)
      exact grpState_congr hS2_eq.symm h
    have hA' := hadd2 0 _ hA; have hB' := hadd2 1 _ hB; have hC' := hadd2 2 _ hC
    have hD' := hadd2 3 _ hD; have hE' := hadd2 4 _ hE; have hF' := hadd2 5 _ hF_s
    have hA_eq : grpW 0 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    have hB_eq : grpW 1 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    have hC_eq : grpW 2 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    have hD_eq : grpW 3 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    have hE_eq : grpW 4 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    have hF_eq : grpW 5 * (Nat.add k 1) = (2 * k + 2) * blockLen := by unfold grpW blockLen; change 2097152 * (k + 1) = _; ring
    rw [ctx_sp32_128, ctx_m30, ctx_m32_128, ctx_m64_128, ctx_splA, ctx_msk32A, ctx_g32A, ctx_g63A, ctx_bndA] at hok
    obtain ⟨scA1, hscA1, hRA, hok⟩ := checkGrpK_sound (g := 0) (d := 7) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hA_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hA_eq hA') hscA hok
    rw [ctx_splB, ctx_msk32B, ctx_g32B, ctx_g63B, ctx_bndB] at hok
    obtain ⟨scB1, hscB1, hRB, hok⟩ := checkGrpK_sound (g := 1) (d := 7) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hB_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hB_eq hB') hscB hok
    rw [ctx_sp32_256, ctx_m32_256, ctx_m64_256, ctx_splC, ctx_msk32C, ctx_g32C, ctx_g63C, ctx_bndC] at hok
    obtain ⟨scC1, hscC1, hRC, hok⟩ := checkGrpK_sound (g := 2) (d := 8) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hC_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hC_eq hC') hscC hok
    rw [ctx_splD, ctx_msk32D, ctx_g32D, ctx_g63D, ctx_bndD] at hok
    obtain ⟨scD1, hscD1, hRD, hok⟩ := checkGrpK_sound (g := 3) (d := 8) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hD_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hD_eq hD') hscD hok
    rw [ctx_splE, ctx_msk32E, ctx_g32E, ctx_g63E, ctx_bndE] at hok
    obtain ⟨scE1, hscE1, hRE, hok⟩ := checkGrpK_sound (g := 4) (d := 8) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hE_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hE_eq hE') hscE hok
    rw [ctx_splF, ctx_msk32F, ctx_g32F, ctx_g63F, ctx_bndF] at hok
    obtain ⟨scF1, hscF1, hRF, hok⟩ := checkGrpK_sound (g := 5) (d := 8) (sh := 7) (by decide) (by decide) (by decide) rfl (by rw [hF_eq]; exact Nat.mul_le_mul_right blockLen (by omega)) (grpState_congr hF_eq hF') hscF hok
    have h2k : 2 * k + 2 = 2 * (k + 1) := by ring
    have hSt1 : State6At ((2 * (k + 1)) * blockLen) _ :=
      h2k ▸ state6At_mk hA' hB' hC' hD' hE' hF'
    have hStep1_R : RoughRange (2 * k) (2 * (k + 1)) := by
      rw [← h2k]; intro c hc i hiF hiL hgt hle
      have hglt : clsGrp c < 6 := clsGrp_lt6 hc
      obtain ⟨hWc, hFc, hLc⟩ := clsMeta_grp hc rfl
      have hcases : clsGrp c = 0 ∨ clsGrp c = 1 ∨ clsGrp c = 2 ∨ clsGrp c = 3 ∨ clsGrp c = 4 ∨ clsGrp c = 5 := by omega
      rcases hcases with hg0 | hg1 | hg2 | hg3 | hg4 | hg5
      · rw [hWc, hg0, show grpW 0 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRA (by rw [hFc, hg0] at hiF; exact hiF) (by rw [hLc, hg0] at hiL; exact hiL) c hc hg0
      · rw [hWc, hg1, show grpW 1 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRB (by rw [hFc, hg1] at hiF; exact hiF) (by rw [hLc, hg1] at hiL; exact hiL) c hc hg1
      · rw [hWc, hg2, show grpW 2 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRC (by rw [hFc, hg2] at hiF; exact hiF) (by rw [hLc, hg2] at hiL; exact hiL) c hc hg2
      · rw [hWc, hg3, show grpW 3 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRD (by rw [hFc, hg3] at hiF; exact hiF) (by rw [hLc, hg3] at hiL; exact hiL) c hc hg3
      · rw [hWc, hg4, show grpW 4 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRE (by rw [hFc, hg4] at hiF; exact hiF) (by rw [hLc, hg4] at hiL; exact hiL) c hc hg4
      · rw [hWc, hg5, show grpW 5 = 2097152 from rfl] at hgt hle; unfold blockLen at hgt hle
        have : i = k + 1 := by omega
        subst this; exact hRF (by rw [hFc, hg5] at hiF; exact hiF) (by rw [hLc, hg5] at hiL; exact hiL) c hc hg5
    obtain ⟨sEnd, hStep2, hChk⟩ := ih (k + 1) _ _ _ _ _ _ _ _ _ _ _ _ check (by omega) hSt1 hscA1 hscB1 hscC1 hscD1 hscE1 hscF1 hok
    have htn : 2 * (k + (n2 + 1)) = 2 * (k + 1 + n2) := by ring
    refine ⟨sEnd, ⟨htn ▸ hStep2.1, ?_⟩, hChk⟩
    rw [htn]; exact roughRange_join hStep1_R hStep2.2

theorem loop2_step {n2 k t t' : ℕ} {st st' : State6}
    (ht : t = 2 * k) (ht' : t' = 2 * (k + n2)) (hle : t' ≤ nBlk)
    (hSt : State6At (t * blockLen) st)
    (hok : blockLoop2 n2 k st (fun s => state6Eq s st') = true) :
    StepOK t t' st' := by
  unfold blockLoop2 at hok; rw [mkRoughCtx_eq] at hok
  subst ht; subst ht'
  rcases st with ⟨pA, pB, pC, pD, pE, pF⟩
  obtain ⟨sEnd, hStep, hEq⟩ := loop2K_sound n2 k pA pB pC pD pE pF
    ⟨999999, 0, 0⟩ ⟨999999, 0, 0⟩ ⟨999999, 0, 0⟩ ⟨999999, 0, 0⟩ ⟨999999, 0, 0⟩ ⟨999999, 0, 0⟩
    (fun s => state6Eq s st') hle hSt
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hok
  have hs := state6Eq_eq hEq; subst hs; exact hStep

end TA31D

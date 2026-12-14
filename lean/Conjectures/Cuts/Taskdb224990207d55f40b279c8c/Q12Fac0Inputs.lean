import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12BlocksB

namespace Even4AP.Q12Fac0A
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.NodeMoments PrimePowerAP.AtomTuples PrimePowerAP.MomentWords PrimePowerAP.FastConvolution
open Even4AP.Q12Mesh Even4AP.Q12BlocksB

def N12 : ℕ := 17786016
def CELLS12 : ℕ := 650529
def M21 : ℕ := 2097152
def mask64 (M : ℕ) : ℕ := (1 <<< (64 * M)) - 1
def span12 (k : ℕ) : ℕ := Even4AP.nodeBin 12 CELLS12 + 1 - k * Even4AP.baseBin 12
def len12 (k : ℕ) : ℕ := if k ≤ 1 then N12 else span12 k
def cut0_12 (k : ℕ) (upper : Bool) : ℕ := Even4AP.startBin 12 + 1 - (k * Even4AP.baseBin 12 + NodeMoments.delta upper k)
def offset12 (k : ℕ) (upper : Bool) : ℕ := k * Even4AP.baseBin 12 + NodeMoments.beta upper k
def nC (k : ℕ) : ℕ := match k with | 1 => 9 | 2 => 12 | 3 => 10 | 4 => 8 | 5 => 6 | 6 => 4 | _ => 2
def chunkLen (k r : ℕ) : ℕ := min M21 (len12 k - r * M21)
noncomputable def bin12 (n : ℕ) : ℕ := logBin (Even4AP.rate 12) n - Even4AP.baseBin 12
noncomputable def h12 (c j : ℕ) : ℕ := hist12 (res12 c) (Even4AP.baseBin 12 + j)
noncomputable def hPoly (c : ℕ) : ℕ[X] := ∑ j ∈ range N12, C (h12 c j) * X ^ j

def cls12 (m : ℕ) : ℕ :=
  if Nat.mod m 12 = 1 then 0 else if Nat.mod m 12 = 5 then 1 else if Nat.mod m 12 = 7 then 2 else 3

def sign12 (p c : ℕ) : ℤ := if (p &&& c) = 0 ∨ (p &&& c) = 3 then 1 else -1

theorem coprime12_of_wheel {m : ℕ} (hm : m.Coprime LogShort.wheel) : m.Coprime 12 := by
  have h2 : m.Coprime 2 := hm.coprime_dvd_right (by decide : 2 ∣ LogShort.wheel)
  have h3 : m.Coprime 3 := hm.coprime_dvd_right (by decide : 3 ∣ LogShort.wheel)
  exact (h2.pow_right 2).mul_right h3

theorem res12_inj {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : res12 a = res12 b) : a = b :=
  (by decide : ∀ x < 4, ∀ y < 4, res12 x = res12 y → x = y) a ha b hb h

theorem cls12_ok {m : ℕ} (hm : m.Coprime LogShort.wheel) :
    cls12 m < 4 ∧ res12 (cls12 m) = Nat.mod m 12 := by
  have h12 : m.Coprime 12 := coprime12_of_wheel hm
  have hmod : (Nat.mod m 12).Coprime 12 := by
    have hg : Nat.gcd 12 m = Nat.gcd (Nat.mod m 12) 12 := Nat.gcd_rec 12 m
    rw [Nat.Coprime, ← hg, Nat.gcd_comm]; exact h12
  have hc : Nat.mod m 12 = 1 ∨ Nat.mod m 12 = 5 ∨ Nat.mod m 12 = 7 ∨ Nat.mod m 12 = 11 :=
    (by decide : ∀ r < 12, r.Coprime 12 → r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) (Nat.mod m 12) (Nat.mod_lt m (by decide)) hmod
  rcases hc with h | h | h | h <;> simp [cls12, res12, h]

theorem res12_mul (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    res12 (a ^^^ b) = Nat.mod (res12 a * res12 b) 12 := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> decide

theorem cls12_mul {m1 m2 : ℕ} (h1 : m1.Coprime LogShort.wheel) (h2 : m2.Coprime LogShort.wheel) :
    cls12 (m1 * m2) = cls12 m1 ^^^ cls12 m2 := by
  obtain ⟨ha, hra⟩ := cls12_ok h1
  obtain ⟨hb, hrb⟩ := cls12_ok h2
  obtain ⟨_, hrm⟩ := cls12_ok (h1.mul_left h2)
  have hmod : res12 (cls12 (m1 * m2)) = res12 (cls12 m1 ^^^ cls12 m2) := by
    rw [hrm, res12_mul _ _ ha hb, hra, hrb]; exact Nat.mul_mod m1 m2 12
  rcases (by omega : cls12 m1 = 0 ∨ cls12 m1 = 1 ∨ cls12 m1 = 2 ∨ cls12 m1 = 3) with _ | _ | _ | _ <;> exact res12_inj (cls12_ok (h1.mul_left h2)).1 ((by decide : ∀ x < 4, ∀ y < 4, (x ^^^ y) < 4) _ ha _ hb) hmod

theorem atom_bin12 (a : Atom HistTile.bound) :
    Even4AP.baseBin 12 ≤ logBin (Even4AP.rate 12) (AtomTuples.value a) ∧
    logBin (Even4AP.rate 12) (AtomTuples.value a) ≤ Even4AP.capBin 12 := by
  have h43 : 43 ≤ AtomTuples.value a := atom_lower a
  have hB : AtomTuples.value a ≤ HistTile.bound := Nat.lt_succ_iff.mp a.val.isLt
  have h1 := logBin_mono (Even4AP.rate 12) (by decide : 0 < 43) h43
  have h2 := logBin_mono (Even4AP.rate 12) (AtomTuples.value_pos a) hB
  rw [pin_constants12.1] at h1; rw [pin_constants12.2.1] at h2
  exact ⟨h1, h2⟩

theorem atom_bin12_lt (a : Atom HistTile.bound) : bin12 (AtomTuples.value a) < N12 := by
  have h := atom_bin12 a
  have hc : Even4AP.capBin 12 + 1 - Even4AP.baseBin 12 = N12 := by decide
  unfold bin12; omega

theorem hist12_fits (c : ℕ) (hc : c < 4) : Fits 8 N12 (h12 c) := fun j _ => by
  apply hist12_lt_256 (by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide) (Nat.le_add_right _ _)

theorem coeff_sum_range_C_X (N : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ range N, C (f j) * X ^ j).coeff i = if i < N then f i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i < N
  · rw [Finset.sum_ite_eq (range N) i f, if_pos (mem_range.mpr hi), if_pos hi]
  · rw [if_neg hi]; exact sum_eq_zero fun x hx => if_neg (by rw [mem_range] at hx; omega)

theorem coeff_sum_range_X_pow (N i : ℕ) :
    (∑ j ∈ range N, (X : ℕ[X]) ^ j).coeff i = if i < N then 1 else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases hi : i < N
  · rw [Finset.sum_ite_eq (range N) i (fun _ => 1), if_pos (mem_range.mpr hi), if_pos hi]
  · rw [if_neg hi]; exact sum_eq_zero fun x hx => if_neg (by rw [mem_range] at hx; omega)

theorem eval_one_le_of_coeff_le (N Cval : ℕ) (P : ℕ[X])
    (hd : ∀ t, N ≤ t → P.coeff t = 0) (hb : ∀ j < N, P.coeff j ≤ Cval) :
    P.eval 1 ≤ Cval * N := by
  rw [eval_eq_sum_range]
  calc ∑ j ∈ range (P.natDegree + 1), P.coeff j * 1 ^ j
      = ∑ j ∈ range (max (P.natDegree + 1) N), P.coeff j := by
        simp only [one_pow, mul_one]
        exact sum_subset (range_mono (le_max_left _ _)) fun j _ hj =>
          coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hj; omega)
    _ = ∑ j ∈ range N, P.coeff j := by
        symm; exact sum_subset (range_mono (le_max_right _ _)) fun j _ hj =>
          hd j (by rw [mem_range] at hj; omega)
    _ ≤ ∑ _j ∈ range N, Cval := sum_le_sum fun j hj => hb j (mem_range.mp hj)
    _ = N * Cval := by simp
    _ = Cval * N := by ring

noncomputable def atomPolyB (B c : ℕ) : ℕ[X] :=
  ∑ a : Atom B, if cls12 (AtomTuples.value a) = c then X ^ bin12 (AtomTuples.value a) else 0

noncomputable def convPolyB (B k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if Nat.mod (product t) 12 = res12 c then X ^ index bin12 t else 0

theorem atomPolyB_coeff (B c j : ℕ) (hc : c < 4)
    (hbin : ∀ a : Atom B, Even4AP.baseBin 12 ≤ logBin (Even4AP.rate 12) (AtomTuples.value a) ∧ bin12 (AtomTuples.value a) < N12) :
    (atomPolyB B c).coeff j = if j < N12 then count 12 B (logBin (Even4AP.rate 12)) 1 (res12 c) (Even4AP.baseBin 12 + j) else 0 := by
  rw [atomPolyB, finsetSum_coeff]
  by_cases hj : j < N12
  · rw [if_pos hj, count_tuples]
    trans ∑ a : Atom B, if bin12 (AtomTuples.value a) = j ∧ cls12 (AtomTuples.value a) = c then 1 else 0
    · apply sum_congr rfl; intro a _
      by_cases h1 : bin12 (AtomTuples.value a) = j <;> by_cases h2 : cls12 (AtomTuples.value a) = c
      · simp [h1, h2, coeff_X_pow]
      · simp [h1, h2]
      · simp [h1, h2, coeff_X_pow, Ne.symm h1]
      · simp [h1, h2]
    · apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Atom B)).symm
      intro a
      have ab := (hbin a).1
      have hb : index (logBin (Even4AP.rate 12)) ((Equiv.funUnique (Fin 1) (Atom B)).symm a) = Even4AP.baseBin 12 + bin12 (AtomTuples.value a) := by
        simp [Equiv.funUnique_symm_apply, index, bin12]; omega
      have hprod : product ((Equiv.funUnique (Fin 1) (Atom B)).symm a) = AtomTuples.value a := by
        simp [Equiv.funUnique_symm_apply, product]
      obtain ⟨ha_lt, hr⟩ := cls12_ok a.prop.2
      have hr' : res12 (cls12 (AtomTuples.value a)) = Nat.mod (AtomTuples.value a) 12 := hr
      have hmc : ((Nat.mod (AtomTuples.value a) 12 = Nat.mod (res12 c) 12) ↔ cls12 (AtomTuples.value a) = c) := by
        have hrc : Nat.mod (res12 c) 12 = res12 c := Nat.mod_eq_of_lt (by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide)
        rw [hrc, ← hr']
        constructor <;> intro h
        · exact res12_inj ha_lt hc h
        · rw [h]
      simp only [hb, hprod, Nat.add_left_cancel_iff, hmc]
  · rw [if_neg hj]; apply sum_eq_zero; intro a _
    have alt := (hbin a).2
    split_ifs with hc0 <;> simp [coeff_X_pow]; omega

theorem sum_atomPolyB_eval_one (B : ℕ) : (∑ c ∈ range 4, atomPolyB B c).eval 1 ≤ B + 1 := by
  rw [eval_finsetSum]
  have hsum : ∑ c ∈ range 4, (atomPolyB B c).eval 1 = ∑ _a : Atom B, 1 := by
    trans ∑ c ∈ range 4, ∑ a : Atom B, if cls12 (AtomTuples.value a) = c then 1 else 0
    · apply sum_congr rfl; intro c _
      rw [atomPolyB, eval_finsetSum]
      apply sum_congr rfl; intro a _
      split_ifs <;> simp
    · rw [Finset.sum_comm]; apply sum_congr rfl; intro a _
      rw [sum_ite_eq (range 4) (cls12 (AtomTuples.value a)) (fun _ => 1)]
      exact if_pos (mem_range.mpr (cls12_ok a.prop.2).1)
  rw [hsum, sum_const, card_univ, smul_eq_mul, mul_one]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

theorem convPolyB_coeff (B k c : ℕ) (hc : c < 4)
    (hbin : ∀ a : Atom B, Even4AP.baseBin 12 ≤ logBin (Even4AP.rate 12) (AtomTuples.value a)) (i : ℕ) :
    (convPolyB B k c).coeff i = count 12 B (logBin (Even4AP.rate 12)) k (res12 c) (k * Even4AP.baseBin 12 + i) := by
  rw [convPolyB, finsetSum_coeff, count_tuples]
  apply sum_congr rfl; intro t _
  have hsh : index (logBin (Even4AP.rate 12)) t = k * Even4AP.baseBin 12 + index bin12 t := by
    unfold index bin12
    have heq : ∑ x : Fin k, logBin (Even4AP.rate 12) (value (t x)) =
        ∑ x : Fin k, (Even4AP.baseBin 12 + (logBin (Even4AP.rate 12) (value (t x)) - Even4AP.baseBin 12)) :=
      sum_congr rfl fun x _ => (Nat.add_sub_cancel' (hbin (t x))).symm
    rw [heq, sum_add_distrib]; simp
  have hmod : Nat.mod (res12 c) 12 = res12 c := Nat.mod_eq_of_lt (by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide)
  simp only [hsh, hmod, Nat.add_left_cancel_iff]
  by_cases h1 : index bin12 t = i <;> by_cases h2 : Nat.mod (product t) 12 = res12 c <;> simp [h1, h2, coeff_X_pow, Ne.symm]

theorem count12_below_B (B k a i : ℕ)
    (hbin : ∀ x : Atom B, Even4AP.baseBin 12 ≤ logBin (Even4AP.rate 12) (AtomTuples.value x))
    (hi : i < k * Even4AP.baseBin 12) :
    count 12 B (logBin (Even4AP.rate 12)) k a i = 0 := by
  rw [count_tuples]; apply sum_eq_zero; intro t _
  have hge : k * Even4AP.baseBin 12 ≤ index (logBin (Even4AP.rate 12)) t := by
    unfold index
    calc k * Even4AP.baseBin 12 = ∑ _x : Fin k, Even4AP.baseBin 12 := by simp
      _ ≤ ∑ x : Fin k, logBin (Even4AP.rate 12) (value (t x)) := sum_le_sum fun x _ => hbin (t x)
  exact ite_eq_right (fun h => by omega)

theorem hPoly_eq (c : ℕ) (hc : c < 4) : hPoly c = atomPolyB HistTile.bound c := by
  apply Polynomial.ext; intro j
  rw [hPoly, coeff_sum_range_C_X, atomPolyB_coeff HistTile.bound c j hc (fun a => ⟨(atom_bin12 a).1, atom_bin12_lt a⟩)]
  by_cases hj : j < N12
  · simp only [hj, ite_true, h12, hist12]
  · simp only [hj, ite_false]

theorem hPoly_deg (c : ℕ) : ∀ i, N12 ≤ i → (hPoly c).coeff i = 0 := by
  intro i hi; rw [hPoly, coeff_sum_range_C_X, if_neg (by omega)]

theorem sum_hPoly_total : (hPoly 0 + hPoly 1 + hPoly 2 + hPoly 3).eval 1 ≤ HistTile.bound + 1 := by
  rw [hPoly_eq 0 (by decide), hPoly_eq 1 (by decide), hPoly_eq 2 (by decide), hPoly_eq 3 (by decide)]
  rw [show atomPolyB HistTile.bound 0 + atomPolyB HistTile.bound 1 + atomPolyB HistTile.bound 2 + atomPolyB HistTile.bound 3 = ∑ c ∈ range 4, atomPolyB HistTile.bound c by simp [Finset.sum_range_succ]]
  exact sum_atomPolyB_eval_one HistTile.bound

noncomputable def convPoly12 (k c : ℕ) : ℕ[X] := convPolyB HistTile.bound k c

theorem convPoly12_coeff (k c : ℕ) (hc : c < 4) (i : ℕ) :
    (convPoly12 k c).coeff i = count 12 HistTile.bound (logBin (Even4AP.rate 12)) k (res12 c) (k * Even4AP.baseBin 12 + i) :=
  convPolyB_coeff HistTile.bound k c hc (fun a => (atom_bin12 a).1) i

theorem count12_below {k a i : ℕ} (hi : i < k * Even4AP.baseBin 12) :
    count 12 HistTile.bound (logBin (Even4AP.rate 12)) k a i = 0 :=
  count12_below_B HistTile.bound k a i (fun x => (atom_bin12 x).1) hi

-- === Chunked M21 = 2^21 Polynomial Convolution Infrastructure ===
def trim (w n x : ℕ) : ℕ := x &&& ((1 <<< (w * n)) - 1)

theorem trim_packed {w L M : ℕ} (hL : L ≤ M) (f : ℕ → ℕ) (fit : Fits w L f) :
    trim w L (packed w M f) = packed w L f := by
  have hdec : M = L + (M - L) := (Nat.add_sub_cancel' hL).symm
  have hsp : packed w M f = packed w L f + packed w (M - L) (fun i => f (L + i)) * 2 ^ (w * L) := by
    have hs := Packing.split (2 ^ w) L (M - L) f
    rwa [← hdec, ← pow_mul, Nat.mul_comm (2 ^ (w * L))] at hs
  have hlt : packed w L f < 2 ^ (w * L) := packed_lt w L f fit
  rw [trim, hsp, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

def packChunksM (M W : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => strict (c + (packChunksM M W cs <<< (W * M))) id

def getChunkM (M W r x : ℕ) : ℕ :=
  (x >>> (W * M * r)) &&& ((1 <<< (W * M)) - 1)

theorem getChunkM_packChunksM (M W : ℕ) (cs : List ℕ) (hfit : ∀ c ∈ cs, c < 2 ^ (W * M)) (r : ℕ) (hr : r < cs.length) :
    getChunkM M W r (packChunksM M W cs) = cs.getD r 0 := by
  induction cs generalizing r with
  | nil => simp at hr
  | cons c cs ih =>
    have hc : c < 2 ^ (W * M) := hfit c (List.mem_cons.mpr (Or.inl rfl))
    have hcs : ∀ c' ∈ cs, c' < 2 ^ (W * M) := fun c' hc' => hfit c' (List.mem_cons.mpr (Or.inr hc'))
    cases r with
    | zero =>
      simp only [getChunkM, packChunksM, strict_eq, id_eq, Nat.mul_zero, Nat.shiftRight_zero,
        List.getD_cons_zero, Nat.shiftLeft_eq, Nat.one_mul]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    | succ r' =>
      simp only [getChunkM, packChunksM, strict_eq, id_eq, List.getD_cons_succ]
      have hshr : (c + (packChunksM M W cs <<< (W * M))) >>> (W * M * (r' + 1)) = packChunksM M W cs >>> (W * M * r') := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show W * M * (r' + 1) = W * M + W * M * r' by ring, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm _ (2 ^ (W * M)), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]
      rw [hshr]; exact ih hcs r' (Nat.lt_of_succ_lt_succ hr)

def collectChunksM (M W : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, acc => 1 + packChunksM M W acc.reverse
  | n + 1, r, acc =>
    strict (f r) fun v =>
    if v = 0 then 0 else collectChunksM M W f n (r + 1) ((v - 1) :: acc)

theorem collectChunksM_nz (M W : ℕ) (f : ℕ → ℕ) (n s : ℕ) (acc : List ℕ) :
    collectChunksM M W f n s acc ≠ 0 → ∀ r, s ≤ r → r < s + n → f r ≠ 0 := by
  induction n generalizing s acc with
  | zero => intro _ r h1 h2; omega
  | succ n ih =>
    intro hne r h1 h2
    simp only [collectChunksM, strict_eq] at hne
    split_ifs at hne with hz
    · exact absurd hne (by simp)
    · by_cases hrs : r = s
      · subst hrs; exact hz
      · exact ih (s + 1) ((f s - 1) :: acc) hne r (by omega) (by omega)

theorem collectChunksM_get (M W : ℕ) (f : ℕ → ℕ) (n s : ℕ) (acc : List ℕ)
    (hacc : ∀ c ∈ acc, c < 2 ^ (W * M)) (hf : ∀ r, s ≤ r → r < s + n → f r - 1 < 2 ^ (W * M)) :
    collectChunksM M W f n s acc ≠ 0 →
      ∀ m, m < acc.length + n → getChunkM M W m (collectChunksM M W f n s acc - 1) =
        if m < acc.length then acc.reverse.getD m 0 else f (s + (m - acc.length)) - 1 := by
  induction n generalizing s acc with
  | zero =>
    intro _ m hm
    rw [collectChunksM, Nat.add_sub_cancel_left, getChunkM_packChunksM M W acc.reverse (fun c hc => hacc c (List.mem_reverse.mp hc)) m (by simpa using hm)]
    rw [if_pos (by omega)]
  | succ n ih =>
    intro hne m hm
    simp only [collectChunksM, strict_eq] at hne ⊢
    split_ifs at hne with hzero
    · exact absurd hne (by simp)
    · rw [if_neg hzero]
      have hf1 : ∀ r, s + 1 ≤ r → r < s + 1 + n → f r - 1 < 2 ^ (W * M) := fun r h1 h2 => hf r (by omega) (by omega)
      have hacc1 : ∀ c ∈ (f s - 1) :: acc, c < 2 ^ (W * M) := fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'; exact hf s le_rfl (by omega); exact hacc c hc'
      have hg := ih (s + 1) ((f s - 1) :: acc) hacc1 hf1 hne m (by simp at hm ⊢; omega)
      rw [hg]
      by_cases hmL : m < acc.length
      · have hmL1 : m < ((f s - 1) :: acc).length := by simp; omega
        rw [if_pos hmL1, if_pos hmL, List.reverse_cons]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hmL : m < acc.reverse.length)]
      · by_cases hmEq : m = acc.length
        · subst hmEq; have hmL1 : acc.length < ((f s - 1) :: acc).length := by simp
          rw [if_pos hmL1, if_neg (lt_irrefl _), List.reverse_cons]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
          simp
        · have hmL1 : ¬ m < ((f s - 1) :: acc).length := by simp; omega
          rw [if_neg hmL1, if_neg hmL]; simp only [List.length_cons]
          congr 2; omega

theorem packed_eq_chunkM (M : ℕ) {w L : ℕ} (hL : L ≤ M) (f : ℕ → ℕ) :
    packed w L f = packed w M (fun j => if j < L then f j else 0) := by
  have hd : M = L + (M - L) := (Nat.add_sub_cancel' hL).symm
  have hs : packed w M (fun j => if j < L then f j else 0) =
      packed w L (fun j => if j < L then f j else 0) + packed w (M - L) (fun j => if L + j < L then f (L + j) else 0) * 2 ^ (w * L) := by
    have hs0 := Packing.split (2 ^ w) L (M - L) (fun j => if j < L then f j else 0)
    rw [← hd, ← pow_mul, Nat.mul_comm (2 ^ (w * L))] at hs0
    exact hs0
  rw [hs]
  have hA : packed w L (fun j => if j < L then f j else 0) = packed w L f := pack_congr _ _ fun j hj => if_pos hj
  have hB : packed w (M - L) (fun j => if L + j < L then f (L + j) else 0) = 0 := by
    unfold packed word; apply sum_eq_zero; intro j _; dsimp only; rw [if_neg (by omega), Nat.zero_mul]
  rw [hA, hB, Nat.zero_mul, Nat.add_zero]

def mulOnes64 (L x : ℕ) : ℕ := ((x <<< (64 * L)) - x) / ((1 <<< 64) - 1)

theorem ones64_mul (L : ℕ) : ones 64 L * (2 ^ 64 - 1) = 2 ^ (64 * L) - 1 := by
  rw [ones_eq 64 L (by decide)]
  induction L with
  | zero => simp [packed, word]
  | succ L ih =>
    rw [packed, word, sum_range_succ, Nat.add_mul, one_mul]
    change packed 64 L (fun _ => 1) * (2 ^ 64 - 1) + (2 ^ 64) ^ L * (2 ^ 64 - 1) = 2 ^ (64 * (L + 1)) - 1
    have h1 : 1 ≤ 2 ^ (64 * L) := Nat.one_le_two_pow
    have h2 : 1 ≤ (2 ^ 64 : ℕ) := by decide
    have hpow : 2 ^ (64 * L) ≤ 2 ^ (64 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ih, Nat.mul_sub, Nat.mul_one, ← pow_succ, ← pow_mul, show 64 * (L + 1) = 64 * L + 64 by ring] at *
    rw [← pow_mul]; omega

theorem mulOnes64_eq (L x : ℕ) : mulOnes64 L x = ones 64 L * x := by
  have hpos : 0 < 2 ^ 64 - 1 := by decide
  have hx : (x <<< (64 * L)) - x = (ones 64 L * x) * (2 ^ 64 - 1) := by
    rw [Nat.shiftLeft_eq]
    calc x * 2 ^ (64 * L) - x = x * (2 ^ (64 * L) - 1) := by rw [Nat.mul_sub, Nat.mul_one]
      _ = x * (ones 64 L * (2 ^ 64 - 1)) := by rw [ones64_mul]
      _ = (ones 64 L * x) * (2 ^ 64 - 1) := by ring
  rw [mulOnes64, show (1 <<< 64) - 1 = 2 ^ 64 - 1 by decide, hx, Nat.mul_div_cancel _ hpos]

theorem mul64_eq_of_polyM (M : ℕ) (PA PB : ℕ[X])
    (hAd : ∀ t, M ≤ t → PA.coeff t = 0) (hBd : ∀ t, M ≤ t → PB.coeff t = 0)
    (hPQ : ∀ t < 2 * M, (PA * PB).coeff t < 2 ^ 64) :
    ((packed 64 M PA.coeff * packed 64 M PB.coeff) &&& ((1 <<< (64 * M)) - 1) = packed 64 M (fun t => (PA * PB).coeff t)) ∧
    ((packed 64 M PA.coeff * packed 64 M PB.coeff) >>> (64 * M) = packed 64 M (fun t => (PA * PB).coeff (M + t))) := by
  have hmul : packed 64 M PA.coeff * packed 64 M PB.coeff = packed 64 (2 * M) (PA * PB).coeff := by
    unfold packed; rw [word_mul_eq_conv, show M + M = 2 * M by ring]
    apply pack_congr; intro t _
    have hA' : ∀ u, (if u < M then PA.coeff u else 0) = PA.coeff u := fun u =>
      if h : u < M then if_pos h else (if_neg h).trans (hAd u (by omega)).symm
    have hB' : ∀ u, (if u < M then PB.coeff u else 0) = PB.coeff u := fun u =>
      if h : u < M then if_pos h else (if_neg h).trans (hBd u (by omega)).symm
    rw [coeff_mul]
    apply sum_congr rfl; intro v _
    rw [hA', hB']
  have hsp : packed 64 (2 * M) (PA * PB).coeff =
      packed 64 M (fun t => (PA * PB).coeff t) + packed 64 M (fun t => (PA * PB).coeff (M + t)) * 2 ^ (64 * M) := by
    have hs := Packing.split (2 ^ 64) M M (PA * PB).coeff
    rwa [show M + M = 2 * M by ring, ← pow_mul, Nat.mul_comm (2 ^ (64 * M))] at hs
  have hlt : packed 64 M (fun t => (PA * PB).coeff t) < 2 ^ (64 * M) :=
    packed_lt 64 M _ (fun t ht => hPQ t (by omega))
  simp only [hmul, hsp, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add, and_self]

def forceListAcc {α : Type} : List ℕ → List ℕ → (List ℕ → α) → α
  | [], acc, k => k acc.reverse
  | x :: xs, acc, k => strict x fun v => forceListAcc xs (v :: acc) k

def forceList {α : Type} (xs : List ℕ) (k : List ℕ → α) : α := forceListAcc xs [] k

theorem forceListAcc_eq {α : Type} (xs acc : List ℕ) (k : List ℕ → α) :
    forceListAcc xs acc k = k (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [forceListAcc]
  | cons x xs ih => simp [forceListAcc, strict_eq, ih]

theorem forceList_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) : forceList xs k = k xs := by
  simp [forceList, forceListAcc_eq]

noncomputable def truncPolyChunkM (M : ℕ) (f : ℕ → ℕ) (r L : ℕ) : ℕ[X] :=
  ∑ j ∈ range L, C (f (r * M + j)) * X ^ j

theorem truncPolyChunkM_coeff (M : ℕ) (f : ℕ → ℕ) (r L t : ℕ) :
    (truncPolyChunkM M f r L).coeff t = if t < L then f (r * M + t) else 0 := by
  rw [truncPolyChunkM, coeff_sum_range_C_X]

theorem poly_eq_sum_chunksM (M : ℕ) (hM : 0 < M) (P : ℕ[X]) (n len : ℕ) (hlen : len ≤ n * M) (hdeg : ∀ t, len ≤ t → P.coeff t = 0) :
    P = ∑ r ∈ range n, X ^ (r * M) * truncPolyChunkM M P.coeff r (min M (len - r * M)) := by
  apply Polynomial.ext; intro t
  rw [finsetSum_coeff]
  by_cases ht : t < len
  · have hq : t / M < n := (Nat.div_lt_iff_lt_mul hM).mpr (lt_of_lt_of_le ht hlen)
    have hmod_lt : Nat.mod t M < min M (len - (t / M) * M) := by
      have h1 := Nat.mod_lt t hM
      have h2 : M * (t / M) + Nat.mod t M = t := Nat.div_add_mod t M
      rw [Nat.mul_comm] at h2
      exact lt_min h1 (by omega)
    have hterm (r : ℕ) : (X ^ (r * M) * truncPolyChunkM M P.coeff r (min M (len - r * M))).coeff t =
        if r = t / M then P.coeff t else 0 := by
      rw [coeff_X_pow_mul']
      by_cases hr : r = t / M
      · subst hr; have h2 : M * (t / M) + Nat.mod t M = t := Nat.div_add_mod t M; rw [Nat.mul_comm] at h2
        have hle_m : (t / M) * M ≤ t := by omega
        have hsub : t - (t / M) * M = Nat.mod t M := by omega
        rw [if_pos hle_m, truncPolyChunkM_coeff, hsub, if_pos hmod_lt, h2, if_pos rfl]
      · rw [if_neg hr]
        by_cases hrt : r * M ≤ t
        · rw [if_pos hrt, truncPolyChunkM_coeff]; split_ifs with hlt
          · exfalso; have hmin : t - r * M < M := lt_of_lt_of_le hlt (min_le_left _ _)
            have hlt_mul : t < (r + 1) * M := by rw [Nat.add_mul, one_mul]; omega
            have hdiv_lt : t / M < r + 1 := (Nat.div_lt_iff_lt_mul hM).mpr hlt_mul
            have hdiv_le : r ≤ t / M := (Nat.le_div_iff_mul_le hM).mpr hrt
            omega
          · rfl
        · rw [if_neg hrt]
    rw [sum_congr rfl fun r _ => hterm r, sum_ite_eq' (range n) (t / M) (fun _ => P.coeff t), if_pos (mem_range.mpr hq)]
  · rw [hdeg t (by omega)]; symm; apply sum_eq_zero; intro r _
    rw [coeff_X_pow_mul']
    split_ifs with hrt
    · rw [truncPolyChunkM_coeff]; split_ifs with hlt
      · exfalso; have : t - r * M < len - r * M := lt_of_lt_of_le hlt (min_le_right _ _); omega
      · rfl
    · rfl

theorem poly_mul_sum_chunksM (M : ℕ) (hM : 0 < M) (nA nB nOut lenA lenB : ℕ) (P Q : ℕ[X])
    (hlA : lenA ≤ nA * M) (hlB : lenB ≤ nB * M)
    (hdA : ∀ t, lenA ≤ t → P.coeff t = 0) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (m' : ℕ) (hm' : m' < nOut) (t : ℕ) (ht : t < M) :
    (∑ i ∈ range nA, ∑ j ∈ range nB, if i + j < nOut then
      (X ^ ((i + j) * M) * (truncPolyChunkM M P.coeff i (min M (lenA - i * M)) *
        truncPolyChunkM M Q.coeff j (min M (lenB - j * M)))).coeff (m' * M + t) else 0) =
    (P * Q).coeff (m' * M + t) := by
  have hP := poly_eq_sum_chunksM M hM P nA lenA hlA hdA
  have hQ := poly_eq_sum_chunksM M hM Q nB lenB hlB hdB
  conv_rhs => rw [hP, hQ, Finset.sum_mul_sum]; simp only [finsetSum_coeff]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have hmul : (X ^ (i * M) * truncPolyChunkM M P.coeff i (min M (lenA - i * M))) * (X ^ (j * M) * truncPolyChunkM M Q.coeff j (min M (lenB - j * M))) =
      X ^ ((i + j) * M) * (truncPolyChunkM M P.coeff i (min M (lenA - i * M)) * truncPolyChunkM M Q.coeff j (min M (lenB - j * M))) := by
    rw [show (i + j) * M = i * M + j * M by ring, pow_add]; ring
  rw [hmul]; split_ifs with hij
  · rfl
  · symm; rw [coeff_X_pow_mul', if_neg (by nlinarith)]

def addBucket (acc : List ℕ) (idx val : ℕ) : List ℕ :=
  if h : idx < acc.length then strict (acc[idx] + val) fun s => acc.set idx s else acc

theorem addBucket_len (acc : List ℕ) (idx val : ℕ) : (addBucket acc idx val).length = acc.length := by
  unfold addBucket; split_ifs with h <;> simp [strict_eq]

theorem addBucket_getD (acc : List ℕ) (idx val m : ℕ) (hm : m < acc.length) :
    (addBucket acc idx val).getD m 0 = acc.getD m 0 + if m = idx then val else 0 := by
  unfold addBucket
  by_cases hlt : idx < acc.length
  · rw [dif_pos hlt]
    simp only [strict_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hme : idx = m
    · subst hme; simp [hlt, hm, List.getElem?_eq_getElem hm]
    · have hne : m ≠ idx := fun h' => hme h'.symm
      simp [hme, hne]
  · rw [dif_neg hlt]
    by_cases hme : m = idx
    · subst hme; exact absurd hm hlt
    · simp [hme]

def stepPairM (M mask : ℕ) (mulFn : ℕ → ℕ → ℕ) (as bs : List ℕ) (acc : List ℕ) (e : ℕ × ℕ × Bool) : List ℕ :=
  let i := e.1; let j := e.2.1; let dbl := e.2.2
  strict (mulFn (as.getD i 0) (bs.getD j 0)) fun p =>
  strict (p &&& mask) fun lo =>
  strict (p >>> (64 * M)) fun hi =>
  if dbl then
    strict (lo + lo) fun l2 => strict (hi + hi) fun h2 =>
    addBucket (addBucket acc (i + j) l2) (i + j + 1) h2
  else
    addBucket (addBucket acc (i + j) lo) (i + j + 1) hi

def convPairs64M (M mask nOut : ℕ) (ps : List (ℕ × ℕ × Bool)) (mulFn : ℕ → ℕ → ℕ) (as bs : List ℕ) : List ℕ :=
  ps.foldl (stepPairM M mask mulFn as bs) (List.replicate nOut 0)

def foldPairs64M (M mask : ℕ) {α : Type} (mulFn : ℕ → ℕ → ℕ) (as bs : List ℕ) (k : List ℕ → α) :
    List (ℕ × ℕ × Bool) → List ℕ → α
  | [], acc => k acc
  | e :: ps, acc =>
    let i := e.1; let j := e.2.1; let dbl := e.2.2
    strict (mulFn (as.getD i 0) (bs.getD j 0)) fun p =>
    strict (p &&& mask) fun lo =>
    strict (p >>> (64 * M)) fun hi =>
    if dbl then
      strict (lo + lo) fun l2 => strict (hi + hi) fun h2 =>
      forceList (addBucket (addBucket acc (i + j) l2) (i + j + 1) h2) fun acc' =>
      foldPairs64M M mask mulFn as bs k ps acc'
    else
      forceList (addBucket (addBucket acc (i + j) lo) (i + j + 1) hi) fun acc' =>
      foldPairs64M M mask mulFn as bs k ps acc'

theorem foldPairs64M_eq (M mask : ℕ) {α : Type} (mulFn : ℕ → ℕ → ℕ) (as bs : List ℕ) (k : List ℕ → α)
    (ps : List (ℕ × ℕ × Bool)) (acc : List ℕ) :
    foldPairs64M M mask mulFn as bs k ps acc = k (ps.foldl (stepPairM M mask mulFn as bs) acc) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons e ps ih =>
    simp only [foldPairs64M, List.foldl_cons, stepPairM, strict_eq]
    split_ifs <;> rw [forceList_eq, ih]

def allPairs (nA nB nOut : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range nA).flatMap fun i => (List.range nB).filterMap fun j => if i + j < nOut then some (i, j, false) else none

def symPairs (nA nOut : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range nA).flatMap fun i => (List.range nA).filterMap fun j => if i ≤ j ∧ i + j < nOut then some (i, j, decide (i ≠ j)) else none

theorem foldl_stepPairM_getD (M mask : ℕ) (mulFn : ℕ → ℕ → ℕ) (as bs : List ℕ) (ps : List (ℕ × ℕ × Bool)) (acc : List ℕ) (m : ℕ) (hm : m < acc.length) :
    (ps.foldl (stepPairM M mask mulFn as bs) acc).getD m 0 =
      acc.getD m 0 + (ps.map fun e => (if e.2.2 then 2 else 1) * ((if m = e.1 + e.2.1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask) else 0) +
        (if m = e.1 + e.2.1 + 1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) >>> (64 * M)) else 0))).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons e ps ih =>
    have hlenS : (stepPairM M mask mulFn as bs acc e).length = acc.length := by
      simp only [stepPairM, strict_eq]; cases e.2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [addBucket_len, addBucket_len]
    rw [List.foldl_cons, ih _ (by rw [hlenS]; exact hm), List.map_cons, List.sum_cons]
    simp only [stepPairM, strict_eq]
    cases hd : e.2.2
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, one_mul]
      have h1 : (addBucket acc (e.1 + e.2.1) (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask)).length = acc.length := addBucket_len _ _ _
      rw [addBucket_getD _ _ _ m (by rw [h1]; exact hm), addBucket_getD acc _ _ m hm]; ring
    · rw [if_pos rfl, if_pos rfl]
      have h2 : (addBucket acc (e.1 + e.2.1) ((mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask) + (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask))).length = acc.length := addBucket_len _ _ _
      rw [addBucket_getD _ _ _ m (by rw [h2]; exact hm), addBucket_getD acc _ _ m hm]
      by_cases hA : m = e.1 + e.2.1
      · rw [if_pos hA, if_pos hA, if_neg (by omega : ¬ m = e.1 + e.2.1 + 1), if_neg (by omega : ¬ m = e.1 + e.2.1 + 1)]; ring
      · rw [if_neg hA, if_neg hA]
        by_cases hB : m = e.1 + e.2.1 + 1 <;> [rw [if_pos hB, if_pos hB]; rw [if_neg hB, if_neg hB]] <;> ring

theorem list_sum_packed (w n : ℕ) {α : Type} (xs : List α) (g : α → ℕ → ℕ) :
    (xs.map fun a => packed w n (g a)).sum = packed w n (fun t => (xs.map fun a => g a t).sum) := by
  induction xs with
  | nil => simp [packed, word]
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, pack_add]

theorem poly_chunk_mul_coeffM (M : ℕ) (PA PB : ℕ[X]) (hAd : ∀ t, M ≤ t → PA.coeff t = 0) (hBd : ∀ t, M ≤ t → PB.coeff t = 0)
    (i j m t : ℕ) (ht : t < M) :
    (X ^ ((i + j) * M) * (PA * PB)).coeff (m * M + t) =
      (if m = i + j then (PA * PB).coeff t else 0) + (if m = i + j + 1 then (PA * PB).coeff (M + t) else 0) := by
  rw [coeff_X_pow_mul']
  have hdegPQ : ∀ k, 2 * M ≤ k → (PA * PB).coeff k = 0 := fun k hk => by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PA.coeff x * PB.coeff y)]
    apply sum_eq_zero; intro u hu
    have hu' : u ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hu)
    by_cases h1 : M ≤ u
    · rw [hAd _ h1, Nat.zero_mul]
    · rw [hBd _ (by omega), Nat.mul_zero]
  by_cases h0 : m = i + j
  · rw [h0]; simp only [ite_true, show (i + j) * M + t - (i + j) * M = t by omega, show ¬ (i + j = i + j + 1) by omega, ite_false, Nat.add_zero, le_add_iff_nonneg_right, Nat.zero_le]
  · by_cases h1 : m = i + j + 1
    · rw [h1]; simp only [ite_false, ite_true, Nat.zero_add, show ¬ (i + j + 1 = i + j) by omega]
      rw [if_pos (by exact (Nat.mul_le_mul_right M (Nat.le_succ (i + j))).trans (Nat.le_add_right _ t)), show (i + j + 1) * M + t - (i + j) * M = M + t from by rw [Nat.add_mul, one_mul]; omega]
    · simp only [h0, h1, ite_false, Nat.add_zero]
      split_ifs with hlt
      · have hle_ij : i + j ≤ m := by
          by_contra hm_lt
          have hm1 : (m + 1) * M ≤ (i + j) * M := Nat.mul_le_mul_right M (by omega)
          rw [Nat.add_mul, one_mul] at hm1; omega
        have hge : i + j + 2 ≤ m := by omega
        have hmul : (i + j + 2) * M ≤ m * M := Nat.mul_le_mul_right M hge
        rw [Nat.add_mul] at hmul
        exact hdegPQ _ (by omega)
      · rfl

private theorem list_sum_flatMap {α : Type} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem allPairs_sum (nA nB nOut : ℕ) (g : ℕ → ℕ → ℕ) :
    ((allPairs nA nB nOut).map fun e => (if e.2.2 then 2 else 1) * g e.1 e.2.1).sum =
      ∑ i ∈ range nA, ∑ j ∈ range nB, if i + j < nOut then g i j else 0 := by
  unfold allPairs
  rw [List.map_flatMap, list_sum_flatMap]
  have hrange : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ x ∈ range n, f x := fun n f => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hrange]; apply sum_congr rfl; intro i _
  have hfmap (L : List ℕ) : ((L.filterMap fun j => if i + j < nOut then some (i, j, false) else none).map fun e => (if e.2.2 then 2 else 1) * g e.1 e.2.1).sum =
      (L.map fun j => if i + j < nOut then g i j else 0).sum := by
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.filterMap_cons]
      by_cases h : i + j < nOut
      · rw [if_pos h]; dsimp only; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, if_pos h, ih]; dsimp only; rw [if_neg Bool.false_ne_true, one_mul]
      · rw [if_neg h]; dsimp only; rw [List.map_cons, List.sum_cons, if_neg h, Nat.zero_add, ih]
  rw [hfmap, hrange]

theorem symPairs_sum (nA nOut : ℕ) (g : ℕ → ℕ → ℕ) (hsym : ∀ i j, g i j = g j i) :
    ((symPairs nA nOut).map fun e => (if e.2.2 then 2 else 1) * g e.1 e.2.1).sum =
      ∑ i ∈ range nA, ∑ j ∈ range nA, if i + j < nOut then g i j else 0 := by
  have hsymL : ((symPairs nA nOut).map fun e => (if e.2.2 then 2 else 1) * g e.1 e.2.1).sum =
      ∑ i ∈ range nA, ∑ j ∈ range nA, if i ≤ j ∧ i + j < nOut then (if i ≠ j then 2 else 1) * g i j else 0 := by
    unfold symPairs; rw [List.map_flatMap, list_sum_flatMap]
    have hrange : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ x ∈ range n, f x := fun n f => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [hrange]; apply sum_congr rfl; intro i _
    have hfmap (L : List ℕ) : ((L.filterMap fun j => if i ≤ j ∧ i + j < nOut then some (i, j, decide (i ≠ j)) else none).map fun e => (if e.2.2 then 2 else 1) * g e.1 e.2.1).sum =
        (L.map fun j => if i ≤ j ∧ i + j < nOut then (if i ≠ j then 2 else 1) * g i j else 0).sum := by
      induction L with
      | nil => simp
      | cons j L ih =>
        rw [List.filterMap_cons]
        by_cases h : i ≤ j ∧ i + j < nOut
        · rw [if_pos h]; dsimp only; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, if_pos h, ih]; dsimp only
          by_cases hne : i ≠ j
          · rw [if_pos hne, decide_eq_true hne, if_pos rfl]
          · rw [if_neg hne, decide_eq_false hne, if_neg Bool.false_ne_true]
        · rw [if_neg h]; dsimp only; rw [List.map_cons, List.sum_cons, if_neg h, Nat.zero_add, ih]
    rw [hfmap, hrange]
  rw [hsymL]
  have hsplit : ∀ i j : ℕ, (if i ≤ j ∧ i + j < nOut then (if i ≠ j then 2 else 1) * g i j else 0) =
      (if i = j ∧ i + j < nOut then g i j else 0) + (if i < j ∧ i + j < nOut then g i j else 0) + (if i < j ∧ i + j < nOut then g i j else 0) := by
    intro i j; by_cases h3 : i + j < nOut <;> rcases lt_trichotomy i j with hlt | heq | hgt
    · have h1 : i ≤ j := le_of_lt hlt; have h2 : ¬ i = j := ne_of_lt hlt
      simp [h1, h2, h3, hlt, two_mul]
    · subst heq; simp [h3]
    · have h1 : ¬ i ≤ j := not_le_of_gt hgt; have h2 : ¬ i = j := ne_of_gt hgt; have h4 : ¬ i < j := not_lt_of_gt hgt
      simp [h1, h2, h3, h4]
    · simp [h3]
    · simp [h3]
    · simp [h3]
  simp only [hsplit, sum_add_distrib]
  have hswap : (∑ i ∈ range nA, ∑ j ∈ range nA, if i < j ∧ i + j < nOut then g i j else 0) =
      ∑ i ∈ range nA, ∑ j ∈ range nA, if j < i ∧ i + j < nOut then g i j else 0 := by
    rw [Finset.sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [hsym j i, Nat.add_comm j i]
  conv_lhs => rhs; rw [hswap]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro i _; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro j _
  rcases lt_trichotomy i j with hlt | heq | hgt <;> by_cases h3 : i + j < nOut
  · have h2 : ¬ i = j := ne_of_lt hlt; have h4 : ¬ j < i := not_lt_of_gt hlt
    simp only [h2, h3, hlt, h4, false_and, ite_false, and_self, ite_true, Nat.zero_add, Nat.add_zero]
  · simp only [h3, and_false, ite_false]
  · subst heq; simp only [h3, and_self, ite_true, lt_irrefl, false_and, ite_false, Nat.add_zero]
  · simp only [h3, and_false, ite_false]
  · have h2 : ¬ i = j := ne_of_gt hgt; have h4 : ¬ i < j := not_lt_of_gt hgt
    simp only [h2, h3, h4, hgt, false_and, ite_false, and_self, ite_true, Nat.zero_add]
  · simp only [h3, and_false, ite_false]

theorem product_coeff_global_le (A B : ℕ[X]) {C : ℕ} (hA : ∀ j, A.coeff j ≤ C) : ∀ t, (A * B).coeff t ≤ C * B.eval 1 := by
  intro t; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => A.coeff x * B.coeff y)]
  calc ∑ j ∈ range (t + 1), A.coeff j * B.coeff (t - j)
      ≤ ∑ j ∈ range (t + 1), C * B.coeff (t - j) := sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hA j)
    _ = C * ∑ j ∈ range (t + 1), B.coeff (t - j) := (Finset.mul_sum ..).symm
    _ = C * ∑ j ∈ range (t + 1), B.coeff j := by
      congr 1; simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect B.coeff (t + 1)
    _ ≤ C * B.eval 1 := by
      apply Nat.mul_le_mul_left; rw [eval_eq_sum_range]
      by_cases ht : t + 1 ≤ B.natDegree + 1
      · exact (sum_le_sum_of_subset (range_mono ht)).trans_eq (sum_congr rfl fun j _ => by simp)
      · rw [show range (t + 1) = range (B.natDegree + 1) ∪ (range (t + 1) \ range (B.natDegree + 1)) from (Finset.union_sdiff_of_subset (range_mono (by omega))).symm]
        rw [sum_union Finset.sdiff_disjoint.symm]
        have hz : ∑ j ∈ range (t + 1) \ range (B.natDegree + 1), B.coeff j = 0 := sum_eq_zero fun j hj => by
          rw [Finset.mem_sdiff, mem_range, mem_range] at hj; exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hz, Nat.add_zero]; exact le_of_eq (sum_congr rfl fun j _ => by simp)

theorem convPairs64M_eq (M mask : ℕ) (hmask : mask = mask64 M)
    (nA nB nOut lenA lenB : ℕ) (P Q : ℕ[X])
    (hlA : lenA ≤ nA * M) (hlB : lenB ≤ nB * M)
    (hdA : ∀ t, lenA ≤ t → P.coeff t = 0) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (hPQ : ∀ t, (P * Q).coeff t < 2 ^ 64)
    (as bs : List ℕ)
    (has : ∀ i < nA, as.getD i 0 = packed 64 M (truncPolyChunkM M P.coeff i (min M (lenA - i * M))).coeff)
    (hbs : ∀ j < nB, bs.getD j 0 = packed 64 M (truncPolyChunkM M Q.coeff j (min M (lenB - j * M))).coeff)
    (ps : List (ℕ × ℕ × Bool))
    (hps : ∀ e ∈ ps, e.1 < nA ∧ e.2.1 < nB)
    (hsum_ps : ∀ m < nOut, ∀ t < M, (ps.map fun e => (if e.2.2 then 2 else 1) *
      (X ^ ((e.1 + e.2.1) * M) * (truncPolyChunkM M P.coeff e.1 (min M (lenA - e.1 * M)) *
        truncPolyChunkM M Q.coeff e.2.1 (min M (lenB - e.2.1 * M)))).coeff (m * M + t)).sum =
      (P * Q).coeff (m * M + t))
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M mask nOut ps Nat.mul as bs).getD m 0 = packed 64 M (fun t => (P * Q).coeff (m * M + t)) := by
  let PA := fun i => truncPolyChunkM M P.coeff i (min M (lenA - i * M))
  let PB := fun j => truncPolyChunkM M Q.coeff j (min M (lenB - j * M))
  have hAd (i t : ℕ) (ht : M ≤ t) : (PA i).coeff t = 0 := by rw [truncPolyChunkM_coeff, if_neg (by omega)]
  have hBd (j t : ℕ) (ht : M ≤ t) : (PB j).coeff t = 0 := by rw [truncPolyChunkM_coeff, if_neg (by omega)]
  have hleP (i k : ℕ) : (PA i).coeff k ≤ P.coeff (i * M + k) := by rw [truncPolyChunkM_coeff]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have hleQ (j k : ℕ) : (PB j).coeff k ≤ Q.coeff (j * M + k) := by rw [truncPolyChunkM_coeff]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have hPQ_pair (i j k : ℕ) : (PA i * PB j).coeff k < 2 ^ 64 := by
    have hle : (PA i * PB j).coeff k ≤ (P * Q).coeff ((i + j) * M + k) := by
      rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (PA i).coeff x * (PB j).coeff y), Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P.coeff x * Q.coeff y)]
      have hle_sum : ∑ u ∈ range (k + 1), (PA i).coeff u * (PB j).coeff (k - u) ≤ ∑ u ∈ range (k + 1), P.coeff (i * M + u) * Q.coeff (j * M + (k - u)) :=
        sum_le_sum fun u _ => Nat.mul_le_mul (hleP i u) (hleQ j (k - u))
      let emb : ℕ ↪ ℕ := ⟨fun u => i * M + u, fun _ _ h => Nat.add_left_cancel h⟩
      have hemb (u : ℕ) : emb u = i * M + u := rfl
      have hshift : ∑ u ∈ range (k + 1), P.coeff (i * M + u) * Q.coeff (j * M + (k - u)) =
          ∑ v ∈ (range (k + 1)).map emb, P.coeff v * Q.coeff ((i + j) * M + k - v) := by
        rw [Finset.sum_map]; apply sum_congr rfl; intro u hu; rw [hemb u]
        have hu' : u ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hu)
        congr 2; rw [Nat.add_mul]; omega
      have hsub : ∑ v ∈ (range (k + 1)).map emb, P.coeff v * Q.coeff ((i + j) * M + k - v) ≤
          ∑ v ∈ range ((i + j) * M + k + 1), P.coeff v * Q.coeff ((i + j) * M + k - v) := by
        apply sum_le_sum_of_subset; intro v hv; rw [Finset.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv; rw [hemb u]; rw [mem_range] at hu ⊢; rw [Nat.add_mul]; omega
      exact hle_sum.trans (hshift.trans_le hsub)
    exact lt_of_le_of_lt hle (hPQ _)
  rw [convPairs64M, foldl_stepPairM_getD M mask Nat.mul as bs ps (List.replicate nOut 0) m (by simp; exact hm)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hm, ite_true, Option.getD_some, Nat.zero_add]
  have hmap : ps.map (fun e => (if e.2.2 then 2 else 1) * ((if m = e.1 + e.2.1 then (Nat.mul (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask) else 0) +
      (if m = e.1 + e.2.1 + 1 then (Nat.mul (as.getD e.1 0) (bs.getD e.2.1 0) >>> (64 * M)) else 0))) =
      ps.map (fun e => packed 64 M (fun t => (if e.2.2 then 2 else 1) * ((X ^ ((e.1 + e.2.1) * M) * (PA e.1 * PB e.2.1)).coeff (m * M + t)))) := by
    apply List.map_congr_left; intro e he
    obtain ⟨he1, he2⟩ := hps e he
    have hcm := mul64_eq_of_polyM M (PA e.1) (PB e.2.1) (hAd e.1) (hBd e.2.1) (fun t _ => hPQ_pair e.1 e.2.1 t)
    have hmask' : mask = (1 <<< (64 * M)) - 1 := hmask.trans rfl
    rw [← hmask'] at hcm
    rw [← has e.1 he1, ← hbs e.2.1 he2] at hcm
    change (Nat.mul (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask = _) ∧ (Nat.mul (as.getD e.1 0) (bs.getD e.2.1 0) >>> (64 * M) = _) at hcm
    rw [hcm.1, hcm.2]
    have hsplit : (if m = e.1 + e.2.1 then packed 64 M (fun t => (PA e.1 * PB e.2.1).coeff t) else 0) +
        (if m = e.1 + e.2.1 + 1 then packed 64 M (fun t => (PA e.1 * PB e.2.1).coeff (M + t)) else 0) =
        packed 64 M (fun t => (if m = e.1 + e.2.1 then (PA e.1 * PB e.2.1).coeff t else 0) + (if m = e.1 + e.2.1 + 1 then (PA e.1 * PB e.2.1).coeff (M + t) else 0)) := by
      by_cases c1 : m = e.1 + e.2.1 <;> by_cases c2 : m = e.1 + e.2.1 + 1 <;> simp [c1, c2, packed, word]
    rw [hsplit, scale_pack]; apply pack_congr; intro t ht
    rw [poly_chunk_mul_coeffM M (PA e.1) (PB e.2.1) (hAd e.1) (hBd e.2.1) e.1 e.2.1 m t ht]
  trans (ps.map fun e => packed 64 M (fun t => (if e.2.2 then 2 else 1) * ((X ^ ((e.1 + e.2.1) * M) * (PA e.1 * PB e.2.1)).coeff (m * M + t)))).sum
  · exact congrArg List.sum hmap
  rw [list_sum_packed 64 M ps _]
  apply pack_congr; intro t ht; exact hsum_ps m hm t ht

theorem allPairs_conv_eq (nA nB nOut lenA lenB : ℕ) (P Q : ℕ[X])
    (hlA : lenA ≤ nA * M21) (hlB : lenB ≤ nB * M21)
    (hdA : ∀ t, lenA ≤ t → P.coeff t = 0) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (hPQ : ∀ t, (P * Q).coeff t < 2 ^ 64)
    (as bs : List ℕ)
    (has : ∀ i < nA, as.getD i 0 = packed 64 M21 (truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21))).coeff)
    (hbs : ∀ j < nB, bs.getD j 0 = packed 64 M21 (truncPolyChunkM M21 Q.coeff j (min M21 (lenB - j * M21))).coeff)
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M21 (mask64 M21) nOut (allPairs nA nB nOut) Nat.mul as bs).getD m 0 =
      packed 64 M21 (fun t => (P * Q).coeff (m * M21 + t)) := by
  refine convPairs64M_eq M21 (mask64 M21) rfl nA nB nOut lenA lenB P Q hlA hlB hdA hdB hPQ as bs has hbs (allPairs nA nB nOut) ?_ ?_ m hm
  · intro e he; unfold allPairs at he; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    obtain ⟨i, hi, j, hj, hij⟩ := he; split_ifs at hij; cases hij; exact ⟨hi, hj⟩
  · intro m' hm' t ht
    exact (allPairs_sum nA nB nOut (fun i j => (X ^ ((i + j) * M21) * (truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21)) * truncPolyChunkM M21 Q.coeff j (min M21 (lenB - j * M21)))).coeff (m' * M21 + t))).trans
      (poly_mul_sum_chunksM M21 (by decide) nA nB nOut lenA lenB P Q hlA hlB hdA hdB m' hm' t ht)

theorem symPairs_conv_eq (nA nOut lenA : ℕ) (P : ℕ[X])
    (hlA : lenA ≤ nA * M21) (hdA : ∀ t, lenA ≤ t → P.coeff t = 0) (hPP : ∀ t, (P * P).coeff t < 2 ^ 64)
    (as : List ℕ) (has : ∀ i < nA, as.getD i 0 = packed 64 M21 (truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21))).coeff)
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M21 (mask64 M21) nOut (symPairs nA nOut) Nat.mul as as).getD m 0 =
      packed 64 M21 (fun t => (P * P).coeff (m * M21 + t)) := by
  refine convPairs64M_eq M21 (mask64 M21) rfl nA nA nOut lenA lenA P P hlA hlA hdA hdA hPP as as has has (symPairs nA nOut) ?_ ?_ m hm
  · intro e he; unfold symPairs at he; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    obtain ⟨i, hi, j, hj, hij⟩ := he; split_ifs at hij; cases hij; exact ⟨hi, hj⟩
  · intro m' hm' t ht
    have hsym : ∀ i j, (X ^ ((i + j) * M21) * (truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21)) * truncPolyChunkM M21 P.coeff j (min M21 (lenA - j * M21)))).coeff (m' * M21 + t) =
        (X ^ ((j + i) * M21) * (truncPolyChunkM M21 P.coeff j (min M21 (lenA - j * M21)) * truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21)))).coeff (m' * M21 + t) := by
      intro i j; exact congrArg (fun p : ℕ[X] => p.coeff (m' * M21 + t)) (by rw [Nat.add_comm i j]; exact congrArg (X ^ ((j + i) * M21) * ·) (mul_comm _ _))
    exact (symPairs_sum nA nOut (fun i j => (X ^ ((i + j) * M21) * (truncPolyChunkM M21 P.coeff i (min M21 (lenA - i * M21)) * truncPolyChunkM M21 P.coeff j (min M21 (lenA - j * M21)))).coeff (m' * M21 + t)) hsym).trans
      (poly_mul_sum_chunksM M21 (by decide) nA nA nOut lenA lenA P P hlA hlA hdA hdA m' hm' t ht)

theorem allPairs_conv_eqM (M mask : ℕ) (hM : 0 < M) (hmask : mask = mask64 M) (nA nB nOut lenA lenB : ℕ) (P Q : ℕ[X])
    (hlA : lenA ≤ nA * M) (hlB : lenB ≤ nB * M)
    (hdA : ∀ t, lenA ≤ t → P.coeff t = 0) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (hPQ : ∀ t, (P * Q).coeff t < 2 ^ 64)
    (as bs : List ℕ)
    (has : ∀ i < nA, as.getD i 0 = packed 64 M (truncPolyChunkM M P.coeff i (min M (lenA - i * M))).coeff)
    (hbs : ∀ j < nB, bs.getD j 0 = packed 64 M (truncPolyChunkM M Q.coeff j (min M (lenB - j * M))).coeff)
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M mask nOut (allPairs nA nB nOut) Nat.mul as bs).getD m 0 =
      packed 64 M (fun t => (P * Q).coeff (m * M + t)) := by
  refine convPairs64M_eq M mask hmask nA nB nOut lenA lenB P Q hlA hlB hdA hdB hPQ as bs has hbs (allPairs nA nB nOut) ?_ ?_ m hm
  · intro e he; unfold allPairs at he; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    obtain ⟨i, hi, j, hj, hij⟩ := he; split_ifs at hij; cases hij; exact ⟨hi, hj⟩
  · intro m' hm' t ht
    exact (allPairs_sum nA nB nOut _).trans (poly_mul_sum_chunksM M hM nA nB nOut lenA lenB P Q hlA hlB hdA hdB m' hm' t ht)

theorem convOnesL_eqM (M mask : ℕ) (hM : 0 < M) (hmask : mask = mask64 M) (nA nB nOut lenA lenB : ℕ)
    (cLen : ℕ → ℕ) (hcLen : ∀ i, cLen i = min M (lenA - i * M)) (Q : ℕ[X])
    (hlA : lenA ≤ nA * M) (hlB : lenB ≤ nB * M) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (UA : ℕ[X]) (hUA : ∀ t, UA.coeff t = if t < lenA then 1 else 0)
    (hUQ : ∀ t, (UA * Q).coeff t < 2 ^ 64)
    (bs : List ℕ) (hbs : ∀ j < nB, bs.getD j 0 = packed 64 M (truncPolyChunkM M Q.coeff j (min M (lenB - j * M))).coeff)
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M mask nOut (allPairs nA nB nOut) mulOnes64 ((List.range nA).map cLen) bs).getD m 0 =
      packed 64 M (fun t => (UA * Q).coeff (m * M + t)) := by
  have hconv : convPairs64M M mask nOut (allPairs nA nB nOut) mulOnes64 ((List.range nA).map cLen) bs =
      convPairs64M M mask nOut (allPairs nA nB nOut) Nat.mul ((List.range nA).map fun i => ones 64 (cLen i)) bs := by
    unfold convPairs64M; congr 1; funext acc e
    have hgetL (i : ℕ) : (((List.range nA).map fun r => ones 64 (cLen r)).getD i 0) = if i < nA then ones 64 (cLen i) else 0 := by
      by_cases hi : i < nA <;> simp [List.getD_eq_getElem?_getD, hi]
    have hgetC (i : ℕ) : (((List.range nA).map cLen).getD i 0) = if i < nA then cLen i else 0 := by
      by_cases hi : i < nA <;> simp [List.getD_eq_getElem?_getD, hi]
    have hm_eq : mulOnes64 (((List.range nA).map cLen).getD e.1 0) (bs.getD e.2.1 0) =
        Nat.mul (((List.range nA).map fun r => ones 64 (cLen r)).getD e.1 0) (bs.getD e.2.1 0) := by
      rw [hgetL, hgetC]; change mulOnes64 _ _ = _ * _
      by_cases he : e.1 < nA
      · rw [if_pos he, if_pos he, mulOnes64_eq]
      · rw [if_neg he, if_neg he, mulOnes64_eq]; simp [ones]
    simp only [stepPairM, strict_eq, hm_eq]
  rw [hconv]
  refine allPairs_conv_eqM M mask hM hmask nA nB nOut lenA lenB UA Q hlA hlB (fun t ht => by rw [hUA, if_neg (by omega)]) hdB hUQ _ bs ?_ hbs m hm
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi, ite_true, Option.map_some, Option.getD_some]
  rw [hcLen i, ones_eq 64 _ (by decide), packed_eq_chunkM M (min_le_left _ _)]
  apply pack_congr; intro t _; rw [truncPolyChunkM_coeff]; split_ifs with hlt
  · have ht' : t < lenA - i * M := lt_of_lt_of_le hlt (min_le_right _ _)
    have hlt_add : i * M + t < lenA := by by_cases hle : i * M ≤ lenA <;> omega
    exact ((hUA (i * M + t)).trans (if_pos hlt_add)).symm
  · rfl

theorem convOnesL_eq (nA nB nOut kA lenB : ℕ) (Q : ℕ[X])
    (hlA : len12 kA ≤ nA * M21) (hlB : lenB ≤ nB * M21) (hdB : ∀ t, lenB ≤ t → Q.coeff t = 0)
    (UA : ℕ[X]) (hUA : ∀ t, UA.coeff t = if t < len12 kA then 1 else 0)
    (hUQ : ∀ t, (UA * Q).coeff t < 2 ^ 64)
    (bs : List ℕ) (hbs : ∀ j < nB, bs.getD j 0 = packed 64 M21 (truncPolyChunkM M21 Q.coeff j (min M21 (lenB - j * M21))).coeff)
    (m : ℕ) (hm : m < nOut) :
    (convPairs64M M21 (mask64 M21) nOut (allPairs nA nB nOut) mulOnes64 ((List.range nA).map fun i => chunkLen kA i) bs).getD m 0 =
      packed 64 M21 (fun t => (UA * Q).coeff (m * M21 + t)) :=
  convOnesL_eqM M21 (mask64 M21) (by decide) rfl nA nB nOut (len12 kA) lenB (chunkLen kA) (fun _ => rfl) Q hlA hlB hdB UA hUA hUQ bs hbs m hm

theorem moment_add (o : ℕ) (f : ℕ → ℕ) (A B : ℕ) :
    moment o f (A + B) = moment o f A + moment (o + A) (fun j => f (A + j)) B := by
  unfold moment; rw [sum_range_add]; congr 1; apply sum_congr rfl; intro j _; ring

theorem moment_prefix_chunksM (M o : ℕ) (f : ℕ → ℕ) (bc : ℕ) :
    (∑ r ∈ range bc, moment (o + r * M) (fun j => f (r * M + j)) M) = moment o f (bc * M) := by
  induction bc with
  | zero => simp [moment]
  | succ bc ih => rw [sum_range_succ, ih, show (bc + 1) * M = bc * M + M by ring, moment_add]

theorem moment_prefix_chunks (o : ℕ) (f : ℕ → ℕ) (bc : ℕ) :
    (∑ r ∈ range bc, moment (o + r * M21) (fun j => f (r * M21 + j)) M21) = moment o f (bc * M21) :=
  moment_prefix_chunksM M21 o f bc

def spreadChunksM (M nCk wIn : ℕ) (xPacked : ℕ) : List ℕ :=
  (List.range nCk).map fun r => strict (getChunkM M wIn r xPacked) fun ch => spread 21 wIn 64 ch 21

theorem spreadChunksM_eq (M lenK nCk : ℕ) (hM21 : M ≤ 2 ^ 21) (cLen : ℕ → ℕ) (hcLen : ∀ r, cLen r = min M (lenK - r * M))
    (wIn : ℕ) (hw : 0 < wIn) (hw64 : wIn ≤ 64) (f : ℕ → ℕ) (hf : Fits wIn lenK f) (xPacked : ℕ)
    (hx : ∀ r < nCk, getChunkM M wIn r xPacked = packed wIn (cLen r) (fun j => f (r * M + j))) :
    ∀ r < nCk, (spreadChunksM M nCk wIn xPacked).getD r 0 =
      packed 64 M (truncPolyChunkM M (fun j => if j < lenK then f j else 0) r (cLen r)).coeff := by
  intro r hr
  rw [spreadChunksM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some, strict_eq]
  have hcm : cLen r ≤ M := (hcLen r).symm ▸ min_le_left _ _
  have hcn : ∀ j, j < cLen r → r * M + j < lenK := fun j hj => by
    have hj' : j < lenK - r * M := lt_of_lt_of_le hj ((hcLen r).symm ▸ min_le_right _ _)
    omega
  rw [hx r hr, spreadPad_eq hw hw64 (le_trans hcm hM21) _ (fun j hj => hf _ (hcn j hj)),
    packed_eq_chunkM M hcm]
  apply pack_congr; intro t _; rw [truncPolyChunkM_coeff]
  by_cases hlt : t < cLen r
  · rw [if_pos hlt, if_pos hlt, if_pos (hcn t hlt)]
  · rw [if_neg hlt, if_neg hlt]

def spreadChunks (wIn k : ℕ) (xPacked : ℕ) : List ℕ :=
  spreadChunksM M21 (nC k) wIn xPacked

theorem spreadChunks_eq (wIn k : ℕ) (hw : 0 < wIn) (hw64 : wIn ≤ 64) (f : ℕ → ℕ) (hf : Fits wIn (len12 k) f) (xPacked : ℕ)
    (hx : ∀ r < nC k, getChunkM M21 wIn r xPacked = packed wIn (chunkLen k r) (fun j => f (r * M21 + j))) :
    ∀ r < nC k, (spreadChunks wIn k xPacked).getD r 0 =
      packed 64 M21 (truncPolyChunkM M21 (fun j => if j < len12 k then f j else 0) r (chunkLen k r)).coeff :=
  spreadChunksM_eq M21 (len12 k) (nC k) (by decide) (chunkLen k) (fun _ => rfl) wIn hw hw64 f hf xPacked hx

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ones96C : {v : ℕ // v = ones 96 (CELLS12 + 1)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

def moment1FromChunksM (M : ℕ) (cLen : ℕ → ℕ) (wIn o xPacked : ℕ) : ℕ :=
  ∑ r ∈ range 9, strict (getChunkM M wIn r xPacked) fun ch => strict (spread 21 wIn 24 ch 21) fun ch24 => lowMoment 24 (cLen r) (o + r * M) ch24

theorem moment1FromChunksM_eq (M N : ℕ) (hM21 : M ≤ 2 ^ 21) (h9M : N ≤ 9 * M)
    (cLen : ℕ → ℕ) (hcLen : ∀ r, cLen r = min M (N - r * M))
    (wIn o : ℕ) (hw : 0 < wIn) (hw24 : wIn ≤ 24) (f : ℕ → ℕ) (hf : Fits wIn N f) (xPacked : ℕ)
    (hx : ∀ r < 9, getChunkM M wIn r xPacked = packed wIn (cLen r) (fun j => f (r * M + j))) :
    moment1FromChunksM M cLen wIn o xPacked = moment o f N := by
  have hM24 : M ≤ 2 ^ 24 := hM21.trans (by decide)
  have hterm : ∀ r ∈ range 9, strict (getChunkM M wIn r xPacked) (fun ch => strict (spread 21 wIn 24 ch 21) fun ch24 => lowMoment 24 (cLen r) (o + r * M) ch24) =
      moment (o + r * M) (fun j => f (r * M + j)) (cLen r) := by
    intro r hr; have hr9 := mem_range.mp hr; rw [strict_eq, strict_eq, hx r hr9]
    have hcm : cLen r ≤ M := (hcLen r).symm ▸ min_le_left _ _
    have hcn : ∀ j, j < cLen r → r * M + j < N := fun j hj => by
      have hj' : j < N - r * M := lt_of_lt_of_le hj ((hcLen r).symm ▸ min_le_right _ _)
      omega
    rw [spreadPad_eq hw hw24 (le_trans hcm hM21) _ (fun j hj => hf _ (hcn j hj))]
    exact lowMoment_eq (by decide) (by decide) le_rfl (le_trans hcm hM24) _ _
      (fun j hj => (hf _ (hcn j hj)).trans_le (Nat.pow_le_pow_right (by decide) hw24))
  rw [moment1FromChunksM, sum_congr rfl hterm]
  have hsum : ∀ n ≤ 9, (∑ r ∈ range n, moment (o + r * M) (fun j => f (r * M + j)) (cLen r)) = moment o f (min N (n * M)) := by
    intro n hn; induction n with
    | zero => simp [moment]
    | succ n ih =>
      rw [sum_range_succ, ih (by omega)]
      have hn1 : (n + 1) * M = n * M + M := by rw [Nat.add_mul, one_mul]
      by_cases hfull : n * M ≤ N
      · have heq : min N (n * M) = n * M := min_eq_right hfull
        have hadd : min N ((n + 1) * M) = n * M + cLen n := by
          rw [hn1, hcLen n]
          omega
        rw [heq, hadd, moment_add]
      · have heq1 : min N (n * M) = N := min_eq_left (by omega)
        have heq2 : min N ((n + 1) * M) = N := min_eq_left (by rw [hn1]; omega)
        have hc0 : cLen n = 0 := Nat.eq_zero_of_le_zero ((hcLen n ▸ min_le_right M (N - n * M)).trans (by omega))
        simp only [heq1, heq2, hc0, moment, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  have h9 := hsum 9 le_rfl
  rwa [min_eq_left h9M] at h9

def moment1FromChunks (wIn o xPacked : ℕ) : ℕ :=
  moment1FromChunksM M21 (chunkLen 1) wIn o xPacked

theorem moment1FromChunks_eq (wIn o : ℕ) (hw : 0 < wIn) (hw24 : wIn ≤ 24) (f : ℕ → ℕ) (hf : Fits wIn N12 f) (xPacked : ℕ)
    (hx : ∀ r < 9, getChunkM M21 wIn r xPacked = packed wIn (chunkLen 1 r) (fun j => f (r * M21 + j))) :
    moment1FromChunks wIn o xPacked = moment o f N12 :=
  moment1FromChunksM_eq M21 N12 (by decide) (by decide) (chunkLen 1) (fun _ => rfl) wIn o hw hw24 f hf xPacked hx

def momentFromChunksM (M C ones96 : ℕ) (wIn bc sTail o xPacked : ℕ) : ℕ :=
  let scalar := ∑ r ∈ range bc, strict (getChunkM M wIn r xPacked) fun ch =>
    strict (if wIn = 24 then ch else spread 21 wIn 24 ch 21) fun ch24 => lowMoment 24 M (o + r * M) ch24
  strict scalar fun sc =>
  strict (getChunkM M wIn bc xPacked) fun cb =>
  strict (getChunkM M wIn (bc + 1) xPacked) fun cb1 =>
  strict (if wIn = 24 then cb else spread 21 wIn 24 cb 21) fun t0 =>
  strict (if wIn = 24 then cb1 else spread 21 wIn 24 cb1 21) fun t1 =>
  strict (t0 + (t1 <<< (24 * M))) fun tail =>
  strict (sampleWord 24 20 C sTail (o + bc * M) tail) fun smp =>
  if sc = 0 then smp else ones96 * sc + smp

theorem momentFromChunksM_eq (M C ones96 lenK nCk : ℕ)
    (hM21 : M ≤ 2 ^ 21) (h2M : 2 * M ≤ 2 ^ 25) (hC : C ≤ 2 ^ 20) (hones : ones96 = ones 96 (C + 1))
    (cLen : ℕ → ℕ) (hcLen : ∀ r, cLen r = min M (lenK - r * M))
    (wIn bc sTail o : ℕ) (hw : 0 < wIn) (hw24 : wIn ≤ 24)
    (hbc_le : bc * M ≤ lenK) (hbc1 : (bc + 1) * M ≤ lenK) (hbc2 : lenK ≤ (bc + 2) * M)
    (hol : o + bc * M ≤ 2 ^ 25) (hlim : sTail + 4 * C ≤ lenK - bc * M)
    (f : ℕ → ℕ) (hf : Fits wIn lenK f) (xPacked : ℕ)
    (hx : ∀ r < nCk, getChunkM M wIn r xPacked = packed wIn (cLen r) (fun j => f (r * M + j)))
    (hbc_nC : bc + 1 < nCk) :
    momentFromChunksM M C ones96 wIn bc sTail o xPacked =
      packed 96 (C + 1) (fun i => moment o f (bc * M + (sTail + 4 * i))) := by
  have hM24 : M ≤ 2 ^ 24 := hM21.trans (by decide)
  have hto24 (r : ℕ) (hr : r < nCk) :
      (if wIn = 24 then getChunkM M wIn r xPacked else spread 21 wIn 24 (getChunkM M wIn r xPacked) 21) =
        packed 24 (cLen r) (fun j => f (r * M + j)) := by
    rw [hx r hr]; split_ifs with h24
    · subst h24; rfl
    · have hcm : cLen r ≤ M := (hcLen r).symm ▸ min_le_left _ _
      exact spreadPad_eq hw hw24 (le_trans hcm hM21) _ (fun j hj => hf _ (by have hj' : j < lenK - r * M := lt_of_lt_of_le hj ((hcLen r).symm ▸ min_le_right _ _); omega))
  have hfit24 (r : ℕ) (hr : r < nCk) : Fits 24 (cLen r) (fun j => f (r * M + j)) := fun j hj => by
    have hj' : j < lenK - r * M := lt_of_lt_of_le hj ((hcLen r).symm ▸ min_le_right _ _)
    exact (hf _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hw24)
  have hscalar : (∑ r ∈ range bc, strict (getChunkM M wIn r xPacked) fun ch =>
      strict (if wIn = 24 then ch else spread 21 wIn 24 ch 21) fun ch24 => lowMoment 24 M (o + r * M) ch24) =
      moment o f (bc * M) := by
    rw [← moment_prefix_chunksM M o f bc]; apply sum_congr rfl; intro r hr
    have hr_lt := mem_range.mp hr
    have hr_nC : r < nCk := by omega
    have hcl : cLen r = M := by
      have hm1 : (r + 1) * M ≤ bc * M := Nat.mul_le_mul_right M hr_lt
      rw [Nat.add_mul, one_mul] at hm1
      rw [hcLen r]; exact min_eq_left (by omega)
    rw [strict_eq, strict_eq, hto24 r hr_nC, hcl]
    exact lowMoment_eq (by decide) (by decide) le_rfl hM24 _ _ (by simpa only [hcl] using hfit24 r hr_nC)
  have htail_len : lenK - bc * M = M + cLen (bc + 1) := by
    have h2bc : (bc + 2) * M = (bc + 1) * M + M := by ring
    have hbc_add : (bc + 1) * M = bc * M + M := by ring
    have hc1 : cLen (bc + 1) = lenK - (bc + 1) * M := by rw [hcLen (bc + 1)]; exact min_eq_right (by omega)
    rw [hc1]; omega
  have htail :
      (if wIn = 24 then getChunkM M wIn bc xPacked else spread 21 wIn 24 (getChunkM M wIn bc xPacked) 21) +
      ((if wIn = 24 then getChunkM M wIn (bc + 1) xPacked else spread 21 wIn 24 (getChunkM M wIn (bc + 1) xPacked) 21) <<< (24 * M)) =
      packed 24 (lenK - bc * M) (fun j => f (bc * M + j)) := by
    have hbc_add : (bc + 1) * M = bc * M + M := by ring
    have hc0 : cLen bc = M := by rw [hcLen bc]; exact min_eq_left (by omega)
    rw [hto24 bc (by omega), hto24 (bc + 1) hbc_nC, hc0, htail_len, Nat.shiftLeft_eq]
    have hs := Packing.split (2 ^ 24) M (cLen (bc + 1)) (fun j => f (bc * M + j))
    rw [← pow_mul, Nat.mul_comm (2 ^ (24 * M))] at hs
    unfold packed
    rw [hs, hbc_add]
    simp only [Nat.add_assoc]
  have hfitT : Fits 24 (lenK - bc * M) (fun j => f (bc * M + j)) := fun j hj =>
    (hf _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hw24)
  have hsmp : sampleWord 24 20 C sTail (o + bc * M) (packed 24 (lenK - bc * M) (fun j => f (bc * M + j))) =
      packed 96 (C + 1) (fun i => moment (o + bc * M) (fun j => f (bc * M + j)) (sTail + 4 * i)) := by
    have h2bc : (bc + 2) * M = bc * M + 2 * M := by ring
    have h := samples_eq (w := 24) (d := 20) (n := C) (len := lenK - bc * M) (s := sTail) (o := o + bc * M)
      (by decide) (by decide) hol hlim (by omega) hC _ hfitT
    simpa [show 4 * 24 = 96 by decide] using h
  rw [momentFromChunksM]
  rw [strict_eq, hscalar, strict_eq, strict_eq, strict_eq, strict_eq, strict_eq, htail, strict_eq, hsmp]
  split_ifs with hsc
  · apply pack_congr; intro i _; rw [moment_add o f (bc * M) (sTail + 4 * i), hsc, Nat.zero_add]
  · rw [hones, constant_eq 96 (C + 1) _ (by decide), pack_add]
    apply pack_congr; intro i _; rw [moment_add o f (bc * M) (sTail + 4 * i)]

noncomputable def momentFromChunks (wIn k bc sTail o xPacked : ℕ) : ℕ :=
  momentFromChunksM M21 CELLS12 ones96C.val wIn bc sTail o xPacked

theorem momentFromChunks_eq (wIn k bc sTail o : ℕ) (hw : 0 < wIn) (hw24 : wIn ≤ 24)
    (hbc_le : bc * M21 ≤ len12 k) (hbc1 : (bc + 1) * M21 ≤ len12 k) (hbc2 : len12 k ≤ (bc + 2) * M21)
    (hol : o + bc * M21 ≤ 2 ^ 25) (hlim : sTail + 4 * CELLS12 ≤ len12 k - bc * M21)
    (f : ℕ → ℕ) (hf : Fits wIn (len12 k) f) (xPacked : ℕ)
    (hx : ∀ r < nC k, getChunkM M21 wIn r xPacked = packed wIn (chunkLen k r) (fun j => f (r * M21 + j)))
    (hbc_nC : bc + 1 < nC k) :
    momentFromChunks wIn k bc sTail o xPacked =
      packed 96 (CELLS12 + 1) (fun i => moment o f (bc * M21 + (sTail + 4 * i))) :=
  momentFromChunksM_eq M21 CELLS12 ones96C.val (len12 k) (nC k)
    (by decide) (by decide) (by decide) ones96C.property (chunkLen k) (fun _ => rfl)
    wIn bc sTail o hw hw24 hbc_le hbc1 hbc2 hol hlim f hf xPacked hx hbc_nC

noncomputable def F0Poly (k : ℕ) : ℕ[X] := (hPoly 0 + hPoly 1 + hPoly 2 + hPoly 3) ^ k

private theorem F0PolyB_eq (B k : ℕ) (hk : 1 ≤ k) :
    (atomPolyB B 0 + atomPolyB B 1 + atomPolyB B 2 + atomPolyB B 3) ^ k = ∑ c ∈ range 4, convPolyB B k c := by
  have hbase : atomPolyB B 0 + atomPolyB B 1 + atomPolyB B 2 + atomPolyB B 3 =
      ∑ a : Atom B, (X ^ bin12 (AtomTuples.value a) : ℕ[X]) := by
    rw [show atomPolyB B 0 + atomPolyB B 1 + atomPolyB B 2 + atomPolyB B 3 =
      ∑ c ∈ range 4, atomPolyB B c by simp [Finset.sum_range_succ]]
    unfold atomPolyB
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    have ha : cls12 (AtomTuples.value a) < 4 := (cls12_ok a.prop.2).1
    rw [sum_ite_eq (range 4) (cls12 (AtomTuples.value a)) (fun _ => (X ^ bin12 (AtomTuples.value a) : ℕ[X])), if_pos (mem_range.mpr ha)]
  rw [hbase, Fintype.sum_pow]
  unfold convPolyB
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  have hcop : (product t).Coprime LogShort.wheel := by
    unfold product
    exact Finset.prod_induction (fun i => AtomTuples.value (t i)) (fun n => n.Coprime LogShort.wheel) (fun _ _ ha hb => ha.mul_left hb) (by decide) (fun i _ => (t i).prop.2)
  obtain ⟨ha, hra⟩ := cls12_ok hcop
  have hind : ∀ c ∈ range 4, (Nat.mod (product t) 12 = res12 c ↔ c = cls12 (product t)) := by
    intro c hc
    rw [← hra]
    exact ⟨fun h => (res12_inj ha (mem_range.mp hc) h).symm, fun h => by rw [h]⟩
  calc
    _ = (X ^ index bin12 t : ℕ[X]) := Finset.prod_pow_eq_pow_sum univ _ _
    _ = ∑ c ∈ range 4, (if c = cls12 (product t) then (X ^ index bin12 t : ℕ[X]) else 0) := by
      rw [sum_ite_eq' (range 4) (cls12 (product t)) (fun _ => (X ^ index bin12 t : ℕ[X])), if_pos (mem_range.mpr ha)]
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      simp only [hind c hc]

theorem F0Poly_eq (k : ℕ) (hk : 1 ≤ k) : F0Poly k = ∑ c ∈ range 4, convPoly12 k c := by
  have t := congrArg₂ (fun a b : ℕ[X] => a + b) (hPoly_eq 0 (by decide)) (hPoly_eq 1 (by decide))
  have u := congrArg₂ (fun a b : ℕ[X] => a + b) t (hPoly_eq 2 (by decide))
  have v := congrArg₂ (fun a b : ℕ[X] => a + b) u (hPoly_eq 3 (by decide))
  exact (congrArg (fun z : ℕ[X] => z ^ k) v).trans (F0PolyB_eq HistTile.bound k hk)

private theorem coeff_four (p q r s : ℕ[X]) (i : ℕ) :
    ((p+q+r+s)^1).coeff i = p.coeff i + q.coeff i + r.coeff i + s.coeff i := by
  simp only [pow_one, coeff_add]

theorem F0Poly_one_coeff {i : ℕ} (hi : i < N12) :
    (F0Poly 1).coeff i = h12 0 i + h12 1 i + h12 2 i + h12 3 i := by
  have hc (c : ℕ) : (hPoly c).coeff i = h12 c i := by
    rw [hPoly, coeff_sum_range_C_X, if_pos hi]
  have h01 := congrArg₂ Nat.add (hc 0) (hc 1)
  have h012 := congrArg₂ Nat.add h01 (hc 2)
  exact (coeff_four (hPoly 0) (hPoly 1) (hPoly 2) (hPoly 3) i).trans (congrArg₂ Nat.add h012 (hc 3))

theorem s1_fits10 : Fits 10 N12 (F0Poly 1).coeff := by
  intro j hj
  rw [F0Poly_one_coeff hj]
  have h0 := hist12_fits 0 (by decide) j hj
  have h1 := hist12_fits 1 (by decide) j hj
  have h2 := hist12_fits 2 (by decide) j hj
  have h3 := hist12_fits 3 (by decide) j hj
  omega

theorem F0Poly1_deg : ∀ i, N12 ≤ i → (F0Poly 1).coeff i = 0 := by
  intro i hi
  have hc (c : ℕ) : (hPoly c).coeff i = 0 := hPoly_deg c i hi
  have h01 := congrArg₂ Nat.add (hc 0) (hc 1)
  have h012 := congrArg₂ Nat.add h01 (hc 2)
  exact (coeff_four (hPoly 0) (hPoly 1) (hPoly 2) (hPoly 3) i).trans (congrArg₂ Nat.add h012 (hc 3))

private def bankSum (len st b0 b1 b2 b3 : ℕ) : ℕ :=
  strict (spread 21 8 10 (cut 8 len st b0) 21) fun t0 =>
  strict (spread 21 8 10 (cut 8 len st b1) 21) fun t1 =>
  strict (spread 21 8 10 (cut 8 len st b2) 21) fun t2 =>
  strict (spread 21 8 10 (cut 8 len st b3) 21) fun t3 => t0 + t1 + t2 + t3

private theorem bankSum_eq {len st N : ℕ} (hl : len ≤ 2^21) (hN : st+len ≤ N)
    (f0 f1 f2 f3 : ℕ → ℕ) (b0 b1 b2 b3 : ℕ)
    (hf0 : Fits 8 N f0) (hf1 : Fits 8 N f1) (hf2 : Fits 8 N f2) (hf3 : Fits 8 N f3)
    (hb0 : b0 = packed 8 N f0) (hb1 : b1 = packed 8 N f1)
    (hb2 : b2 = packed 8 N f2) (hb3 : b3 = packed 8 N f3) :
    bankSum len st b0 b1 b2 b3 = packed 10 len (fun j => f0 (st+j)+f1 (st+j)+f2 (st+j)+f3 (st+j)) := by
  have one (f : ℕ → ℕ) (b : ℕ) (hf : Fits 8 N f) (hb : b = packed 8 N f) :
      spread 21 8 10 (cut 8 len st b) 21 = packed 10 len (fun j => f (st+j)) := by
    rw [hb, cut_eq f hf hN]
    exact spreadPad_eq (by decide) (by decide) hl _ (fun j hj => hf _ (by omega))
  rw [bankSum, strict_eq, strict_eq, strict_eq, strict_eq, one f0 b0 hf0 hb0, one f1 b1 hf1 hb1,
    one f2 b2 hf2 hb2, one f3 b3 hf3 hb3, pack_add, pack_add, pack_add]

private noncomputable def s1_expr : ℕ :=
  packChunksM M21 10 ((List.range 9).map fun r =>
    bankSum (chunkLen 1 r) (r*M21) c0.val c1.val c2.val c3.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R0 : {v : ℕ // v = bankSum (chunkLen 1 0) (0*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R1 : {v : ℕ // v = bankSum (chunkLen 1 1) (1*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R2 : {v : ℕ // v = bankSum (chunkLen 1 2) (2*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R3 : {v : ℕ // v = bankSum (chunkLen 1 3) (3*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R4 : {v : ℕ // v = bankSum (chunkLen 1 4) (4*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R5 : {v : ℕ // v = bankSum (chunkLen 1 5) (5*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R6 : {v : ℕ // v = bankSum (chunkLen 1 6) (6*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R7 : {v : ℕ // v = bankSum (chunkLen 1 7) (7*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def baseBank1R8 : {v : ℕ // v = bankSum (chunkLen 1 8) (8*M21) c0.val c1.val c2.val c3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def baseBank1 : {v : List ℕ // v = (List.range 9).map (fun r => bankSum (chunkLen 1 r) (r*M21) c0.val c1.val c2.val c3.val)} :=
  ⟨[baseBank1R0.val, baseBank1R1.val, baseBank1R2.val, baseBank1R3.val, baseBank1R4.val, baseBank1R5.val, baseBank1R6.val, baseBank1R7.val, baseBank1R8.val], congrArg₂ List.cons baseBank1R0.property (congrArg₂ List.cons baseBank1R1.property (congrArg₂ List.cons baseBank1R2.property (congrArg₂ List.cons baseBank1R3.property (congrArg₂ List.cons baseBank1R4.property (congrArg₂ List.cons baseBank1R5.property (congrArg₂ List.cons baseBank1R6.property (congrArg₂ List.cons baseBank1R7.property (congrArg₂ List.cons baseBank1R8.property ((rfl : ([] : List ℕ) = []))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBaseBank1 : {v : ℕ // v = packChunksM M21 10 baseBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def s1 : {v : ℕ // v = s1_expr} :=
  ⟨joinedBaseBank1.val, joinedBaseBank1.property.trans (congrArg (packChunksM M21 10) baseBank1.property)⟩

theorem bank_get (M W cnt : ℕ) (cell len : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hlen : ∀ s < cnt, len s ≤ M)
    (fit : ∀ s < cnt, Fits W (len s) (v s))
    (eqn : ∀ s < cnt, cell s = packed W (len s) (v s)) {r : ℕ} (hr : r < cnt) :
    getChunkM M W r (packChunksM M W ((List.range cnt).map cell)) = packed W (len r) (v r) := by
  have hf : ∀ x ∈ (List.range cnt).map cell, x < 2^(W*M) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hc := List.mem_range.mp hs
    rw [eqn s hc]
    exact (packed_lt W (len s) (v s) (fit s hc)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (hlen s hc)))
  rw [getChunkM_packChunksM M W _ hf _ (by simpa using hr), List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  exact eqn r hr

theorem s1_eq : ∀ r < 9, getChunkM M21 10 r s1.val = packed 10 (chunkLen 1 r) (fun j => (F0Poly 1).coeff (r * M21 + j)) := by
  intro r hr
  let cell (s : ℕ) := bankSum (chunkLen 1 s) (s*M21) c0.val c1.val c2.val c3.val
  have hlen (s : ℕ) (hs : s < 9) : s*M21 + chunkLen 1 s ≤ N12 := by
    have hM : s*M21 ≤ N12 := (Nat.mul_le_mul_right M21 (show s ≤ 8 by omega)).trans (by decide)
    change s*M21 + min M21 (N12-s*M21) ≤ N12
    omega
  have ch (s : ℕ) (hs : s < 9) :
      cell s = packed 10 (chunkLen 1 s) (fun j => (F0Poly 1).coeff (s*M21+j)) := by
    refine (bankSum_eq (min_le_left _ _) (hlen s hs) (h12 0) (h12 1) (h12 2) (h12 3)
      c0.val c1.val c2.val c3.val (hist12_fits 0 (by decide)) (hist12_fits 1 (by decide))
      (hist12_fits 2 (by decide)) (hist12_fits 3 (by decide)) c0_eq c1_eq c2_eq c3_eq).trans ?_
    apply pack_congr
    intro j hj
    have h := hlen s hs
    have hj' : j < chunkLen 1 s := hj
    exact (F0Poly_one_coeff (i := s*M21+j) (by omega)).symm
  refine (congrArg (getChunkM M21 10 r) s1.property).trans ?_
  exact bank_get M21 10 9 cell (chunkLen 1) (fun s j => (F0Poly 1).coeff (s*M21+j))
    (fun _ _ => min_le_left _ _) (fun s hs j hj => s1_fits10 (s*M21+j) (by have h := hlen s hs; omega)) ch hr

noncomputable def trunc0 (k : ℕ) : ℕ[X] := ∑ j ∈ range (len12 k), C ((F0Poly k).coeff j) * X ^ j

theorem trunc0_coeff (k i : ℕ) : (trunc0 k).coeff i = if i < len12 k then (F0Poly k).coeff i else 0 := by
  rw [trunc0, coeff_sum_range_C_X]

theorem trunc0_mul_eq (k : ℕ) (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1) {i : ℕ} (hi : i < len12 (k + 1)) :
    (trunc0 k * F0Poly 1).coeff i = (F0Poly (k + 1)).coeff i := by
  have h1 := F0Poly1_deg
  have hmul : F0Poly (k + 1) = F0Poly k * F0Poly 1 := by simp [F0Poly, pow_succ]
  rw [hmul, coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hsum : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  change (trunc0 k).coeff a * _ = (F0Poly k).coeff a * _
  rw [trunc0_coeff]
  by_cases h : a < len12 k
  · rw [if_pos h]
  · rw [if_neg h]
    rcases hstep with hle | rfl
    · omega
    · rw [h1 a (by change ¬ a < N12 at h; omega)]

abbrev maskU24 : ℕ := ((1 <<< 64) - 1) - ((1 <<< 24) - 1)

def checkedU24Chunk (len b : ℕ) : ℕ :=
  strict (trim 64 len b) fun z =>
  strict (ones 64 len) fun o =>
  if (z &&& (o * maskU24)) == 0 then 1 + compact 21 64 24 z else 0

private theorem lt_2pow24_of_and {x : ℕ} (hx : x < 2 ^ 64) (hand : x &&& maskU24 = 0) : x < 2 ^ 24 := by
  have hshr : x >>> 24 = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases hk : 24 + k < 64
    · have hm : maskU24.testBit (24 + k) = true := by
        have : ∀ j : Fin 64, 24 ≤ j.val → maskU24.testBit j.val = true := by decide +kernel
        exact this ⟨24 + k, hk⟩ (by change 24 ≤ 24+k; omega)
      have ha := congrArg (fun z => z.testBit (24 + k)) hand
      simpa [Nat.testBit_and, hm] using ha
    · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.shiftRight_eq_div_pow] at hshr
  exact (Nat.div_eq_zero_iff.mp hshr).resolve_left (by decide)

theorem checkedU24Chunk_eq {len : ℕ} (hn : len ≤ M21) (f : ℕ → ℕ) (fit64 : Fits 64 len f)
    {b : ℕ} (hb : b = packed 64 len f) (hok : checkedU24Chunk len b ≠ 0) :
    Fits 24 len f ∧ checkedU24Chunk len b - 1 = packed 24 len f := by
  unfold checkedU24Chunk at hok ⊢; rw [strict_eq, strict_eq] at hok ⊢
  rw [hb, trim_packed le_rfl f fit64] at hok ⊢
  split_ifs at hok ⊢ with hmask
  · have hzero : packed 64 len f &&& (ones 64 len * maskU24) = 0 := beq_iff_eq.mp hmask
    have hones : ones 64 len * maskU24 = packed 64 len (fun _ => maskU24) := constant_eq 64 len maskU24 (by decide)
    have hmf : Fits 64 len (fun _ => maskU24) := fun _ _ => (by decide : maskU24 < 2 ^ 64)
    rw [hones, word_and (by decide) _ _ fit64 hmf] at hzero
    have hfit24 : Fits 24 len f := fun i hi => by
      have hl : (f i &&& maskU24) = 0 := by
        have lw := lane_word 64 len (fun j => f j &&& maskU24) (fun _ _ => Nat.and_lt_two_pow _ (by decide : maskU24 < 2^64)) hi
        change lane 64 i (word (2^64) len (fun j => f j &&& maskU24)) = f i &&& maskU24 at lw
        rw [hzero] at lw; simp [lane] at lw; exact lw.symm
      exact lt_2pow24_of_and (fit64 i hi) hl
    refine ⟨hfit24, ?_⟩
    rw [Nat.add_sub_cancel_left]; exact compactPad_eq (by decide) (by decide) hn f hfit24
  · exact absurd rfl hok

noncomputable def step0Expr (k wA xA : ℕ) : ℕ :=
  strict (mask64 M21) fun mask =>
  forceList (spreadChunks wA k xA) fun as =>
  forceList (if wA = 10 then as else spreadChunks 10 1 s1.val) fun bs =>
  foldPairs64M M21 mask Nat.mul as bs (fun buckets =>
    collectChunksM M21 24 (fun m => checkedU24Chunk (chunkLen (k + 1) m) (buckets.getD m 0)) (nC (k + 1)) 0 [])
    (if wA = 10 then symPairs (nC k) (nC (k + 1)) else allPairs (nC k) 9 (nC (k + 1))) (List.replicate (nC (k + 1)) 0)

structure Layer0 (k : ℕ) where
  packed24 : ℕ
  fits24 : Fits 24 (len12 k) (F0Poly k).coeff
  eq : ∀ r < nC k, getChunkM M21 24 r packed24 = packed 24 (chunkLen k r) (fun j => (F0Poly k).coeff (r * M21 + j))

theorem collect_get_packed (M W n : ℕ) (cell len : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hn : collectChunksM M W cell n 0 [] ≠ 0)
    (hfit : ∀ m < n, Fits W (len m) (v m) ∧ cell m-1 = packed W (len m) (v m))
    (hl : ∀ m < n, len m ≤ M) {r : ℕ} (hr : r < n) :
    getChunkM M W r (collectChunksM M W cell n 0 [] - 1) = packed W (len r) (v r) := by
  have hbound (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+n) : cell i - 1 < 2^(W*M) := by
    have h := hfit i (by omega)
    rw [h.2]
    exact (packed_lt W (len i) _ h.1).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (hl i (by omega))))
  have hg := collectChunksM_get M W cell n 0 [] (by simp) hbound hn r (by simpa using hr)
  simpa only [List.length_nil, Nat.not_lt_zero, if_false, Nat.zero_add, Nat.sub_zero, (hfit r hr).2] using hg

private theorem step0_buckets (k wA : ℕ) (hw : 0 < wA) (hw24 : wA ≤ 24) (hlenK : len12 k ≤ nC k * M21)
    (hlenK1 : len12 (k + 1) ≤ nC (k + 1) * M21)
    (xA : ℕ) (hfit : Fits wA (len12 k) (F0Poly k).coeff)
    (heq : ∀ r < nC k, getChunkM M21 wA r xA = packed wA (chunkLen k r) (fun j => (F0Poly k).coeff (r * M21 + j)))
    (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1) (hsym : wA = 10 → k = 1) :
    (∀ t, (trunc0 k * F0Poly 1).coeff t < 2 ^ 64) ∧
    ∀ m < nC (k + 1), (convPairs64M M21 (mask64 M21) (nC (k + 1)) (if wA = 10 then symPairs (nC k) (nC (k + 1)) else allPairs (nC k) 9 (nC (k + 1))) Nat.mul (spreadChunks wA k xA) (if wA = 10 then spreadChunks wA k xA else spreadChunks 10 1 s1.val)).getD m 0 =
      packed 64 M21 (fun t => (trunc0 k * F0Poly 1).coeff (m * M21 + t)) := by
  have hp_deg : ∀ t, len12 k ≤ t → (trunc0 k).coeff t = 0 := fun t ht => by rw [trunc0_coeff, if_neg (by omega)]
  have hp_fit : ∀ j, (trunc0 k).coeff j ≤ 2 ^ 24 := fun j => by
    rw [trunc0_coeff]; split_ifs with hj
    · exact (hfit j hj).le.trans (Nat.pow_le_pow_right (by decide) hw24)
    · exact Nat.zero_le _
  have htot : (F0Poly 1).eval 1 ≤ HistTile.bound + 1 := by simpa only [F0Poly, pow_one] using sum_hPoly_total
  have hPQ : ∀ t, (trunc0 k * F0Poly 1).coeff t < 2 ^ 64 := fun t =>
    ((product_coeff_global_le (trunc0 k) (F0Poly 1) hp_fit t).trans (Nat.mul_le_mul_left _ htot)).trans_lt (by decide : 2 ^ 24 * (HistTile.bound + 1) < 2 ^ 64)
  have hA_eq : ∀ r < nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 (trunc0 k).coeff r (chunkLen k r)).coeff := by
    as_aux_lemma =>
      intro r hr
      have ht : (fun i => if i < len12 k then (F0Poly k).coeff i else 0) = (trunc0 k).coeff :=
        funext fun i => (trunc0_coeff k i).symm
      rw [spreadChunks_eq wA k hw (hw24.trans (by decide)) _ hfit xA heq r hr, ht]
  have hfirst : trunc0 1 = F0Poly 1 := by
    as_aux_lemma =>
      apply Polynomial.ext
      intro j
      rw [trunc0_coeff]
      split_ifs with hj
      · rfl
      · exact (F0Poly1_deg j (by change ¬ j < N12 at hj; omega)).symm
  have hB_eq : ∀ j < 9, (if wA = 10 then spreadChunks wA k xA else spreadChunks 10 1 s1.val).getD j 0 =
      packed 64 M21 (truncPolyChunkM M21 (F0Poly 1).coeff j (chunkLen 1 j)).coeff := by
    as_aux_lemma =>
      intro j hj
      split_ifs with hw10
      · obtain rfl := hsym hw10
        simpa only [hfirst] using hA_eq j hj
      · have ht : (fun i => if i < len12 1 then (F0Poly 1).coeff i else 0) = (F0Poly 1).coeff := by
          funext i
          exact (trunc0_coeff 1 i).symm.trans (congrArg (fun p : ℕ[X] => p.coeff i) hfirst)
        rw [spreadChunks_eq 10 1 (by decide) (by decide) _ s1_fits10 s1.val s1_eq j hj, ht]
  have hbuck : ∀ m < nC (k + 1), (convPairs64M M21 (mask64 M21) (nC (k + 1)) (if wA = 10 then symPairs (nC k) (nC (k + 1)) else allPairs (nC k) 9 (nC (k + 1))) Nat.mul (spreadChunks wA k xA) (if wA = 10 then spreadChunks wA k xA else spreadChunks 10 1 s1.val)).getD m 0 =
      packed 64 M21 (fun t => (trunc0 k * F0Poly 1).coeff (m * M21 + t)) := by
    as_aux_lemma =>
      intro m hm; split_ifs with hw10
      · have hk1 := hsym hw10; subst hk1
        have he1 := hfirst
        have hPP : ∀ t, (trunc0 1 * trunc0 1).coeff t < 2^64 := fun t => by simpa only [he1] using hPQ t
        have hs := symPairs_conv_eq (nC 1) (nC 2) (len12 1) (trunc0 1) hlenK hp_deg hPP (spreadChunks wA 1 xA) hA_eq m hm
        rw [hs]; apply pack_congr; intro t _; rw [he1]
      · simpa only [if_neg hw10] using (allPairs_conv_eq (nC k) 9 (nC (k + 1)) (len12 k) N12 (trunc0 k) (F0Poly 1) hlenK (by decide) hp_deg F0Poly1_deg hPQ _ _ hA_eq hB_eq m hm)
  exact ⟨hPQ, hbuck⟩

private theorem decodeStep (M L n res : ℕ) (hM : 0 < M) (hm21 : M ≤ M21) (hLn : L ≤ n*M)
    (part raw f g : ℕ → ℕ) (hp : ∀ m, part m = min M (L-m*M))
    (hf : ∀ j, f j < 2^64) (hfg : ∀ j < L, f j = g j)
    (hb : ∀ m < n, raw m = packed 64 M (fun t => f (m*M+t)))
    (hr : res = collectChunksM M 24 (fun m => checkedU24Chunk (part m) (raw m)) n 0 [])
    (hn : res ≠ 0) :
    Fits 24 L g ∧ ∀ r < n, getChunkM M 24 r (res-1) = packed 24 (part r) (fun j => g (r*M+j)) := by
  let cell (m : ℕ) := checkedU24Chunk (part m) (raw m)
  have hne : collectChunksM M 24 cell n 0 [] ≠ 0 := hr ▸ hn
  have hpart (m : ℕ) : part m ≤ M := (hp m).symm ▸ min_le_left _ _
  have hck (m : ℕ) (hm : m < n) :
      Fits 24 (part m) (fun t => f (m*M+t)) ∧ cell m-1 = packed 24 (part m) (fun t => f (m*M+t)) := by
    have hfit : Fits 64 (part m) (fun t => f (m*M+t)) := fun _ _ => hf _
    have htrim : trim 64 (part m) (raw m) = packed 64 (part m) (fun t => f (m*M+t)) := by
      rw [hb m hm]
      exact trim_packed (hpart m) _ hfit
    have ht (len x y : ℕ) (h : trim 64 len x = trim 64 len y) : checkedU24Chunk len x = checkedU24Chunk len y := by
      unfold checkedU24Chunk
      rw [h]
    have he := ht _ _ _ (htrim.trans (trim_packed le_rfl _ hfit).symm)
    change cell m = _ at he
    have hnz := collectChunksM_nz M 24 cell n 0 [] hne m (Nat.zero_le _) (by omega)
    rw [he] at hnz ⊢
    exact checkedU24Chunk_eq ((hpart m).trans hm21) _ hfit rfl hnz
  constructor
  · intro j hj
    have hjq : j/M < n := (Nat.div_lt_iff_lt_mul hM).mpr (hj.trans_le hLn)
    have hsplit : (j/M)*M + Nat.mod j M = j := Nat.div_add_mod' j M
    have hjr : Nat.mod j M < part (j/M) := by
      rw [hp]
      exact lt_min (Nat.mod_lt j hM) (Nat.lt_sub_iff_add_lt'.mpr (hsplit.trans_lt hj))
    have h := (hck (j/M) hjq).1 _ hjr
    change f ((j/M)*M + Nat.mod j M) < 2^24 at h
    rw [hsplit, hfg j hj] at h
    exact h
  · intro r hri
    have hg := collect_get_packed M 24 n cell part (fun m t => f (m*M+t)) hne hck (fun m _ => hpart m) hri
    refine (congrArg (fun z => getChunkM M 24 r (z-1)) hr).trans (hg.trans ?_)
    apply pack_congr
    intro j hj
    apply hfg
    have hlim := (hp r).symm ▸ min_le_right M (L-r*M)
    omega

private theorem step0_correct (k wA : ℕ) (hw : 0 < wA) (hw24 : wA ≤ 24) (hlenK : len12 k ≤ nC k * M21)
    (hlenK1 : len12 (k + 1) ≤ nC (k + 1) * M21)
    (xA : ℕ) (hfit : Fits wA (len12 k) (F0Poly k).coeff)
    (heq : ∀ r < nC k, getChunkM M21 wA r xA = packed wA (chunkLen k r) (fun j => (F0Poly k).coeff (r * M21 + j)))
    (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1) (hsym : wA = 10 → k = 1)
    (res : {v : ℕ // v = step0Expr k wA xA}) (ok : (res.val != 0) = true) :
    Fits 24 (len12 (k+1)) (F0Poly (k+1)).coeff ∧
    ∀ r < nC (k+1), getChunkM M21 24 r (res.val-1) =
      packed 24 (chunkLen (k+1) r) (fun j => (F0Poly (k+1)).coeff (r*M21+j)) := by
  obtain ⟨hPQ,hbuck⟩ := step0_buckets k wA hw hw24 hlenK hlenK1 xA hfit heq hstep hsym
  let as := spreadChunks wA k xA
  let bs := if wA = 10 then as else spreadChunks 10 1 s1.val
  let pairs := if wA = 10 then symPairs (nC k) (nC (k+1)) else allPairs (nC k) 9 (nC (k+1))
  let buckets := convPairs64M M21 (mask64 M21) (nC (k+1)) pairs Nat.mul as bs
  have hres : res.val = collectChunksM M21 24 (fun m => checkedU24Chunk (chunkLen (k+1) m) (buckets.getD m 0)) (nC (k+1)) 0 [] := by
    refine res.property.trans ?_
    unfold step0Expr
    rw [strict_eq, forceList_eq, forceList_eq, foldPairs64M_eq] <;> rfl
  exact decodeStep M21 (len12 (k+1)) (nC (k+1)) res.val (by decide) le_rfl hlenK1
    (chunkLen (k+1)) (fun m => buckets.getD m 0) (trunc0 k * F0Poly 1).coeff (F0Poly (k+1)).coeff
    (fun _ => rfl) hPQ (fun _ h => trunc0_mul_eq k hstep h) hbuck hres (bne_iff_ne.mp ok)

noncomputable def step0 (k wA : ℕ) (hw : 0 < wA) (hw24 : wA ≤ 24) (hlenK : len12 k ≤ nC k * M21)
    (hlenK1 : len12 (k + 1) ≤ nC (k + 1) * M21)
    (xA : ℕ) (hfit : Fits wA (len12 k) (F0Poly k).coeff)
    (heq : ∀ r < nC k, getChunkM M21 wA r xA = packed wA (chunkLen k r) (fun j => (F0Poly k).coeff (r * M21 + j)))
    (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1) (hsym : wA = 10 → k = 1)
    (res : {v : ℕ // v = step0Expr k wA xA}) (ok : (res.val != 0) = true) : Layer0 (k+1) :=
  let h := step0_correct k wA hw hw24 hlenK hlenK1 xA hfit heq hstep hsym res ok
  ⟨res.val - 1, h.1, h.2⟩

theorem collect_congr (M W : ℕ) (f g : ℕ → ℕ) (n s : ℕ) (acc : List ℕ)
    (h : ∀ m, s ≤ m → m < s+n → f m = g m) :
    collectChunksM M W f n s acc = collectChunksM M W g n s acc := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    simp only [collectChunksM, strict_eq]
    rw [h s le_rfl (by omega)]
    split_ifs
    · rfl
    · exact ih _ _ (fun m hs hm => h m (by omega) (by omega))

def diagonalBucket (M mask m : ℕ) (ps : List (ℕ × ℕ × Bool)) (as bs : List ℕ) : ℕ :=
  (ps.map fun e => (if e.2.2 then 2 else 1) *
    ((if m = e.1 + e.2.1 then (as.getD e.1 0 * bs.getD e.2.1 0 &&& mask) else 0) +
     (if m = e.1 + e.2.1 + 1 then ((as.getD e.1 0 * bs.getD e.2.1 0) >>> (64*M)) else 0))).sum

theorem diagonalBucket_eq (M mask n m : ℕ) (ps : List (ℕ × ℕ × Bool)) (as bs : List ℕ)
    (hm : m < n) : diagonalBucket M mask m ps as bs =
    (convPairs64M M mask n ps Nat.mul as bs).getD m 0 := by
  rw [convPairs64M, foldl_stepPairM_getD M mask Nat.mul as bs ps _ m (by simpa using hm)]
  have h0 : (List.replicate n 0).getD m 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hm]
  rw [h0, Nat.zero_add]
  rfl

def checkedBucket (k w m : ℕ) (as bs : List ℕ) : ℕ :=
  let pairs := if w = 10 then symPairs (nC k) (nC (k+1)) else allPairs (nC k) 9 (nC (k+1))
  checkedU24Chunk (chunkLen (k+1) m) (diagonalBucket M21 (mask64 M21) m pairs as bs)

theorem mapped_getD (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

theorem step0_cached_eq (k w xA : ℕ) (as bs vals : List ℕ) (ha : as = spreadChunks w k xA)
    (hb : bs = if w = 10 then as else spreadChunks 10 1 s1.val)
    (hv : vals = (List.range (nC (k+1))).map (fun m => checkedBucket k w m as bs)) :
    collectChunksM M21 24 (fun m => vals.getD m 0) (nC (k+1)) 0 [] = step0Expr k w xA := by
  let pairs := if w = 10 then symPairs (nC k) (nC (k+1)) else allPairs (nC k) 9 (nC (k+1))
  let bk := convPairs64M M21 (mask64 M21) (nC (k+1)) pairs Nat.mul as bs
  have hstep : step0Expr k w xA = collectChunksM M21 24 (fun m => checkedU24Chunk (chunkLen (k+1) m) (bk.getD m 0)) (nC (k+1)) 0 [] := by
    subst bs
    subst as
    unfold step0Expr
    rw [strict_eq, forceList_eq, forceList_eq, foldPairs64M_eq] <;> rfl
  rw [hstep]
  apply collect_congr
  intro m _ hm
  have hm' : m < nC (k+1) := by omega
  rw [hv, mapped_getD _ _ _ hm']
  exact congrArg (checkedU24Chunk (chunkLen (k+1) m)) (diagonalBucket_eq _ _ _ _ pairs as bs hm')

def wideChunk (w x r : ℕ) : ℕ :=
  strict (getChunkM M21 w r x) fun ch => spread 21 w 64 ch 21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R0 : {v : ℕ // v = wideChunk 10 s1.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R1 : {v : ℕ // v = wideChunk 10 s1.val 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R2 : {v : ℕ // v = wideChunk 10 s1.val 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R3 : {v : ℕ // v = wideChunk 10 s1.val 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R4 : {v : ℕ // v = wideChunk 10 s1.val 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R5 : {v : ℕ // v = wideChunk 10 s1.val 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R6 : {v : ℕ // v = wideChunk 10 s1.val 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R7 : {v : ℕ // v = wideChunk 10 s1.val 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank1R8 : {v : ℕ // v = wideChunk 10 s1.val 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def wideBank1 : {v : List ℕ // v = spreadChunks 10 1 s1.val} :=
  ⟨[wideBank1R0.val, wideBank1R1.val, wideBank1R2.val, wideBank1R3.val, wideBank1R4.val, wideBank1R5.val, wideBank1R6.val, wideBank1R7.val, wideBank1R8.val], congrArg₂ List.cons wideBank1R0.property (congrArg₂ List.cons wideBank1R1.property (congrArg₂ List.cons wideBank1R2.property (congrArg₂ List.cons wideBank1R3.property (congrArg₂ List.cons wideBank1R4.property (congrArg₂ List.cons wideBank1R5.property (congrArg₂ List.cons wideBank1R6.property (congrArg₂ List.cons wideBank1R7.property (congrArg₂ List.cons wideBank1R8.property ((rfl : ([] : List ℕ) = []))))))))))⟩

end Even4AP.Q12Fac0A

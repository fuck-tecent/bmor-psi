import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntSpec
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Pack ChenRay.Rosser.Packed Finset

private lemma pk_tab_slot_eq (W : ℕ) : ∀ (n x : ℕ), x < 2 ^ (W * n) → pk W (tab (slot W x) n) = x
  | 0, x, hx => by simp at hx; simp [hx]
  | n + 1, x, hx => by
    rw [tab_succ, pk_cons]
    have h0 : slot W x 0 = x % 2 ^ W := by simp [slot]
    have hshift : ∀ k, slot W x (k + 1) = slot W (x / 2 ^ W) k := fun k => by
      simp only [slot, Nat.mul_succ, pow_add, mul_comm (2 ^ (W * k)) (2 ^ W),
        ← Nat.div_div_eq_div_mul]
    have hlt : x / 2 ^ W < 2 ^ (W * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add, ← Nat.mul_succ]
      simpa [Nat.add_comm] using hx
    rw [h0, tab_congr (fun k _ => hshift k), pk_tab_slot_eq W n (x / 2 ^ W) hlt,
      Nat.mod_add_div]

private lemma slot_lt_two_pow (W x k : ℕ) : slot W x k < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

private lemma pow10Int_real : ∀ k : ℕ, (pow10Int k : ℝ) = (10 : ℝ) ^ k
  | 0 => by simp [pow10Int]
  | k + 1 => by simp [pow10Int, pow10Int_real k, pow_succ, mul_comm]

private lemma sciDivNat_mem {x : ℝ} {a : SciHi} {d : ℕ} (hx0 : 0 ≤ x) (hd : 0 < d)
    (ha : SciHi.MemUpper x a) : SciHi.MemUpper (x / (d : ℝ)) (sciDivNat a d) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hd0b : (d == 0) = false := beq_false_of_ne (by omega)
  unfold sciDivNat
  by_cases hm0 : a.mant ≤ 0
  · have hm0b : bleInt a.mant 0 = true := by simp [bleInt_eq, hm0]
    simp only [hm0b, Bool.true_or, ↓reduceIte]
    have hmeq : a.mant = 0 := le_antisymm hm0 ha.1
    have hx_le : x ≤ 0 := by
      have := ha.2; unfold SciHi.val at this; rw [hmeq] at this; simpa using this
    exact ⟨le_rfl, by simp [SciHi.zero, SciHi.val]; exact div_nonpos_of_nonpos_of_nonneg hx_le hdR.le⟩
  · have hm0b : bleInt a.mant 0 = false := by simp [bleInt_eq, hm0]
    simp only [hm0b, hd0b, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    set k := decDigitsGo 24 d + 2
    refine SciHi.normPos_mem (div_nonneg hx0 hdR.le) _ _ ?_
    have hcd := le_ceilDiv_real (a.mant * pow10Int k) hdZ
    push_cast at hcd
    rw [pow10Int_real] at hcd
    have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
    have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
    have hzpow : (10 : ℝ) ^ (a.exp10 - (k : ℤ)) = (10 : ℝ) ^ a.exp10 / (10 : ℝ) ^ k := by
      rw [zpow_sub₀ h10_ne, zpow_natCast]
    have hmul := mul_le_mul_of_nonneg_right hcd (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (a.exp10 - (k : ℤ)))
    have hrew : (a.mant : ℝ) * (10 : ℝ) ^ k / (d : ℝ) * (10 : ℝ) ^ (a.exp10 - (k : ℤ)) = a.val / (d : ℝ) := by
      unfold SciHi.val; rw [hzpow]; field_simp [h10k_pos.ne', hdR.ne']
    rw [hrew] at hmul
    exact (div_le_div_of_nonneg_right ha.2 hdR.le).trans hmul

private lemma sciPowGo_mem :
    ∀ (f : ℕ) (acc base : SciHi) (a b : ℝ) (k : ℕ),
      0 ≤ a → 0 ≤ b → SciHi.MemUpper a acc → SciHi.MemUpper b base →
      k < 2 ^ f → SciHi.MemUpper (a * b ^ k) (sciPowGo f acc base k)
  | 0, acc, _, a, _, k, _, _, hacc, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa [sciPowGo] using hacc
  | f + 1, acc, base, a, b, k, ha0, hb0, hacc, hbase, hk => by
    unfold sciPowGo
    by_cases hk0 : k = 0
    · subst hk0; simp [hacc]
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hbb : SciHi.MemUpper (b * b) (base.mul base) := SciHi.mul_mem hb0 hb0 hbase hbase
      by_cases hodd : k % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hab : SciHi.MemUpper (a * b) (acc.mul base) := SciHi.mul_mem ha0 hb0 hacc hbase
        have hrec := sciPowGo_mem f (acc.mul base) (base.mul base) (a * b) (b * b) (k / 2)
          (mul_nonneg ha0 hb0) (mul_nonneg hb0 hb0) hab hbb hhalf
        have heq : a * b ^ k = (a * b) * (b * b) ^ (k / 2) := by
          have hk' : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [hk']
          rw [pow_add, pow_one, pow_mul, mul_pow]; ring
        rwa [heq]
      · have hne : (k % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hrec := sciPowGo_mem f acc (base.mul base) a (b * b) (k / 2)
          ha0 (mul_nonneg hb0 hb0) hacc hbb hhalf
        have heq : a * b ^ k = a * (b * b) ^ (k / 2) := by
          have hk' : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk']
          rw [pow_mul, sq]
        rwa [heq]

private lemma sciPow_mem {x : ℝ} {a : SciHi} {k : ℕ} (hx0 : 0 ≤ x) (ha : SciHi.MemUpper x a)
    (hk : k < 65536) : SciHi.MemUpper (x ^ k) (sciPow a k) := by
  have h := sciPowGo_mem 16 sciOne a 1 x k zero_le_one hx0 sciHi_one_mem ha (by omega)
  simpa [sciPow] using h

private lemma leNatDivPow2_sound {x : ℝ} {a : SciHi} {e s : ℕ}
    (ha : SciHi.MemUpper x a) (hok : leNatDivPow2 a e s = true) :
    x ≤ (e : ℝ) / (2 : ℝ) ^ s := by
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  unfold leNatDivPow2 at hok
  by_cases hm0 : a.mant ≤ 0
  · have hle : x ≤ 0 := by
      have := ha.2; unfold SciHi.val at this
      have hm_eq : a.mant = 0 := le_antisymm hm0 ha.1
      rw [hm_eq] at this; simpa using this
    exact hle.trans (div_nonneg (Nat.cast_nonneg e) hs_pos.le)
  · have hm0b : bleInt a.mant 0 = false := by simp [bleInt_eq, hm0]
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases he0 : 0 ≤ a.exp10
    · have he0b : bleInt 0 a.exp10 = true := by simp [bleInt_eq, he0]
      simp only [he0b, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at hok
      have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat * (2 : ℝ) ^ s ≤ (e : ℝ) := by
        have hcast : ((a.mant * pow10Int a.exp10.toNat * ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) ≤ (e : ℝ) := by
          exact_mod_cast hok
        push_cast at hcast; rw [pow10Int_real] at hcast; exact hcast
      have hexp : (10 : ℝ) ^ a.exp10 = (10 : ℝ) ^ a.exp10.toNat := by
        rw [← zpow_natCast]; congr 1; omega
      have hval : a.val * (2 : ℝ) ^ s ≤ (e : ℝ) := by
        unfold SciHi.val; rw [hexp]; exact h1
      exact ha.2.trans ((le_div_iff₀ hs_pos).mpr hval)
    · have he0b : bleInt 0 a.exp10 = false := by simp [bleInt_eq, he0]
      simp only [he0b, Bool.false_eq_true, ↓reduceIte] at hok
      set k := (-a.exp10).toNat
      have hk_eq : a.exp10 = -(k : ℤ) := by omega
      have hexp : (10 : ℝ) ^ a.exp10 = ((10 : ℝ) ^ k)⁻¹ := by
        rw [hk_eq, zpow_neg, zpow_natCast]
      have h10k : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
      by_cases hk80 : k ≤ 80
      · have hk80b : Nat.ble k 80 = true := Nat.ble_eq.mpr hk80
        simp only [hk80b, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at hok
        have h1 : (a.mant : ℝ) * (2 : ℝ) ^ s ≤ (e : ℝ) * (10 : ℝ) ^ k := by
          have hcast : ((a.mant * ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((e : ℤ) * pow10Int k : ℤ) : ℝ) := by
            exact_mod_cast hok
          push_cast at hcast; rw [pow10Int_real] at hcast; exact hcast
        have hval : a.val * (2 : ℝ) ^ s ≤ (e : ℝ) := by
          unfold SciHi.val; rw [hexp]
          have : (a.mant : ℝ) * ((10 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ s =
              ((a.mant : ℝ) * (2 : ℝ) ^ s) / (10 : ℝ) ^ k := by ring
          rw [this, div_le_iff₀ h10k]; exact h1
        exact ha.2.trans ((le_div_iff₀ hs_pos).mpr hval)
      · have hk80b : Nat.ble k 80 = false := Bool.eq_false_iff.mpr fun h => hk80 (Nat.ble_eq.mp h)
        simp only [hk80b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bleInt_eq, decide_eq_true_eq, Nat.ble_eq] at hok
        rcases hok with ⟨⟨hm_hi, he1⟩, hs200⟩
        have h2s_le : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ 200 := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hs200
        have h10_ge : (10 : ℝ) ^ 81 ≤ (10 : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 81 ≤ k)
        have hmant_le : (a.mant : ℝ) ≤ (SCI_HI : ℝ) := by exact_mod_cast hm_hi
        have he_ge : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        have hnum : (SCI_HI : ℝ) * (2 : ℝ) ^ 200 ≤ (10 : ℝ) ^ 81 := by
          unfold SCI_HI; norm_num
        have h1 : (a.mant : ℝ) * (2 : ℝ) ^ s ≤ (e : ℝ) * (10 : ℝ) ^ k := by
          calc (a.mant : ℝ) * (2 : ℝ) ^ s
              ≤ (SCI_HI : ℝ) * (2 : ℝ) ^ 200 := mul_le_mul hmant_le h2s_le hs_pos.le (by unfold SCI_HI; norm_num)
            _ ≤ (10 : ℝ) ^ 81 := hnum
            _ ≤ 1 * (10 : ℝ) ^ k := by linarith
            _ ≤ (e : ℝ) * (10 : ℝ) ^ k := mul_le_mul_of_nonneg_right he_ge h10k.le
        have hval : a.val * (2 : ℝ) ^ s ≤ (e : ℝ) := by
          unfold SciHi.val; rw [hexp]
          have : (a.mant : ℝ) * ((10 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ s =
              ((a.mant : ℝ) * (2 : ℝ) ^ s) / (10 : ℝ) ^ k := by ring
          rw [this, div_le_iff₀ h10k]; exact h1
        exact ha.2.trans ((le_div_iff₀ hs_pos).mpr hval)

private lemma invTwoPowSci_mem (s : ℕ) :
    SciHi.MemUpper ((1 : ℝ) / (2 : ℝ) ^ s) (invTwoPowSci s) := by
  unfold invTwoPowSci
  set p := s / 2 + 12
  have h2s_posZ : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos s
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h10p_pos : (0 : ℝ) < (10 : ℝ) ^ p := by positivity
  refine SciHi.normPos_mem (by positivity) _ _ ?_
  have hcd := le_ceilDiv_real (pow10Int p) h2s_posZ
  rw [pow10Int_real, Nat.cast_pow, Nat.cast_ofNat] at hcd
  rw [zpow_neg, zpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right hcd (inv_nonneg.mpr h10p_pos.le)
  have hrew : (10 : ℝ) ^ p / (2 : ℝ) ^ s * ((10 : ℝ) ^ p)⁻¹ = 1 / (2 : ℝ) ^ s := by
    field_simp [h10p_pos.ne', h2s_pos.ne']
  simpa [hrew] using hmul

private lemma ceilF_real_le_c (s : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (f k : ℝ) / (2 : ℝ) ^ s ≤ (ceilF s f k : ℝ) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [div_le_iff₀ h2]
  have hnat : f k ≤ ceilF s f k * 2 ^ s := by
    unfold ceilF
    have hp := Nat.two_pow_pos s
    have hdiv := Nat.div_add_mod (f k + (2 ^ s - 1)) (2 ^ s)
    have hmod := Nat.mod_lt (f k + (2 ^ s - 1)) hp
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

private lemma natChooseExact_eq_c : ∀ n k : ℕ, natChooseExact n k = Nat.choose n k
  | _, 0 => by simp [natChooseExact]
  | 0, k + 1 => by simp [natChooseExact]
  | n + 1, k + 1 => by
    unfold natChooseExact
    rw [natChooseExact_eq_c n k]
    have hmul : Nat.choose n k * (n + 1) = Nat.choose (n + 1) (k + 1) * (k + 1) := by
      have h := Nat.add_one_mul_choose_eq n k
      linarith
    rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private lemma buildCountRList_go_spec_c (bx : CoarsePrimeBin) {n : ℕ}
    (hn : SciHi.MemUpper (n : ℝ) bx.countSci) :
    ∀ (rem r : ℕ) (ch : SciHi), 1 ≤ r →
      SciHi.MemUpper ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) ch →
      let l := buildCountRList.go bx rem r ch
      l.length = rem ∧
      ∀ i < rem, SciHi.MemUpper (Nat.choose n (r + i) : ℝ) ((l.map Prod.snd).getD i SciHi.zero)
  | 0, _, _, _, _ => ⟨by simp [buildCountRList.go], fun _ hi => by omega⟩
  | rem + 1, r, ch, hr1, hch => by
    have hS := SCALE_real_pos
    have hrS : (0 : ℤ) < (r : ℤ) * SCALE := mul_pos (by exact_mod_cast hr1) SCALE_pos
    set chNext := (ch.mul bx.countSci).divPosLo ((r : ℤ) * SCALE)
    have hmul := SciHi.mul_mem (by positivity) (Nat.cast_nonneg n) hch hn
    have hdiv := SciHi.divPosLo_mem (by positivity) (bLo12 := (r : ℤ) * SCALE) hrS
      (by push_cast; rw [mul_div_cancel_right₀ _ hS.ne']) hmul
    have hpow_eq : ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) * (n : ℝ)) / (r : ℝ) =
        (n : ℝ) ^ r / (r.factorial : ℝ) := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hr_eq]
      have hne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hfne : (((r - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hfne]
    rw [hpow_eq] at hdiv
    have hrec := buildCountRList_go_spec_c bx hn rem (r + 1) chNext (by omega) (by simpa using hdiv)
    refine ⟨by unfold buildCountRList.go; simpa [chNext] using hrec.1, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [buildCountRList.go, List.map_cons, List.getD_cons_zero, Nat.add_zero]
      exact ⟨hdiv.1, (choose_le_pow_div_fact n r).trans hdiv.2⟩
    | succ i' =>
      simp only [buildCountRList.go, List.map_cons, List.getD_cons_succ, show r + (i' + 1) = (r + 1) + i' by omega]
      exact hrec.2 i' (by omega)

def DomC (step s sz num den N m : ℕ) (yt yf : ℕ → ℕ) : Prop :=
  let r : ℝ := (num : ℝ) / (den : ℝ)
  (∀ k < sz, r ^ k * (binRosserSupportCount false k (gridBinsSpec step m N) : ℝ) ≤
    (yt k : ℝ) / (2 : ℝ) ^ s) ∧
  (∀ k < sz, (∀ b ∈ gridBinsSpec step m N, b.2.1 ≤ k) →
    r ^ k * (binRosserSupportCount true k (gridBinsSpec step m N) : ℝ) ≤
    (yf k : ℝ) / (2 : ℝ) ^ s)

private lemma initOKGo_sound {W s num den : ℕ} {Y : ℕ × ℕ}
    (hden : 0 < den) :
    ∀ (rem k : ℕ) (p : SciHi),
      SciHi.MemUpper (((num : ℝ) / (den : ℝ)) ^ k) p →
      initOKGo W s (sciDivNat (SciHi.ofNat num) den) Y rem k p = true →
      ∀ j, k ≤ j → j < k + rem →
        ((num : ℝ) / (den : ℝ)) ^ j ≤ (slot W Y.1 j : ℝ) / (2 : ℝ) ^ s ∧
        ((num : ℝ) / (den : ℝ)) ^ j ≤ (slot W Y.2 j : ℝ) / (2 : ℝ) ^ s
  | 0, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, k, p, hp, hok, j, h1, h2 => by
    simp only [initOKGo, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨h1k, h2k⟩, hrest⟩
    by_cases hjk : j = k
    · subst hjk
      exact ⟨leNatDivPow2_sound hp h1k, leNatDivPow2_sound hp h2k⟩
    · have hrSci : SciHi.MemUpper ((num : ℝ) / (den : ℝ)) (sciDivNat (SciHi.ofNat num) den) :=
        sciDivNat_mem (Nat.cast_nonneg num) hden (SciHi.ofNat_mem num)
      have hp' : SciHi.MemUpper (((num : ℝ) / (den : ℝ)) ^ (k + 1))
          (p.mul (sciDivNat (SciHi.ofNat num) den)) := by
        rw [pow_succ]
        exact SciHi.mul_mem (by positivity) (by positivity) hp hrSci
      exact initOKGo_sound hden rem (k + 1) _ hp' hrest j (by omega) (by omega)

lemma domC_of_initOKC {step W sz s b num den : ℕ} {Y0 : ℕ × ℕ}
    (hW : 1 ≤ W) (hden : 0 < den) (hbW : b ≤ W) (N : ℕ)
    (hinit : initOKC W sz s b num den Y0 = true) :
    Y0 = (pk W (tab (slot W Y0.1) sz), pk W (tab (slot W Y0.2) sz)) ∧
    (∀ k < sz, slot W Y0.1 k < 2 ^ b ∧ slot W Y0.2 k < 2 ^ b) ∧
    DomC step s sz num den N 0 (slot W Y0.1) (slot W Y0.2) := by
  unfold initOKC at hinit
  simp only [Bool.and_eq_true, beq_iff_eq] at hinit
  rcases hinit with ⟨⟨⟨⟨hs1, hs2⟩, hf1⟩, hf2⟩, hgo⟩
  have hlt1 : Y0.1 < 2 ^ (W * sz) := by
    rw [Nat.shiftRight_eq_div_pow] at hs1
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hs1
  have hlt2 : Y0.2 < 2 ^ (W * sz) := by
    rw [Nat.shiftRight_eq_div_pow] at hs2
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hs2
  have hpk1 := pk_tab_slot_eq W sz Y0.1 hlt1
  have hpk2 := pk_tab_slot_eq W sz Y0.2 hlt2
  have hY0 : Y0 = (pk W (tab (slot W Y0.1) sz), pk W (tab (slot W Y0.2) sz)) :=
    Prod.ext hpk1.symm hpk2.symm
  rw [← hpk1] at hf1
  rw [← hpk2] at hf2
  have hfit : ∀ k < sz, slot W Y0.1 k < 2 ^ b ∧ slot W Y0.2 k < 2 ^ b := fun k hk =>
    ⟨fitsB_spec W sz b hW hbW (slot W Y0.1) (fun j _ => slot_lt_two_pow W Y0.1 j) hf1 k hk,
     fitsB_spec W sz b hW hbW (slot W Y0.2) (fun j _ => slot_lt_two_pow W Y0.2 j) hf2 k hk⟩
  have hbound := initOKGo_sound hden sz 0 sciOne (by simpa [sciOne] using sciHi_one_mem) hgo
  refine ⟨hY0, hfit, ?_, ?_⟩
  · intro k hk
    simpa [gridBinsSpec, binRosserSupportCount] using (hbound k (Nat.zero_le k) (by omega)).1
  · intro k hk _
    simpa [gridBinsSpec, binRosserSupportCount] using (hbound k (Nat.zero_le k) (by omega)).2

private lemma binOKCLoop_sound {s : ℕ} {rJ : SciHi} {rJR : ℝ}
    (hrJ0 : 0 ≤ rJR) (hrJ : SciHi.MemUpper rJR rJ) :
    ∀ (cs : List SciHi) (E : List ℕ) (rp : SciHi) (rpR : ℝ),
      0 ≤ rpR → SciHi.MemUpper rpR rp →
      binOKCLoop s rJ cs E rp = true →
      ∀ (i : ℕ) (x : ℝ), i < cs.length → 0 ≤ x →
        SciHi.MemUpper x (cs.getD i SciHi.zero) →
        x * (rpR * rJR ^ i) ≤ (E.getD i 0 : ℝ) / (2 : ℝ) ^ s
  | [], [], _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | [], _ :: _, _, _, _, _, hok, _, _, _, _, _ => by simp [binOKCLoop] at hok
  | _ :: _, [], _, _, _, _, hok, _, _, _, _, _ => by simp [binOKCLoop] at hok
  | c :: cs, e :: es, rp, rpR, hrp0, hrp, hok, i, x, hi, hx0, hxc => by
    simp only [binOKCLoop, Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, pow_zero, mul_one] at hxc ⊢
      exact leNatDivPow2_sound (SciHi.mul_mem hx0 hrp0 hxc hrp) hok.1
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getD_cons_succ] at hxc ⊢
      have hrp' := SciHi.mul_mem hrp0 hrJ0 hrp hrJ
      have hrec := binOKCLoop_sound hrJ0 hrJ cs es (rp.mul rJ) (rpR * rJR)
        (mul_nonneg hrp0 hrJ0) hrp' hok.2 i' x hi hx0 hxc
      have heq : x * (rpR * rJR ^ (i' + 1)) = x * ((rpR * rJR) * rJR ^ i') := by
        rw [pow_succ']; ring
      rwa [heq]

theorem outC_sound {sz s cost ma0 num den : ℕ} {P : Finset ℕ} {rest : List CoarseBinSpec}
    {E : List ℕ} {yt yf : ℕ → ℕ}
    (hvalid : ValidBinSpecs ((P, cost, ma0) :: rest))
    (hden : 0 < den)
    (h1cnt : ∀ k < sz, ((num : ℝ) / (den : ℝ)) ^ k * (binRosserSupportCount false k rest : ℝ) ≤
      (yt k : ℝ) / (2 : ℝ) ^ s)
    (h2cnt : ∀ k < sz, (∀ b ∈ rest, b.2.1 ≤ k) →
      ((num : ℝ) / (den : ℝ)) ^ k * (binRosserSupportCount true k rest : ℝ) ≤
      (yf k : ℝ) / (2 : ℝ) ^ s)
    (hE_le : ∀ r, 1 ≤ r → r ≤ min (ma0 + 1) ((sz - 1) / cost) →
      (Nat.choose P.card r : ℝ) * (((num : ℝ) / (den : ℝ)) ^ (r * cost)) ≤
        (E.getD (r - 1) 0 : ℝ) / (2 : ℝ) ^ s) :
    let r : ℝ := (num : ℝ) / (den : ℝ)
    (∀ k < sz, r ^ k * (binRosserSupportCount false k ((P, cost, ma0) :: rest) : ℝ) ≤
      (outC s 0 cost ma0 E yt yf k : ℝ) / (2 : ℝ) ^ s) ∧
    (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
      r ^ k * (binRosserSupportCount true k ((P, cost, ma0) :: rest) : ℝ) ≤
      (outC s 1 cost ma0 E yt yf k : ℝ) / (2 : ℝ) ^ s) := by
  intro r
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  rcases hvalid with ⟨_, hcost_pos, hma0_even, hrest_lt, _⟩
  have hout_of_num : ∀ (side k : ℕ) (x : ℝ),
      x ≤ (numCS s side cost ma0 E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) →
      x ≤ (outC s side cost ma0 E yt yf k : ℝ) / (2 : ℝ) ^ s := by
    intro side k x hx
    have h1 := div_le_div_of_nonneg_right (ceilF_real_le_c s (numCS s side cost ma0 E yt yf) k) h2s.le
    rw [div_div] at h1
    exact hx.trans h1
  refine ⟨?_, ?_⟩
  ·
    intro k hk
    refine hout_of_num 0 k _ ?_
    set M := maxAccAt false k cost ma0
    have hM_le : M ≤ ma0 := maxAccAt_le_false k cost ma0
    have hrec : binRosserSupportCount false k ((P, cost, ma0) :: rest) =
        binRosserSupportCount false k rest +
        ∑ i ∈ Finset.range M,
          Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest := by
      conv_lhs => unfold binRosserSupportCount
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Nat.choose_zero_right, one_mul, zero_mul, Nat.sub_zero, Bool.not_false]
      dsimp [M]; omega
    rw [hrec, Nat.cast_add, mul_add]
    have h0 : r ^ k * (binRosserSupportCount false k rest : ℝ) ≤
        ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have h1 := h1cnt k hk
      have hrew : ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = (yt k : ℝ) / (2 : ℝ) ^ s := by
        push_cast; field_simp [h2s.ne']
      rwa [hrew]
    have hsum : r ^ k * ((∑ i ∈ Finset.range M,
          Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest : ℕ) : ℝ) ≤
        ((∑ i ∈ Finset.range E.length, termSC 0 cost ma0 E yt yf i k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      have hpart : ∑ i ∈ Finset.range M,
          r ^ k * ((Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range M, (termSC 0 cost ma0 E yt yf i k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiM : i < M := Finset.mem_range.mp hi
        have hcond := (le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ i + 1)).mp (by omega : i + 1 ≤ M)
        have hima : i < ma0 := by omega
        have hsh : (i + 1) * cost ≤ k := by
          have h1 : (i + 1) * cost ≤ minCapCoarse 0 (i + 1) cost := by
            unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
            have : i + 1 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
            nlinarith
          omega
        have hi_lim : i + 1 ≤ min (ma0 + 1) ((sz - 1) / cost) := by
          refine le_min (by omega) ((Nat.le_div_iff_mul_le hcost_pos).mpr (by omega))
        have he_le := hE_le (i + 1) (by omega) hi_lim
        have hcnt_le : r ^ (k - (i + 1) * cost) *
            (binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest : ℝ) ≤
            (srcSC 0 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s := by
          unfold srcSC
          by_cases hodd : (i + 1) % 2 = 1
          · have hi2 : i % 2 = 0 := by omega
            simp only [hodd, hi2, beq_self_eq_true, ↓reduceIte]
            refine h2cnt (k - (i + 1) * cost) (by omega) fun b hb => ?_
            have hlt := (hrest_lt b hb).1
            have hmc_ge : (i + 2) * cost ≤ minCapCoarse 0 (i + 1) cost := by
              unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
              have : i + 2 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
              nlinarith
            have : (i + 2) * cost = (i + 1) * cost + cost := by ring
            omega
          · have hi2 : i % 2 ≠ 0 := by omega
            simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], hi2, Bool.false_eq_true, ↓reduceIte]
            exact h1cnt (k - (i + 1) * cost) (by omega)
        have hr_split : r ^ k = r ^ ((i + 1) * cost) * r ^ (k - (i + 1) * cost) := by
          rw [← pow_add, Nat.add_sub_of_le hsh]
        have hlhs : r ^ k * ((Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest : ℕ) : ℝ) =
            ((Nat.choose P.card (i + 1) : ℝ) * r ^ ((i + 1) * cost)) *
            (r ^ (k - (i + 1) * cost) *
              (binRosserSupportCount (if (i + 1) % 2 == 1 then true else false) (k - (i + 1) * cost) rest : ℝ)) := by
          rw [hr_split]; push_cast; ring
        rw [hlhs]
        have hmul := mul_le_mul he_le hcnt_le (by positivity) (by positivity)
        have hterm : termSC 0 cost ma0 E yt yf i k =
            E.getD i 0 * srcSC 0 i yt yf (k - (i + 1) * cost) := by
          unfold termSC shiftF; simp [hima, hcond.2, hsh]
        rw [hterm]
        have hrew : ((E.getD i 0 : ℝ) / (2 : ℝ) ^ s) *
            ((srcSC 0 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s) =
            ((E.getD i 0 * srcSC 0 i yt yf (k - (i + 1) * cost) : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
          push_cast; ring
        exact hmul.trans hrew.le
      refine hpart.trans ?_
      rw [Nat.cast_sum, Finset.sum_div]
      by_cases hMlen : M ≤ E.length
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun _ _ _ => by positivity
      · have hzero : ∀ i ∈ Finset.range M, i ∉ Finset.range E.length →
            (termSC 0 cost ma0 E yt yf i k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = 0 := by
          intro i _ hnot
          have hge : E.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
          have hgd : E.getD i 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
          unfold termSC; rw [hgd]; simp
        rw [← Finset.sum_subset (Finset.range_mono (by omega : E.length ≤ M)) hzero]
    have hnum_eq : (numCS s 0 cost ma0 E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) =
        ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) +
        ((∑ i ∈ Finset.range E.length, termSC 0 cost ma0 E yt yf i k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      unfold numCS yselC; simp only [↓reduceIte, Nat.cast_add, add_div]
    linarith
  ·
    intro k hk hk_all
    have hcost_le : cost ≤ k := hk_all (P, cost, ma0) (by simp)
    refine hout_of_num 1 k _ ?_
    set M := maxAccAt true k cost ma0
    have hM_le : M ≤ ma0 + 1 := maxAccAt_le_true k cost ma0
    have hrec : binRosserSupportCount true k ((P, cost, ma0) :: rest) =
        binRosserSupportCount true k rest +
        ∑ i ∈ Finset.range M,
          Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest := by
      conv_lhs => unfold binRosserSupportCount
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Nat.choose_zero_right, one_mul, zero_mul, Nat.sub_zero, Bool.not_true]
      dsimp [M]; omega
    rw [hrec, Nat.cast_add, mul_add]
    have h0 : r ^ k * (binRosserSupportCount true k rest : ℝ) ≤
        ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have h1 := h2cnt k hk (fun b hb => hk_all b (List.mem_cons_of_mem _ hb))
      have hrew : ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = (yf k : ℝ) / (2 : ℝ) ^ s := by
        push_cast; field_simp [h2s.ne']
      rwa [hrew]
    have hsum : r ^ k * ((∑ i ∈ Finset.range M,
          Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest : ℕ) : ℝ) ≤
        ((∑ i ∈ Finset.range E.length, termSC 1 cost ma0 E yt yf i k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      have hpart : ∑ i ∈ Finset.range M,
          r ^ k * ((Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range M, (termSC 1 cost ma0 E yt yf i k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiM : i < M := Finset.mem_range.mp hi
        have hcond := (le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ i + 1)).mp (by omega : i + 1 ≤ M)
        have hima : i < ma0 + 1 := by omega
        have hsh : (i + 1) * cost ≤ k := by
          have h1 : (i + 1) * cost ≤ minCapCoarse 1 (i + 1) cost := by
            unfold minCapCoarse
            by_cases hi0 : i = 0
            · subst hi0; simp
            · simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                Bool.false_eq_true, ↓reduceIte]
              have : i + 1 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
              nlinarith
          omega
        have hi_lim : i + 1 ≤ min (ma0 + 1) ((sz - 1) / cost) := by
          refine le_min (by omega) ((Nat.le_div_iff_mul_le hcost_pos).mpr (by omega))
        have he_le := hE_le (i + 1) (by omega) hi_lim
        have hcnt_le : r ^ (k - (i + 1) * cost) *
            (binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest : ℝ) ≤
            (srcSC 1 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s := by
          unfold srcSC
          by_cases hodd : (i + 1) % 2 = 1
          · have hi2 : i % 2 = 0 := by omega
            simp only [hodd, hi2, beq_self_eq_true, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
            exact h1cnt (k - (i + 1) * cost) (by omega)
          · have hi2 : i % 2 ≠ 0 := by omega
            have hi0 : i ≠ 0 := by omega
            simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], hi2, show (1 : ℕ) ≠ 0 by omega,
              Bool.false_eq_true, ↓reduceIte]
            refine h2cnt (k - (i + 1) * cost) (by omega) fun b hb => ?_
            have hlt := (hrest_lt b hb).1
            have hmc_ge : (i + 2) * cost ≤ minCapCoarse 1 (i + 1) cost := by
              unfold minCapCoarse
              simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                Bool.false_eq_true, ↓reduceIte]
              have : i + 2 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
              nlinarith
            have : (i + 2) * cost = (i + 1) * cost + cost := by ring
            omega
        have hr_split : r ^ k = r ^ ((i + 1) * cost) * r ^ (k - (i + 1) * cost) := by
          rw [← pow_add, Nat.add_sub_of_le hsh]
        have hlhs : r ^ k * ((Nat.choose P.card (i + 1) *
            binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest : ℕ) : ℝ) =
            ((Nat.choose P.card (i + 1) : ℝ) * r ^ ((i + 1) * cost)) *
            (r ^ (k - (i + 1) * cost) *
              (binRosserSupportCount (if (i + 1) % 2 == 1 then false else true) (k - (i + 1) * cost) rest : ℝ)) := by
          rw [hr_split]; push_cast; ring
        rw [hlhs]
        have hmul := mul_le_mul he_le hcnt_le (by positivity) (by positivity)
        have hterm : termSC 1 cost ma0 E yt yf i k =
            E.getD i 0 * srcSC 1 i yt yf (k - (i + 1) * cost) := by
          unfold termSC shiftF; simp [hima, hcond.2, hsh]
        rw [hterm]
        have hrew : ((E.getD i 0 : ℝ) / (2 : ℝ) ^ s) *
            ((srcSC 1 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s) =
            ((E.getD i 0 * srcSC 1 i yt yf (k - (i + 1) * cost) : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
          push_cast; ring
        exact hmul.trans hrew.le
      refine hpart.trans ?_
      rw [Nat.cast_sum, Finset.sum_div]
      by_cases hMlen : M ≤ E.length
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun _ _ _ => by positivity
      · have hzero : ∀ i ∈ Finset.range M, i ∉ Finset.range E.length →
            (termSC 1 cost ma0 E yt yf i k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = 0 := by
          intro i _ hnot
          have hge : E.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
          have hgd : E.getD i 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
          unfold termSC; rw [hgd]; simp
        rw [← Finset.sum_subset (Finset.range_mono (by omega : E.length ≤ M)) hzero]
    have hnum_eq : (numCS s 1 cost ma0 E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) =
        ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) +
        ((∑ i ∈ Finset.range E.length, termSC 1 cost ma0 E yt yf i k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      unfold numCS yselC; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.cast_add, add_div]
    linarith

theorem runC_dom
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {W sz s b num den : ℕ} (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W)
    (hden : 0 < den) (hsz_lt : sz ≤ 65536) (N : ℕ) :
    ∀ (m : ℕ) (B : List (List ℕ)) (yt yf : ℕ → ℕ) (Y : ℕ × ℕ),
      m + B.length ≤ g.maxBin → (m + B.length) * g.step ≤ 60000 →
      (∀ k < sz, yt k < 2 ^ b ∧ yf k < 2 ^ b) →
      DomC g.step s sz num den N m yt yf →
      binsOKC g sz s num den (m + 1) B = true →
      runC W sz s b (m + 1) B (pk W (tab yt sz), pk W (tab yf sz)) = some Y →
      ∃ yt' yf',
        Y = (pk W (tab yt' sz), pk W (tab yf' sz)) ∧
        (∀ k < sz, yt' k < 2 ^ b ∧ yf' k < 2 ^ b) ∧
        DomC g.step s sz num den N (m + B.length) yt' yf' := by
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m B; induction B generalizing m with
  | nil =>
    intro yt yf Y _ _ hy hdom _ hrun
    simp only [runC, Option.some.injEq] at hrun
    exact ⟨yt, yf, hrun.symm, hy, by simpa using hdom⟩
  | cons E bs ih =>
    intro yt yf Y hm_le hm60 hy hdom hbins hrun
    simp only [binsOKC, Bool.and_eq_true] at hbins
    obtain ⟨hE_ok, hbs_ok⟩ := hbins
    have hm1_le : m + 1 ≤ g.maxBin := by simp [List.length_cons] at hm_le; omega
    have hm1_60 : (m + 1) * g.step ≤ 60000 := by
      have : m + 1 ≤ m + (E :: bs).length := by simp
      exact (Nat.mul_le_mul_right g.step this).trans hm60
    unfold binOKC at hE_ok
    cases hget : g.bins.get (m + 1) with
    | none => simp [hget] at hE_ok
    | some bx =>
      simp only [hget] at hE_ok
      have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hm1_le hm1_60 hget
      have hgs := gridBinsSpec_valid hstep_ge2 (m + 1) N
      have hcard_sub : (gridBinPrimes g.step (m + 1) N).card ≤
          (binPrimes (if m + 1 == 1 then gridHeadCutoff g.step else m * g.step) ((m + 1) * g.step)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_subR : ((gridBinPrimes g.step (m + 1) N).card : ℝ) ≤
          ((binPrimes (if m + 1 == 1 then gridHeadCutoff g.step else m * g.step) ((m + 1) * g.step)).card : ℝ) := by
        exact_mod_cast hcard_sub
      have hcard_le8 : bx.hiInt ≤ 8 → (gridBinPrimes g.step (m + 1) N).card ≤ bx.knownCount := fun h8 =>
        hcard_sub.trans (hbin.2.2.2.1 (hbin.2.1 ▸ h8))
      have hcard_sci : SciHi.MemUpper ((gridBinPrimes g.step (m + 1) N).card : ℝ) bx.countSci :=
        ⟨hbin.2.2.2.2.1.1, hcard_subR.trans hbin.2.2.2.2.1.2⟩
      set ma0 := maxAcc0ForBin (m + 1)
      set maxR := if Nat.ble (ma0 + 1) ((sz - 1) / (m + 1)) then ma0 + 1 else (sz - 1) / (m + 1)
      set cs := (buildCountRList bx maxR).map Prod.snd
      have hmaxR_eq : maxR = min (ma0 + 1) ((sz - 1) / (m + 1)) := by
        dsimp [maxR]; split_ifs with h
        · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
        · have : ¬ (ma0 + 1 ≤ (sz - 1) / (m + 1)) := fun hle => h (Nat.ble_eq.mpr hle)
          exact (Nat.min_eq_right (by omega)).symm
      have hcs_prop : ∀ r, 1 ≤ r → r ≤ maxR →
          (r - 1 < cs.length ∧ SciHi.MemUpper (Nat.choose (gridBinPrimes g.step (m + 1) N).card r : ℝ)
            (cs.getD (r - 1) SciHi.zero)) ∨
          Nat.choose (gridBinPrimes g.step (m + 1) N).card r = 0 := by
        intro r hr1 hrm
        dsimp [cs]; unfold buildCountRList
        by_cases h8 : Nat.ble bx.hiInt 8 = true
        · simp only [h8, ↓reduceIte]
          have h8n : bx.hiInt ≤ 8 := Nat.ble_eq.mp h8
          set lim := if Nat.ble bx.knownCount maxR then bx.knownCount else maxR
          by_cases hrl : r ≤ lim
          · left
            refine ⟨by simp; omega, ?_⟩
            have hgetElem : ((List.range lim).map (fun i => (i + 1, SciHi.ofNat (natChooseExact bx.knownCount (i + 1))))).map Prod.snd
                = (List.range lim).map (fun i => SciHi.ofNat (natChooseExact bx.knownCount (i + 1))) := by
              rw [List.map_map]; rfl
            rw [hgetElem, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
            rw [show r - 1 + 1 = r by omega, natChooseExact_eq_c]
            have hch : (Nat.choose (gridBinPrimes g.step (m + 1) N).card r : ℝ) ≤
                (Nat.choose bx.knownCount r : ℝ) := by
              exact_mod_cast Nat.choose_le_choose r (hcard_le8 h8n)
            have hof := SciHi.ofNat_mem (Nat.choose bx.knownCount r)
            exact ⟨hof.1, hch.trans hof.2⟩
          · right
            have hgt : bx.knownCount < r := by dsimp [lim] at hrl; split_ifs at hrl <;> omega
            exact Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hcard_le8 h8n) hgt)
        · simp only [h8, Bool.false_eq_true, ↓reduceIte]
          have h1S : SciHi.MemUpper (((gridBinPrimes g.step (m + 1) N).card : ℝ) ^ (1 - 1) /
              ((1 - 1).factorial : ℝ)) ⟨SCALE, -10⟩ := by simpa using sciHi_one_mem
          have hgo := buildCountRList_go_spec_c bx hcard_sci maxR 1 ⟨SCALE, -10⟩ le_rfl h1S
          left
          refine ⟨by rw [List.length_map, hgo.1]; omega, ?_⟩
          have h2 := hgo.2 (r - 1) (by omega)
          rwa [show 1 + (r - 1) = r by omega] at h2
      cases E with
      | nil =>

        simp only [runC] at hrun
        have hcs_empty : cs = [] := by
          by_cases he : cs.isEmpty
          · exact List.isEmpty_iff.mp he
          · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              List.length_nil] at hE_ok
            have hlen0 : cs.length = 0 := hE_ok.1.symm
            exact List.eq_nil_of_length_eq_zero hlen0
        have hdom' : DomC g.step s sz num den N (m + 1) yt yf := by
          have hzero_choose : ∀ r, 1 ≤ r → r ≤ min (ma0 + 1) ((sz - 1) / (m + 1)) →
              Nat.choose (gridBinPrimes g.step (m + 1) N).card r = 0 := by
            intro r hr1 hrm
            rcases hcs_prop r hr1 (hmaxR_eq ▸ hrm) with ⟨hlt, _⟩ | h0
            · rw [hcs_empty] at hlt; simp at hlt
            · exact h0
          have hsame : ∀ (side : Bool) (k : ℕ), k < sz → (side = true → m + 1 ≤ k) →
              binRosserSupportCount side k (gridBinsSpec g.step (m + 1) N) =
              binRosserSupportCount side k (gridBinsSpec g.step m N) := by
            intro side k hk hsk
            conv_lhs => unfold gridBinsSpec binRosserSupportCount
            rw [Finset.sum_range_succ']
            simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              Nat.choose_zero_right, one_mul, zero_mul, Nat.sub_zero]
            have hsum0 : ∑ i ∈ Finset.range (maxAccAt side k (m + 1) ma0),
                Nat.choose (gridBinPrimes g.step (m + 1) N).card (i + 1) *
                binRosserSupportCount (if (i + 1) % 2 == 1 then !side else side) (k - (i + 1) * (m + 1))
                  (gridBinsSpec g.step m N) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hiM : i < maxAccAt side k (m + 1) ma0 := Finset.mem_range.mp hi
              have hsh : (i + 1) * (m + 1) ≤ k := by
                cases side with
                | false =>
                  have hma_ev : Even ma0 := (maxAcc0ForBin_even_ge2 _).1
                  have hiM' : i + 1 ≤ maxAccAt false k (m + 1) ma0 := by omega
                  have hc := ((le_maxAccAt_false_iff hma_ev (by omega : 1 ≤ i + 1)).mp hiM').2
                  have h1 : (i + 1) * (m + 1) ≤ minCapCoarse 0 (i + 1) (m + 1) := by
                    unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                    have : i + 1 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
                    nlinarith
                  omega
                | true =>
                  have hma_ev : Even ma0 := (maxAcc0ForBin_even_ge2 _).1
                  have hiM' : i + 1 ≤ maxAccAt true k (m + 1) ma0 := by omega
                  have hc := ((le_maxAccAt_true_iff hma_ev (hsk rfl) (by omega : 1 ≤ i + 1)).mp hiM').2
                  have h1 : (i + 1) * (m + 1) ≤ minCapCoarse 1 (i + 1) (m + 1) := by
                    unfold minCapCoarse
                    by_cases hi0 : i = 0
                    · subst hi0; simp
                    · simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                        Bool.false_eq_true, ↓reduceIte]
                      have : i + 1 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                      nlinarith
                  omega
              have hle_ma : i + 1 ≤ ma0 + 1 := by
                cases side with
                | false => have := maxAccAt_le_false k (m + 1) ma0; omega
                | true => have := maxAccAt_le_true k (m + 1) ma0; omega
              have hle_div : i + 1 ≤ (sz - 1) / (m + 1) :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              rw [hzero_choose (i + 1) (by omega) (le_min hle_ma hle_div), zero_mul]
            rw [hsum0, zero_add]
          exact ⟨fun k hk => by rw [hsame false k hk (by simp)]; exact hdom.1 k hk,
            fun k hk hall => by
              rw [hsame true k hk (fun _ => hall (gridBinPrimes g.step (m + 1) N, m + 1, maxAcc0ForBin (m + 1)) (by simp [gridBinsSpec]))]
              exact hdom.2 k hk (fun b hb => hall b (List.mem_cons_of_mem _ hb))⟩
        have hrec := ih (m + 1) yt yf Y
          (by simp [List.length_cons] at hm_le ⊢; omega)
          (by rw [show m + 1 + bs.length = m + ([] :: bs).length by simp; omega]; exact hm60)
          hy hdom' hbs_ok hrun
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec
      | cons e0 es =>
        have hcs_ne : cs.isEmpty = false := by
          by_contra h
          have h1 : cs.isEmpty = true := by cases hc : cs.isEmpty <;> simp_all
          simp [h1] at hE_ok
        simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hE_ok
        obtain ⟨_, hloop⟩ := hE_ok
        simp only [runC] at hrun
        set E := e0 :: es
        cases hchk : okC W s b E &&
            fitsB W sz b (stepC W sz s (m + 1) (maxAcc0ForBin (m + 1)) E (pk W (tab yt sz), pk W (tab yf sz))).1 &&
            fitsB W sz b (stepC W sz s (m + 1) (maxAcc0ForBin (m + 1)) E (pk W (tab yt sz), pk W (tab yf sz))).2 with
        | false => simp [hchk] at hrun
        | true =>
          simp only [hchk, ↓reduceIte] at hrun
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨⟨hok, hfit1⟩, hfit2⟩ := hchk
          obtain ⟨hstep_eq, hout_lt⟩ := stepC_spec W sz s b (m + 1) (maxAcc0ForBin (m + 1)) hW hsW hbW E hok yt yf hy
          rw [hstep_eq] at hfit1 hfit2 hrun
          have hy' : ∀ k < sz, outC s 0 (m + 1) (maxAcc0ForBin (m + 1)) E yt yf k < 2 ^ b ∧
              outC s 1 (m + 1) (maxAcc0ForBin (m + 1)) E yt yf k < 2 ^ b := fun k hk =>
            ⟨fitsB_spec W sz b hW hbW _ (hout_lt 0) hfit1 k hk,
             fitsB_spec W sz b hW hbW _ (hout_lt 1) hfit2 k hk⟩
          have hrSci : SciHi.MemUpper ((num : ℝ) / (den : ℝ)) (sciDivNat (SciHi.ofNat num) den) :=
            sciDivNat_mem (Nat.cast_nonneg num) hden (SciHi.ofNat_mem num)
          have hm1_lt : m + 1 < 65536 := by
            have : m + 1 ≤ (m + 1) * g.step := Nat.le_mul_of_pos_right _ (by omega)
            omega
          have hrJ : SciHi.MemUpper (((num : ℝ) / (den : ℝ)) ^ (m + 1))
              (sciPow (sciDivNat (SciHi.ofNat num) den) (m + 1)) :=
            sciPow_mem (by positivity) hrSci hm1_lt
          have hE_le : ∀ r, 1 ≤ r → r ≤ min (ma0 + 1) ((sz - 1) / (m + 1)) →
              (Nat.choose (gridBinPrimes g.step (m + 1) N).card r : ℝ) *
                (((num : ℝ) / (den : ℝ)) ^ (r * (m + 1))) ≤
                (E.getD (r - 1) 0 : ℝ) / (2 : ℝ) ^ s := by
            intro r hr1 hrm
            rcases hcs_prop r hr1 (hmaxR_eq ▸ hrm) with ⟨hlt, hmem⟩ | h0
            · have hb := binOKCLoop_sound (by positivity) hrJ cs E
                (sciPow (sciDivNat (SciHi.ofNat num) den) (m + 1))
                (((num : ℝ) / (den : ℝ)) ^ (m + 1)) (by positivity) hrJ hloop
                (r - 1) (Nat.choose (gridBinPrimes g.step (m + 1) N).card r : ℝ) hlt (by positivity) hmem
              have hpow : (((num : ℝ) / (den : ℝ)) ^ (m + 1) *
                  (((num : ℝ) / (den : ℝ)) ^ (m + 1)) ^ (r - 1)) =
                  ((num : ℝ) / (den : ℝ)) ^ (r * (m + 1)) := by
                rw [← pow_mul, ← pow_add, show m + 1 + (m + 1) * (r - 1) = r * (m + 1) by
                  have h1 : 1 + (r - 1) = r := by omega
                  calc m + 1 + (m + 1) * (r - 1) = (1 + (r - 1)) * (m + 1) := by ring
                    _ = r * (m + 1) := by rw [h1]]
              rwa [hpow] at hb
            · rw [h0, Nat.cast_zero, zero_mul]; positivity
          have hdom' : DomC g.step s sz num den N (m + 1)
              (outC s 0 (m + 1) ma0 E yt yf) (outC s 1 (m + 1) ma0 E yt yf) :=
            outC_sound hgs.1 hden hdom.1 hdom.2 hE_le
          have hrec := ih (m + 1) _ _ Y
            (by simp [List.length_cons] at hm_le ⊢; omega)
            (by rw [show m + 1 + bs.length = m + ((e0 :: es) :: bs).length by simp; omega]; exact hm60)
            hy' hdom' hbs_ok hrun
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

theorem cntSnapValid_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {W sz s num den m : ℕ} (hW : 1 ≤ W) (hsW : s ≤ W)
    (hnum : 0 < num) (hden : 0 < den) (hsz_lt : sz ≤ 65536)
    (N : ℕ) {Y0 Y1 : ℕ}
    (hm_le : m ≤ g.maxBin) (hm60 : m * g.step ≤ 60000)
    (hsnap : CntSnapValid g sz W s num den m (Y0, Y1)) :
    (∀ k < sz, SciHi.MemUpper (binRosserSupportCount false k (gridBinsSpec g.step m N) : ℝ)
      (decodeCntSlot W s num den Y0 k)) ∧
    (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
      SciHi.MemUpper (binRosserSupportCount true k (gridBinsSpec g.step m N) : ℝ)
      (decodeCntSlot W s num den Y1 k)) := by
  rcases hsnap with ⟨b, Yinit, B, hbW, hBlen, hinit_ok, hB_ok, hC_run⟩
  obtain ⟨hYinit_eq, hy0, hdom0⟩ := domC_of_initOKC (step := g.step) hW hden hbW N hinit_ok
  rw [hYinit_eq] at hC_run
  obtain ⟨yt', yf', hYeq, hy', hdom'⟩ := runC_dom hGRH hprimes hg hW hsW hbW hden hsz_lt N
    0 B (slot W Yinit.1) (slot W Yinit.2) (Y0, Y1)
    (by omega) (by simpa [hBlen] using hm60) hy0 hdom0 hB_ok hC_run
  simp only [Nat.zero_add, hBlen] at hdom'
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hY0_eq : Y0 = pk W (tab yt' sz) := congrArg Prod.fst hYeq
  have hY1_eq : Y1 = pk W (tab yf' sz) := congrArg Prod.snd hYeq
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hinvR : SciHi.MemUpper ((den : ℝ) / (num : ℝ)) (sciDivNat (SciHi.ofNat den) num) :=
    sciDivNat_mem (Nat.cast_nonneg den) hnum (SciHi.ofNat_mem den)
  have hdecode : ∀ (x k : ℕ) (v : ℝ), k < sz → 0 ≤ v →
      ((num : ℝ) / (den : ℝ)) ^ k * v ≤ (slot W x k : ℝ) / (2 : ℝ) ^ s →
      SciHi.MemUpper v (decodeCntSlot W s num den x k) := by
    intro x k v hk hv0 hle
    have hpow : SciHi.MemUpper (((den : ℝ) / (num : ℝ)) ^ k)
        (sciPow (sciDivNat (SciHi.ofNat den) num) k) :=
      sciPow_mem (by positivity) hinvR (by omega)
    have hfac := SciHi.mul_mem (by positivity) (by positivity) (invTwoPowSci_mem s) hpow
    have hfull := SciHi.mul_mem (Nat.cast_nonneg (slot W x k)) (by positivity)
      (SciHi.ofNat_mem (slot W x k)) hfac
    have hv_le : v ≤ (slot W x k : ℝ) * (1 / (2 : ℝ) ^ s * ((den : ℝ) / (num : ℝ)) ^ k) := by
      have hprod : ((num : ℝ) / (den : ℝ)) ^ k * ((den : ℝ) / (num : ℝ)) ^ k = 1 := by
        rw [← mul_pow]; field_simp [hnumR.ne', hdenR.ne']; rw [one_pow]
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((den : ℝ) / (num : ℝ)) ^ k)
      have hl : ((num : ℝ) / (den : ℝ)) ^ k * v * ((den : ℝ) / (num : ℝ)) ^ k = v := by
        calc ((num : ℝ) / (den : ℝ)) ^ k * v * ((den : ℝ) / (num : ℝ)) ^ k
            = (((num : ℝ) / (den : ℝ)) ^ k * ((den : ℝ) / (num : ℝ)) ^ k) * v := by ring
          _ = 1 * v := by rw [hprod]
          _ = v := one_mul v
      have hr : (slot W x k : ℝ) / (2 : ℝ) ^ s * ((den : ℝ) / (num : ℝ)) ^ k =
          (slot W x k : ℝ) * (1 / (2 : ℝ) ^ s * ((den : ℝ) / (num : ℝ)) ^ k) := by ring
      linarith
    exact ⟨hfull.1, hv_le.trans hfull.2⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    have hsl : slot W Y0 k = yt' k := by
      rw [hY0_eq]; exact pk_tab_slot W yt' sz (fun j hj => lt_of_lt_of_le (hy' j hj).1 hbw) k hk
    refine hdecode Y0 k _ hk (Nat.cast_nonneg _) ?_
    rw [hsl]; exact hdom'.1 k hk
  · intro k hk hall
    have hsl : slot W Y1 k = yf' k := by
      rw [hY1_eq]; exact pk_tab_slot W yf' sz (fun j hj => lt_of_lt_of_le (hy' j hj).2 hbw) k hk
    refine hdecode Y1 k _ hk (Nat.cast_nonneg _) ?_
    rw [hsl]; exact hdom'.2 k hk hall

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

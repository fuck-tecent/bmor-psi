import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Pointwise

noncomputable section
open Finset
namespace RadicalSieve

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {L : ℝ} {A T : Finset ι}


/-! All lengths are expressed in units of n/22. The cut at 14.5 leaves
room at the Type I upper endpoint. The comparison of complementary divisors
uses only the bounds on the total and the absence of a Type II divisor. -/
def border : ℝ := 700001/100000
def topCut : ℝ := 799999/100000
def tiny : ℝ := 9999/10000
def level : ℝ := 29/2

def sized (w : ι → ℝ) (A : Finset ι) : Prop :=
  22 - 1/1000000 ≤ mass w A ∧ mass w A ≤ 22 + 1/1000000

def accessible (w : ι → ℝ) (A : Finset ι) : Prop :=
  ∃ T ⊆ A, border ≤ mass w T ∧ mass w T ≤ topCut

def core (w : ι → ℝ) (T : Finset ι) := T.filter (fun x => tiny ≤ w x)

def amplitude (w : ι → ℝ) (T : Finset ι) : ℝ :=
  if mass w T < border then 1 else 1/2 - sign T * charge w border T

def coeff (w : ι → ℝ) (T : Finset ι) : ℝ :=
  if mass w T ≤ level then sign T * amplitude w (core w T) else 0

def sieve (w : ι → ℝ) (A : Finset ι) : ℝ := ∑ T ∈ A.powerset, coeff w T

theorem gap (ha : ¬accessible w A) (ht : T ⊆ A)
    (hl : border ≤ mass w T) : topCut < mass w T :=
  lt_of_not_ge (fun h => ha ⟨T,ht,hl,h⟩)

theorem flip_iff (hsize : sized w A) (ha : ¬accessible w A) (ht : T ⊆ A) :
    mass w T ≤ level ↔ border ≤ mass w (A \ T) := by
  have he := mass_sdiff w ht
  have hgap := gap ha (show A \ T ⊆ A from sdiff_subset)
  unfold sized at hsize
  constructor
  · unfold border level
    intro ht0
    linarith [hsize.1]
  · intro h
    have := hgap h
    unfold topCut at this
    unfold level
    linarith [hsize.2]

theorem toggle (hsize : sized w A) (ha : ¬accessible w A) (hw : ∀ x ∈ A, 0 ≤ w x)
    {x : ι} (hx : x ∈ A) (hl : w x < tiny) (ht : T ⊆ A.erase x) :
    coeff w (insert x T) = -coeff w T := by
  have hT : T ⊆ A := ht.trans (erase_subset x A)
  have hU : insert x T ⊆ A := insert_subset hx hT
  have hn : x ∉ T := fun h => notMem_erase _ _ (ht h)
  have he : mass w (insert x T) = w x + mass w T := sum_insert hn
  have hiff : mass w (insert x T) ≤ level ↔ mass w T ≤ level := by
    constructor
    · intro h
      linarith [hw x hx]
    · intro h
      apply (flip_iff hsize ha hU).mpr
      have hm := gap ha sdiff_subset ((flip_iff hsize ha hT).mp h)
      unfold tiny at hl
      unfold topCut at hm
      unfold border
      linarith [mass_sdiff w hT,mass_sdiff w hU]
  have hcore : core w (insert x T) = core w T := by
    ext y
    simp only [core,mem_filter,mem_insert]
    constructor
    · rintro ⟨rfl|h,h'⟩
      · exact (not_le.mpr hl h').elim
      · exact ⟨h,h'⟩
    exact fun h => ⟨Or.inr h.1,h.2⟩
  simp only [coeff,hiff,sign_insert hn,hcore,neg_mul]
  split <;> simp

theorem sifted_out (hsize : sized w A) (ha : ¬accessible w A) (hw : ∀ x ∈ A, 0 ≤ w x)
    {x : ι} (hx : x ∈ A) (hl : w x < tiny) : sieve w A = 0 := by
  rw [sieve,split_at hx]
  exact sum_eq_zero (fun T ht => by
    rw [toggle hsize ha hw hx hl (mem_powerset.mp ht),add_neg_cancel])

theorem full_weight (hsize : sized w A) (ha : ¬accessible w A)
    (hr : ∀ x ∈ A, tiny ≤ w x) (ht : T ⊆ A) :
    coeff w T = weight w border A T := by
  have hc : core w T = T := filter_eq_self.mpr (fun x hx => hr x (ht hx))
  rw [coeff,hc,amplitude,weight]
  by_cases h : mass w T < border
  · have he : mass w T ≤ level := by unfold border at h; unfold level; linarith
    rw [if_pos he,if_pos h,if_pos h,mul_one]
  rw [if_neg h,if_neg h]
  by_cases hf : mass w T ≤ level
  · rw [if_pos hf,if_neg (not_lt.mpr ((flip_iff hsize ha ht).mp hf))]
    rcases sign_unit T with he|he <;> rw [he] <;> ring
  rw [if_neg hf,if_pos (lt_of_not_ge (fun e => hf ((flip_iff hsize ha ht).mpr e)))]

theorem sieve_upper (hsize : sized w A) (ha : ¬accessible w A) (hw : ∀ x ∈ A, 0 ≤ w x) :
    sieve w A ≤ if A.card = 1 then 1 else 0 := by
  by_cases h : ∀ x ∈ A, tiny ≤ w x
  · have he : sieve w A = ∑ T ∈ A.powerset, weight w border A T :=
      sum_congr rfl fun _ ht => full_weight hsize ha h (mem_powerset.mp ht)
    rw [he]
    apply minorant (B:=topCut) (by unfold border; norm_num)
      (by unfold border topCut; norm_num) _ _ _ hw
    · intro x hx he
      have h₁ : border ≤ mass w {x} := by simpa [mass] using he
      simpa [mass] using (gap ha (singleton_subset_iff.mpr hx) h₁).le
    · unfold border
      linarith [hsize.1]
    · unfold border topCut
      linarith [hsize.2]
    · unfold border
      linarith [hsize.2]
  push Not at h
  obtain ⟨x,hx,hl⟩ := h
  rw [sifted_out hsize ha hw hx hl]
  split <;> norm_num

theorem alt_abs (w : ι → ℝ) (L : ℝ) (T : Finset ι) : |alt w L T| ≤ (2:ℝ)^T.card := by
  have hb : (low w L T).card ≤ 2^T.card := by
    rw [← card_powerset]
    exact card_le_card (filter_subset ..)
  unfold alt
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _U ∈ low w L T, (1:ℝ) := by
      apply sum_le_sum
      intro U _
      rcases sign_unit U with e|e <;> rw [e] <;> norm_num
    _ = ((low w L T).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hb

theorem card_core (hw : ∀ x ∈ T, 0 ≤ w x) (hm : mass w T ≤ level) :
    (core w T).card ≤ 14 := by
  have h : ((core w T).card:ℝ)*tiny ≤ mass w (core w T) := by
    simpa only [mass,sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=core w T) (f:=fun _ => tiny) (g:=w) (fun _ hx => (mem_filter.mp hx).2))
  have h' := h.trans ((mass_mono hw (filter_subset ..)).trans hm)
  unfold tiny level at h'
  by_contra! hbad
  have h15 : (15:ℝ) ≤ (core w T).card := by exact_mod_cast
    (show 15 ≤ (core w T).card by omega)
  linarith

theorem charge_abs (h : T.card ≤ 14) : |charge w L T| ≤ 16384 := by
  rw [abs_of_nonneg (charge_nonneg ..)]
  unfold charge
  split
  · exact max_le (by norm_num) (((le_abs_self _).trans (alt_abs w L T)).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans (by norm_num)))
  norm_num

theorem coeff_abs (hw : ∀ x ∈ T, 0 ≤ w x) : |coeff w T| ≤ 16385 := by
  unfold coeff
  split
  next h =>
    have hs (A : Finset ι) : |sign A| = 1 := by
      rcases sign_unit A with he|he <;> rw [he] <;> norm_num
    rw [abs_mul,hs,one_mul,amplitude]
    split
    · norm_num
    apply (abs_sub ..).trans
    rw [abs_mul,hs,one_mul,abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
    linarith [charge_abs (w:=w) (L:=border) (card_core hw h)]
  norm_num

theorem sieve_abs (hw : ∀ x ∈ A, 0 ≤ w x) :
    |sieve w A| ≤ 2^A.card * 16385 := by
  rw [sieve]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _T ∈ A.powerset, (16385:ℝ) := sum_le_sum fun T ht =>
      coeff_abs (fun x hx => hw x (mem_powerset.mp ht hx))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

end RadicalSieve
end

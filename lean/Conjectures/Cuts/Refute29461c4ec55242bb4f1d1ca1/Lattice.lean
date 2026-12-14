import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.AuditB

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Lattice.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## LatticeArithmetic -/

section

/-!
One multiplier works simultaneously for all phases with a common set of
near-integral multiples.  This replaces the separate choices of multipliers
for different relation rows in Section 7 of the manuscript.
-/
open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

theorem near_add {x y E F : ℝ} (hx : NearZ x E) (hy : NearZ y F) :
    NearZ (x+y) (E+F) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [Int.cast_add,show x+y-((a:ℝ)+b) = (x-a)+(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem near_int {x E : ℝ} (hx : NearZ x E) (u : ℤ) :
    NearZ (u*x) (|(u:ℝ)| * E) := by
  obtain ⟨m,hm⟩ := hx
  refine ⟨u*m,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

theorem near_shift {x E : ℝ} (hx : NearZ x E) (u : ℤ) : NearZ (x-u) E := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m-u,by rw [Int.cast_sub,sub_sub_sub_cancel_right]; exact hm⟩

theorem near_small {x E : ℝ} (hx : NearZ x E) (hs : |x| + E < 1) : |x| ≤ E := by
  obtain ⟨m,hm⟩ := hx
  have hm' : |(m:ℝ)| < 1 := by
    have ht := abs_sub x (x-(m:ℝ))
    rw [sub_sub_cancel] at ht
    linarith
  have h : |m| < (1:ℤ) := by exact_mod_cast hm'
  have h0 : m = 0 := by have := abs_lt.mp h; omega
  simpa only [h0,Int.cast_zero,sub_zero] using hm

theorem near_sum {ι : Type*} {s : Finset ι} {x e : ι → ℝ}
    (hx : ∀ i ∈ s, NearZ (x i) (e i)) : NearZ (∑ i ∈ s, x i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact near_add (hx i (mem_insert_self _ _)) (ih fun j hj => hx j (mem_insert_of_mem hj))

/-- Find a difference of good shifts at *any* prescribed spacing. -/
theorem progression_gap {s : Finset ℤ} {N D m : ℕ} (hn : 0 < N)
    (hs : s ⊆ side N) (hdens : N ≤ D*s.card)
    (hm : 0 < m) (hsize : 8*D*m ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 8*D ∧ ∃ i ∈ s, ∃ j ∈ s, i-j = (q:ℤ)*m := by
  let f (z : ℤ × ℕ) := z.1 + (z.2:ℤ)*m
  have hmap : Set.MapsTo f ↑(s ×ˢ range (8*D)) ↑(side (2*N)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hi' := mem_Icc.mp (hs hi)
    have hj' := (Nat.mul_le_mul_right m (mem_range.mp hj).le).trans hsize
    have hj'' : (j:ℤ)*m ≤ (N:ℤ) := by exact_mod_cast hj'
    have h0 : 0 ≤ (j:ℤ)*m := by positivity
    exact mem_Icc.mpr (by change _ ≤ i+(j:ℤ)*m ∧ i+(j:ℤ)*m ≤ _; omega)
  have hcard : (side (2*N)).card < (s ×ˢ range (8*D)).card := by
    rw [side_card,card_product,card_range]
    nlinarith
  obtain ⟨⟨i,l⟩,hil,⟨j,k⟩,hjk,hnq,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨hi,hl⟩ := mem_product.mp hil
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  have hl' := mem_range.mp hl
  have hk' := mem_range.mp hk
  change i+(l:ℤ)*m = j+(k:ℤ)*m at he
  rcases lt_trichotomy l k with h|h|h
  · exact ⟨k-l,by omega,by omega,i,hi,j,hj,by rw [Nat.cast_sub h.le,sub_mul]; linarith⟩
  · subst k
    exact (hnq (Prod.ext (by change i = j; linarith) rfl)).elim
  · exact ⟨l-k,by omega,by omega,j,hj,i,hi,by rw [Nat.cast_sub h.le,sub_mul]; linarith⟩

theorem phase_gap {s : Finset ℤ} {q m : ℕ} {x E : ℝ}
    (h : ∀ i ∈ s, NearZ (i*x) E)
    (hp : ∃ i ∈ s, ∃ j ∈ s, i-j = (q:ℤ)*m) : NearZ ((q:ℝ)*m*x) (2*E) := by
  obtain ⟨i,hi,j,hj,he⟩ := hp
  have hh := (h i hi).sub (h j hj)
  rw [← sub_mul,← Int.cast_sub,he,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← two_mul] at hh
  exact hh



theorem linear_step {s : Finset ℤ} {N D : ℕ} (hn : 0 < N)
    (hs : s ⊆ side N) (hdens : N ≤ D*s.card) (hd : 0 < D)
    {q : ℕ} (hq : q ≤ 8*D) {x E : ℝ} (he : 0 ≤ E)
    (hsmall : 1024*(D:ℝ)^2*E ≤ 1)
    (h : ∀ i ∈ s, NearZ (i*x) E) {a : ℤ} (ha : |(q:ℝ)*x-a| ≤ 2*E)
    (m : ℕ) (hm : 8*D*m ≤ N) :
    |(m:ℝ)*((q:ℝ)*x-a)| ≤ 16*D*E := by
  let ρ := (q:ℝ)*x-a
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hq' : (q:ℝ) ≤ 8*D := by exact_mod_cast hq
  have hde : E ≤ (D:ℝ)*E := by nlinarith
  have hde' : (D:ℝ)*E ≤ (D:ℝ)^2*E :=
    mul_le_mul_of_nonneg_right (by nlinarith) he
  induction m with
  | zero => simpa only [Nat.cast_zero,zero_mul,abs_zero] using
      (by positivity : (0:ℝ) ≤ 16*D*E)
  | succ m ih =>
    have hprev : |(m:ℝ)*ρ| ≤ 16*D*E := ih ((Nat.mul_le_mul_left _ (Nat.le_succ m)).trans hm)
    obtain ⟨l,hl,hl',hp⟩ := progression_gap hn hs hdens (Nat.succ_pos m) hm
    have hl1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    have hl2 : (l:ℝ) ≤ 8*D := by exact_mod_cast hl'
    have hu := (phase_gap h hp).scale hq'
    have hv : NearZ ((l:ℝ)*(((m+1:ℕ):ℝ)*ρ)) (16*D*E) := by
      have hh := near_shift hu ((l:ℤ)*((m+1:ℕ):ℤ)*a)
      rw [show (8:ℝ)*D*(2*E) = 16*D*E by ring] at hh
      convert hh using 1
      unfold ρ
      push_cast
      ring
    have hcur : |((m+1:ℕ):ℝ)*ρ| ≤ 18*D*E := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (abs_add_le _ _).trans
      change |(m:ℝ)*ρ| + |ρ| ≤ _
      change |ρ| ≤ 2*E at ha
      linarith
    have hv' := near_small hv (by
      rw [abs_mul,Nat.abs_cast]
      have htop := mul_le_mul hl2 hcur (abs_nonneg _) (by positivity)
      linarith only [htop,hde',hsmall])
    rw [abs_mul,Nat.abs_cast] at hv'
    exact (le_mul_of_one_le_left (abs_nonneg _) hl1).trans hv'

/-- A single short multiplier works for *every* phase with the same good set. -/
theorem simultaneous_linear {s : Finset ℤ} {N D : ℕ} (hs : s ⊆ side N)
    (hdens : N ≤ D*s.card) (hd : 0 < D) (hn : 16*D ≤ N)
    {E : ℝ} (he : 0 ≤ E) (hsmall : 1024*(D:ℝ)^2*E ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 8*D ∧ ∀ x : ℝ,
    (∀ i ∈ s, NearZ (i*x) E) → NearZ (q*x) (256*(D:ℝ)^2*E/N) := by
  have hn0 : 0 < N := by omega
  obtain ⟨q,hq,hq',hg⟩ := progression_gap hn0 hs hdens (by decide : 0 < 1) (by omega)
  refine ⟨q,hq,hq',?_⟩
  intro x h
  have hu := phase_gap h hg
  rw [Nat.cast_one,mul_one] at hu
  obtain ⟨a,ha⟩ := hu
  let m := N/(8*D)
  have hm : 8*D*m ≤ N := Nat.mul_div_le _ _
  have hm' : N ≤ 16*D*m := by
    have hmod := Nat.mod_add_div N (8*D)
    have hlt := Nat.mod_lt N (by omega : 0 < 8*D)
    unfold m
    nlinarith
  have h₁ := linear_step hn0 hs hdens hd hq' he hsmall h ha m hm
  have h₂ : (N:ℝ) ≤ 16*D*m := by exact_mod_cast hm'
  rw [abs_mul,Nat.abs_cast] at h₁
  refine ⟨a,?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 16*D)).trans_eq (by ring)


/-- If every consecutive multiple up to L is close to integral, division by L
    costs nothing since the nearest integer cannot change between steps. -/
theorem consecutive_linear {x E : ℝ} {L : ℕ} (hl : 0 < L)
    (he : 0 ≤ E) (hs : 3*E < 1) (h : ∀ k : ℕ, k ≤ L → NearZ (k*x) E) :
    NearZ x (E/L) := by
  obtain ⟨a,ha⟩ := h 1 hl
  rw [Nat.cast_one,one_mul] at ha
  have hlin (m : ℕ) (hm : m ≤ L) : |(m:ℝ)*(x-a)| ≤ E := by
    induction m with
    | zero => simpa using he
    | succ m ih =>
      have ht := near_shift (h _ hm) (((m+1:ℕ):ℤ)*a)
      rw [Int.cast_mul,Int.cast_natCast,← mul_sub] at ht
      apply near_small ht
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [ih (by omega),ha,abs_add_le ((m:ℝ)*(x-a)) (x-a),hs]
  have hL := hlin L le_rfl
  rw [abs_mul,Nat.abs_cast,mul_comm] at hL
  exact ⟨a,(le_div_iff₀ (by positivity)).mpr hL⟩

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeCharacter -/

section

/-! Approximate characters evaluated on a short generating set. -/
open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

theorem iterations {F : ℤ → ℝ} {h : ℤ} {x E : ℝ} (h0 : F 0 = 0)
    (step : ∀ n : ℤ, NearZ (F (n+h)-F n-x) E) (k : ℕ) :
    NearZ (F ((k:ℤ)*h) - k*x) (k*E) := by
  induction k with
  | zero => exact ⟨0,by simp [h0]⟩
  | succ k ih =>
    have ht := near_add (step ((k:ℤ)*h)) ih
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
    convert ht using 1 <;> ring

theorem fit_character {F : ℤ → ℝ} {b : ℕ} (hb : 0 < b) {E : ℝ} (he : 0 ≤ E)
    (h0 : F 0 = 0) (hper : ∀ n, F n = F (n % (b:ℤ)))
    (step : ∀ n : ℤ, NearZ (F (n+1)-F n-F 1) E) :
    ∃ m : ℤ, ∀ n : ℤ, NearZ (F n-n*((m:ℝ)/b)) (2*b*E) := by
  have hb' : 0 < (b:ℝ) := by positivity
  have hr : F (b:ℤ) = 0 := by rw [hper]; simp [h0]
  obtain ⟨a,ha⟩ := iterations h0 step b
  rw [mul_one,hr,zero_sub,← neg_add',abs_neg] at ha
  let m := -a
  let c := (m:ℝ)/b
  have hc : |F 1-c| ≤ E := by
    apply le_of_mul_le_mul_left _ hb'
    rw [← abs_of_pos hb',← abs_mul]
    rw [abs_of_pos hb',mul_sub]
    unfold c m
    rw [mul_div_cancel₀ _ hb'.ne',Int.cast_neg,sub_neg_eq_add]
    exact ha
  have hi (j : ℕ) (hj : j ≤ b) : NearZ (F (j:ℤ)-j*c) (2*b*E) := by
    have h₁ := iterations h0 step j
    rw [mul_one] at h₁
    have h₂ : NearZ ((j:ℝ)*(F 1-c)) (j*E) := by
      refine ⟨0,?_⟩
      rw [Int.cast_zero,sub_zero,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    have h₃ := near_add h₁ h₂
    rw [show F (j:ℤ)-(j:ℝ)*F 1+j*(F 1-c) = F (j:ℤ)-j*c by ring] at h₃
    refine h₃.mono ?_
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ b) he]
  refine ⟨m,?_⟩
  intro n
  let j := (n % (b:ℤ)).toNat
  have hr₁ := Int.emod_nonneg n (by omega : (b:ℤ) ≠ 0)
  have hr₂ := Int.emod_lt_of_pos n (show 0 < (b:ℤ) by omega)
  have hj : (j:ℤ) = n % (b:ℤ) := Int.toNat_of_nonneg hr₁
  have hdiv : (n:ℝ) = j + (b:ℝ)*((n/(b:ℤ):ℤ):ℝ) := by
    exact_mod_cast (show n = (j:ℤ) + (b:ℤ)*(n/(b:ℤ)) by
      rw [hj,Int.emod_add_mul_ediv])
  have hv := near_shift (hi j (by omega)) ((n/(b:ℤ))*m)
  rw [hper n,← hj,hdiv]
  convert hv using 1
  unfold c
  rw [Int.cast_mul]
  field_simp
  ring

theorem short_increments {F : ℤ → ℝ} {b R : ℕ} (hb : 0 < b) (hR : 0 < R)
    {E : ℝ} (he : 0 ≤ E) (h0 : F 0 = 0) {u : ℤ} {x : ℝ}
    (step : ∀ n : ℤ, ∀ l : ℕ, l ≤ R → NearZ (F (n+l*u)-F n-l*x) E)
    (k : ℕ) (hk : k ≤ b*R) :
    NearZ (F ((k:ℤ)*u)-k*x) (2*b*E) := by
  let i := k/R
  let j := k % R
  have hi : i ≤ b := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self _ _).trans hk) hR
  have hj : j ≤ R := (Nat.mod_lt k hR).le
  have heq : k = i*R+j := (Nat.div_add_mod' k R).symm
  have h₁ := iterations h0 (fun n => step n R le_rfl) i
  have h₂ := step ((i:ℤ)*((R:ℤ)*u)) j hj
  have h₃ := near_add h₂ h₁
  have hl : E + (i:ℝ)*E ≤ 2*b*E := by
    have hh : (1:ℝ) + i ≤ 2*b := by exact_mod_cast (show 1+i ≤ 2*b by omega)
    linarith only [mul_le_mul_of_nonneg_right hh he]
  rw [heq]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  convert h₃.mono hl using 1
  ring

theorem fit_coordinate {F : ℤ → ℝ} {b R : ℕ} (hb : 0 < b) (hR : 0 < R)
    {E : ℝ} (he : 0 ≤ E) (hs : 32*b*E ≤ 1) (h0 : F 0 = 0) {u : ℤ} {x c : ℝ}
    (hfit : ∀ n : ℤ, NearZ (F n-n*c) (2*b*E))
    (step : ∀ n : ℤ, ∀ l : ℕ, l ≤ R → NearZ (F (n+l*u)-F n-l*x) E) :
    NearZ (x-u*c) (4*E/R) := by
  have hmul (k : ℕ) (hk : k ≤ b*R) : NearZ ((k:ℝ)*(x-u*c)) (4*b*E) := by
    have h := (hfit ((k:ℤ)*u)).sub (short_increments hb hR he h0 step k hk)
    rw [Int.cast_mul,Int.cast_natCast] at h
    convert h using 1 <;> ring
  have hp : 3*(4*(b:ℝ)*E) < 1 := by linarith
  have h := consecutive_linear (Nat.mul_pos hb hR) (by positivity) hp hmul
  rw [Nat.cast_mul,show 4*(b:ℝ)*E/(b*R) = 4*E/R by field_simp] at h
  exact h

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeRelation -/

section

/-! Replacement for the small lattice rows and index calculation in Q8. -/
open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {ι : Type*} [Fintype ι]

def dot (v t : ι → ℤ) := ∑ i, v i * t i
def form (v : ι → ℤ) (x : ι → ℝ) := ∑ i, (v i:ℝ) * x i

def Covers (a : ℤ) (g R : ℕ) (t : ι → ℤ) : Prop :=
  ∀ r : ℤ, ∃ v : ι → ℤ, (∀ i, |v i| ≤ (g:ℤ)*R) ∧ a ∣ dot v t - g*r

theorem dot_cast (v t : ι → ℤ) :
    (dot v t:ℝ) = form v (fun i => (t i:ℝ)) := by
  simp only [dot,form,Int.cast_sum,Int.cast_mul]

theorem anchor_size {a l : ℤ} (ha : a ≠ 0) {v t : ι → ℤ} {B W : ℝ}
    (hb : 0 ≤ B) (hv : ∀ i, |(v i:ℝ)| ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ W * |(a:ℝ)|)
    (hl : dot v t = a*l) :
    |(l:ℝ)| ≤ Fintype.card ι * B * W := by
  have hh : |(dot v t:ℝ)| ≤ ∑ _i : ι, B*(W * |(a:ℝ)|) := by
    rw [dot_cast,form]
    exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hv i) (ht i) (abs_nonneg _) hb
  rw [hl,Int.cast_mul,abs_mul,sum_const,card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (by exact_mod_cast ha : (a:ℝ) ≠ 0))
  exact hh.trans_eq (by ring)


def relative (a : ℤ) (t : ι → ℤ) (θ₀ : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  θ i - (t i:ℝ)*(θ₀/a)

theorem relation_error {a r : ℤ} (ha : a ≠ 0) {v t : ι → ℤ} {B W E : ℝ}
    (hb : 0 ≤ B) (hw : 1 ≤ W) (he : 0 ≤ E)
    (hv : ∀ i, |(v i:ℝ)| ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ W * |(a:ℝ)|)
    (hd : a ∣ dot v t) {φ θ₀ : ℝ} {θ : ι → ℝ}
    (h0 : NearZ (a*φ-r*θ₀) E) (h : ∀ i, NearZ (t i*φ-r*θ i) E) :
    NearZ (r * form v (relative a t θ₀ θ)) (2 * Fintype.card ι * B * W * E) := by
  obtain ⟨l,hl⟩ := hd
  have hl' := anchor_size ha hb hv ht hl
  have hsum : NearZ (∑ i, (v i:ℝ)*((t i:ℝ)*φ-r*θ i)) (∑ _i : ι, B*E) :=
    near_sum fun i _ => (near_int (h i) (v i)).mono (mul_le_mul_of_nonneg_right (hv i) he)
  have hgap := (near_int h0 l).sub hsum
  have hest : |(l:ℝ)| * E + ∑ _i : ι, B*E ≤ 2*Fintype.card ι * B * W * E := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hs : (Fintype.card ι:ℝ)*B ≤ Fintype.card ι*B*W :=
      le_mul_of_one_le_right (by positivity) hw
    linarith only [mul_le_mul_of_nonneg_right hl' he,mul_le_mul_of_nonneg_right hs he]
  convert hgap.mono hest using 1
  have hdot : (∑ i, (v i:ℝ)*t i) = a*(l:ℝ) := by
    rw [← Int.cast_mul,← hl,dot_cast]; rfl
  have h1 : (∑ i, (v i:ℝ)*((t i:ℝ)*φ-r*θ i)) =
      a*(l:ℝ)*φ-r*form v θ := by
    rw [← hdot,form,sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : form v (relative a t θ₀ θ) = form v θ - l*θ₀ := by
    have hr : (l:ℝ)*θ₀ = (∑ i, (v i:ℝ)*t i)*(θ₀/a) := by
      rw [hdot]
      have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
      field_simp
    rw [form,form,hr,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold relative; ring
  rw [h1,h2]
  ring

theorem canonical_reps {a : ℤ} {g R : ℕ} {t : ι → ℤ} (hcov : Covers a g R t) :
    ∃ v : ℤ → ι → ℤ, v 0 = 0 ∧ (∀ r, v r = v (r % (a.natAbs:ℤ))) ∧
      (∀ r i, |v r i| ≤ (g:ℤ)*R) ∧ (∀ r, a ∣ dot (v r) t - g*r) := by
  unfold Covers at hcov
  choose z hz using hcov
  let b : ℤ := a.natAbs
  let v := fun r : ℤ => if r % b = 0 then (0 : ι → ℤ) else z (r % b)
  refine ⟨v,?_,?_,?_,?_⟩
  · simp [v]
  · intro r
    simp only [v,b,Int.emod_emod]
  · intro r i
    unfold v
    split
    · simp; positivity
    · exact (hz _).1 _
  · intro r
    have hu : a ∣ r-r % b := by
      have hab : a ∣ b := by unfold b; rw [Int.natCast_natAbs]; exact self_dvd_abs _
      have he : r-r % b = b*(r/b) := by have := Int.emod_add_mul_ediv r b; omega
      rw [he]
      exact dvd_mul_of_dvd_left hab _
    have ht : a ∣ dot (v r) t - g*(r % b) := by
      unfold v
      split
      · rename_i hh
        simp [hh,dot]
      · exact (hz _).2
    have hfin := dvd_sub ht (dvd_mul_of_dvd_right hu (g:ℤ))
    rwa [show dot (v r) t - g*(r % b) - g*(r-r % b) = dot (v r) t - g*r by ring] at hfin

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeAlignment -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {ι : Type*} [Fintype ι]

theorem shift_relation {a : ℤ} {t : ι → ℤ} {x : ι → ℝ} {E : ℝ} {g R : ℕ}
    (fit : ∀ v : ι → ℤ, (∀ i, |v i| ≤ 3*(g:ℤ)*R) → a ∣ dot v t → NearZ (form v x) E)
    {v : ℤ → ι → ℤ} (hbound : ∀ r i, |v r i| ≤ (g:ℤ)*R)
    (hres : ∀ r, a ∣ dot (v r) t - g*r) (n l : ℤ) {z : ι → ℤ}
    (hz : ∀ i, |z i| ≤ (g:ℤ)*R) (hmod : a ∣ dot z t - g*l) :
    NearZ (form (v (n+l)) x - form (v n) x - form z x) E := by
  let w := fun i => v (n+l) i - v n i - z i
  have hb (i : ι) : |w i| ≤ 3*(g:ℤ)*R := by
    unfold w
    apply (abs_sub _ _).trans
    exact (add_le_add ((abs_sub _ _).trans (add_le_add (hbound _ _) (hbound _ _))) (hz _)).trans_eq
      (by ring)
  have hd : a ∣ dot w t := by
    have he : dot w t = (dot (v (n+l)) t - g*(n+l)) - (dot (v n) t - g*n) -
        (dot z t-g*l) := by
      simp only [dot,w,sub_mul,sum_sub_distrib]
      ring
    rw [he]
    exact dvd_sub (dvd_sub (hres _) (hres _)) hmod
  have h := fit w hb hd
  simpa only [form,w,Int.cast_sub,sub_mul,sum_sub_distrib] using h

theorem align_form {a : ℤ} (ha : a ≠ 0) {t : ι → ℤ} {x : ι → ℝ} {E : ℝ}
    {g R : ℕ} (hR : 0 < R) (hcov : Covers a g R t)
    (he : 0 ≤ E) (hs : 32*|(a:ℝ)| * E ≤ 1)
    (fit : ∀ v : ι → ℤ, (∀ i, |v i| ≤ 3*(g:ℤ)*R) → a ∣ dot v t → NearZ (form v x) E) :
    ∃ c : ℝ, NearZ ((a:ℝ)*c) 0 ∧ ∀ i, NearZ ((g:ℝ)*x i - (t i:ℝ)*c) (4*E/R) := by
  classical
  obtain ⟨v,hzero,hper,hbound,hres⟩ := canonical_reps hcov
  let F := fun n : ℤ => form (v n) x
  have h0 : F 0 = 0 := by simp [F,hzero,form]
  have hp : ∀ n, F n = F (n % (a.natAbs:ℤ)) := fun n => congrArg (fun z => form z x) (hper n)
  have hadd (n : ℤ) : NearZ (F (n+1)-F n-F 1) E :=
    shift_relation fit hbound hres n 1 (hbound 1) (hres 1)
  have hb : 0 < a.natAbs := by omega
  have hb' : (a.natAbs:ℝ) = |(a:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hs' : 32*(a.natAbs:ℝ)*E ≤ 1 := by rwa [hb']
  obtain ⟨m,hm⟩ := fit_character hb he h0 hp hadd
  let c := (m:ℝ)/a.natAbs
  refine ⟨c,?_,?_⟩
  · have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    unfold c
    rw [hb']
    rcases lt_or_gt_of_ne ha' with h|h
    · refine ⟨-m,?_⟩
      rw [abs_of_neg h,Int.cast_neg,div_neg,mul_neg,mul_div_cancel₀ _ ha',sub_self,abs_zero]
    · refine ⟨m,?_⟩
      rw [abs_of_pos h,mul_div_cancel₀ _ ha',sub_self,abs_zero]
  · intro i
    apply fit_coordinate hb hR he hs' h0 hm
    intro n l hl
    let z := fun j => if j = i then (g:ℤ)*l else 0
    have hz (j : ι) : |z j| ≤ (g:ℤ)*R := by
      unfold z
      split
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
      · rw [abs_zero]; positivity
    have hmod : a ∣ dot z t - g*((l:ℤ)*t i) := by
      simp [dot,z,ite_mul,mul_assoc]
    have h := shift_relation fit hbound hres n _ hz hmod
    have hform : form z x = l*((g:ℝ)*x i) := by
      simp [form,z,ite_mul]
      ring
    rw [hform] at h
    exact h

def rawError (ι : Type*) [Fintype ι] (g R : ℕ) (W E : ℝ) :=
  6 * (Fintype.card ι:ℝ) * g * R * W * E

def preciseError (ι : Type*) [Fintype ι] (N D g R : ℕ) (W E : ℝ) :=
  256 * (D:ℝ)^2 * rawError ι g R W E / N

/-- Aligned tuple, at the required inverse-product precision. The large
anchor need not be positive. Dot products in Covers are integral. -/
theorem align_tuple {N D g R : ℕ} {a : ℤ} {t : ι → ℤ} {θ₀ : ℝ} {θ : ι → ℝ}
    {W E : ℝ} {s : Finset ℤ} (hd : 0 < D) (hn : 16*D ≤ N)
    (hg : 0 < g) (hR : 0 < R) (ha : a ≠ 0)
    (ht : ∀ i, |(t i:ℝ)| ≤ W * |(a:ℝ)|) (hw : 1 ≤ W) (he : 0 ≤ E)
    (hs : s ⊆ side N) (hdens : N ≤ D*s.card)
    (hinc : ∀ r ∈ s, ∃ φ : ℝ, NearZ (a*φ-r*θ₀) E ∧ ∀ i, NearZ (t i*φ-r*θ i) E)
    (hcov : Covers a g R t)
    (hsmall : 1024*(D:ℝ)^2*rawError ι g R W E ≤ 1)
    (hprec : 32*|(a:ℝ)| * preciseError ι N D g R W E ≤ 1) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ 8*D*g ∧ ∃ α : ℝ, NearZ (Q*θ₀-α*a) 0 ∧
      ∀ i, NearZ (Q*θ i-α*t i) (4*preciseError ι N D g R W E / R) := by
  have hw' : 0 ≤ W := by linarith
  have hp : 0 ≤ rawError ι g R W E := by unfold rawError; positivity
  obtain ⟨q,hq,hq',hqfit⟩ := simultaneous_linear hs hdens hd hn hp hsmall
  let β := relative a t θ₀ θ
  let x := fun i => (q:ℝ)*β i
  let δ := preciseError ι N D g R W E
  have hδ : 0 ≤ δ := by unfold δ preciseError; positivity
  have hfit (v : ι → ℤ) (hv : ∀ i, |v i| ≤ 3*(g:ℤ)*R) (hrel : a ∣ dot v t) :
      NearZ (form v x) δ := by
    have hlin (r : ℤ) (hr : r ∈ s) : NearZ ((r:ℝ)*form v β) (rawError ι g R W E) := by
      obtain ⟨φ,h0,h⟩ := hinc r hr
      have hv' (i : ι) : |(v i:ℝ)| ≤ 3*(g:ℝ)*R := by exact_mod_cast hv i
      refine (relation_error ha (by positivity) hw he hv' ht hrel h0 h).mono ?_
      exact le_of_eq (by unfold rawError; ring)
    have hform : form v x = (q:ℝ)*form v β := by
      rw [form,form,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold x; ring
    rw [hform]
    exact hqfit _ hlin
  obtain ⟨c,hc,hc'⟩ := align_form ha hR hcov hδ hprec hfit
  let α := (q:ℝ)*g*(θ₀/a)+c
  refine ⟨q*g,Nat.mul_pos hq hg,Nat.mul_le_mul_right _ hq',α,?_,?_⟩
  · have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    have h : ((q*g:ℕ):ℝ)*θ₀-α*a = (-1:ℤ)*((a:ℝ)*c) := by
      unfold α
      push_cast
      field_simp
      ring
    rw [h]
    simpa only [mul_zero] using near_int hc (-1)
  · intro i
    convert hc' i using 1
    unfold x β relative α
    push_cast
    ring

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeFourier -/

section

/-!
Fourier control of the missing residues among bounded sums of arbitrary
integer step vectors. The pair-counting identity avoids any assumption
that the frequencies remaining after previous selections are uniform.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Lattice

def series {ι : Type*} (s : Finset ι) (f : ι → ℤ) (z : ℂ) :=
  ∑ i ∈ s, z ^ f i

theorem root_pair {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : z ∈ grid b) (r t : ℤ) :
    z^r*conj (z^t) = z^(r-t) := by
  have h : z^t*conj (z^t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,grid_unit hb hz]
    simp
  calc
    _ = z^(r-t)*(z^t*conj (z^t)) := by
      rw [← mul_assoc,← zpow_add₀ (grid_ne hb hz),sub_add_cancel]
    _ = _ := by rw [h,mul_one]

theorem series_pairs {ι : Type*} (s : Finset ι) (f : ι → ℤ) {b : ℕ} (hb : 0 < b)
    (u : ℤ) :
    ∑ z ∈ grid b, z^(-u)*((‖series s f z‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if (b:ℤ) ∣ f i - f j - u then (b:ℂ) else 0 := by
  have he (z : ℂ) (hz : z ∈ grid b) :
      z^(-u)*((‖series s f z‖^2:ℝ):ℂ) = ∑ i ∈ s, ∑ j ∈ s, z^(f i - f j - u) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,series,map_sum,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [root_pair hb hz,← zpow_add₀ (grid_ne hb hz),neg_add_eq_sub]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => grid_ortho hb _

theorem represented {ι : Type*} {s : Finset ι} {f : ι → ℤ} {b : ℕ} (hb : 0 < b)
    (h : ∑ z ∈ nontrivialGrid b, ‖series s f z‖^2 < (s.card:ℝ)^2) (u : ℤ) :
    ∃ i ∈ s, ∃ j ∈ s, (b:ℤ) ∣ f i - f j - u := by
  by_contra! hn
  let g := fun z : ℂ => z^(-u)*((‖series s f z‖^2:ℝ):ℂ)
  have hz : ∑ z ∈ grid b, g z = 0 := by
    unfold g
    rw [series_pairs s f hb u]
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => ite_eq_right (hn i hi j hj)
  have h1 : g 1 = ((s.card:ℝ)^2:ℝ) := by simp [g,series]
  have h2 : ∑ z ∈ nontrivialGrid b, g z = -g 1 := by
    apply eq_neg_of_add_eq_zero_left
    exact (sum_erase_add _ g (grid_one hb)).trans hz
  have ht := norm_sum_le (nontrivialGrid b) g
  rw [h2,norm_neg,h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  refine h.not_ge (ht.trans (sum_le_sum ?_))
  intro z hz'
  unfold g
  rw [norm_mul,
    norm_zpow,grid_unit hb (mem_erase.mp hz').2,one_zpow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

def kernel (R : ℕ) (z : ℂ) := ‖∑ j ∈ range R, z^j‖^2

theorem congruent_count {R b : ℕ} (_hb : 0 < b) (i : ℕ) :
    ((range R).filter (fun j : ℕ => (b:ℤ) ∣ (i:ℤ)-j-0)).card ≤ R/b+1 := by
  let s := (range R).filter (fun j : ℕ => (b:ℤ) ∣ (i:ℤ)-j-0)
  have hmap : Set.MapsTo (fun j => j/b) ↑s ↑(range (R/b+1)) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
  have hinj : Set.InjOn (fun j => j/b) ↑s := by
    intro j hj k hk h
    have hd := dvd_sub (mem_filter.mp hk).2 (mem_filter.mp hj).2
    rw [show ((i:ℤ)-k-0) - (i-j-0) = j-k by ring] at hd
    have hmod : k % b = j % b := Nat.modEq_iff_dvd.mpr hd
    change j/b = k/b at h
    have hj' := Nat.mod_add_div j b
    have hk' := Nat.mod_add_div k b
    rw [h,← hmod] at hj'
    exact hj'.symm.trans hk'
  exact (card_le_card_of_injOn _ hmap hinj).trans_eq (card_range _)

theorem kernel_grid {b : ℕ} (hb : 0 < b) (R : ℕ) :
    ∑ z ∈ grid b, kernel R z ≤ (R:ℝ)*(R+b) := by
  have he :
      ∑ z ∈ grid b, kernel R z =
        ∑ i ∈ range R, ∑ j ∈ range R, if (b:ℤ) ∣ (i:ℤ)-j-0 then (b:ℝ) else 0 := by
    apply Complex.ofReal_injective
    have h := series_pairs (range R) (fun i => (i:ℤ)) hb 0
    simpa only [kernel,series,neg_zero,zpow_zero,one_mul,zpow_natCast,Complex.ofReal_sum,
      Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_zero] using h
  rw [he]
  trans ∑ _i ∈ range R, ((R:ℝ)+b)
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hl : (R/b+1)*b ≤ R+b := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self R b
      omega
    exact_mod_cast (Nat.mul_le_mul_right b (congruent_count (R:=R) hb i)).trans hl
  · rw [sum_const,nsmul_eq_mul,card_range]

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeLift -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

theorem quotient_inj {h H : ℕ} {x y : ℤ}
    (hx : x ∈ side H) (hy : y ∈ side H) (hdiv : (h:ℤ) ∣ x-y)
    (he : (x+H).toNat/h = (y+H).toNat/h) : x=y := by
  have h₁ := mem_Icc.mp hx
  have h₂ := mem_Icc.mp hy
  have hd : (h:ℤ) ∣ ((x+H).toNat:ℤ) - ((y+H).toNat:ℤ) := by
    rwa [show ((x+H).toNat:ℤ) - ((y+H).toNat:ℤ) = x-y by omega]
  have hmod : (y+H).toNat % h = (x+H).toNat % h := Nat.modEq_iff_dvd.mpr hd
  have he' := Nat.mod_add_div (x+H).toNat h
  rw [he,← hmod,Nat.mod_add_div] at he'
  omega

theorem lift_grid {H h : ℕ} (hh : 0 < h) {z : ℂ} (hz : IsPrimitiveRoot z h)
    (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ x ∈ side H, f (z^x) ≤ ((2*H/h+1:ℕ):ℝ) * ∑ w ∈ grid h, f w := by
  classical
  let p := fun x : ℤ => (z^x,(x+H).toNat/h)
  let A := grid h ×ˢ range (2*H/h+1)
  have hmap : Set.MapsTo p ↑(side H) ↑A := by
    intro x hx
    have hx' := mem_Icc.mp hx
    refine mem_product.mpr ⟨(grid_mem hh).mpr ?_,mem_range.mpr ?_⟩
    · change (z^x)^h = 1
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hz.pow_eq_one,one_zpow]
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (show (x+H).toNat ≤ 2*H by omega))
  have hne := grid_ne hh ((grid_mem hh).mpr hz.pow_eq_one)
  have hi : Set.InjOn p ↑(side H) := by
    intro x hx y hy he
    have hpow : z^x = z^y := congrArg Prod.fst he
    have hd := (hz.zpow_eq_one_iff_dvd (x-y)).mp (by
      rw [zpow_sub₀ hne,hpow,div_self (zpow_ne_zero _ hne)])
    exact quotient_inj hx hy hd (congrArg Prod.snd he)
  let g := fun w : ℂ × ℕ => f w.1
  have he : ∑ x ∈ side H, f (z^x) = ∑ w ∈ (side H).image p, g w := (sum_image (f := g) hi).symm
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap)
    (fun _ _ _ => hf _)).trans ?_
  unfold A
  rw [sum_product]
  exact le_of_eq (by simp only [sum_const,nsmul_eq_mul,card_range,← mul_sum])

theorem kernel_side {H h : ℕ} (hh : 0 < h) (hh' : h ≤ H) {z : ℂ}
    (hz : IsPrimitiveRoot z h) (R : ℕ) :
    ∑ x ∈ side H, kernel R (z^x) ≤ (3*(H:ℝ)/h) * ((R:ℝ)*(R+h)) := by
  have hp : 0 < (h:ℝ) := by positivity
  apply (lift_grid (H:=H) hh hz (kernel R) (fun _ => sq_nonneg _)).trans
  have hl : ((2*H/h+1:ℕ):ℝ) ≤ 3*H/h := by
    rw [le_div_iff₀ hp]
    exact_mod_cast (show (2*H/h+1)*h ≤ 3*H by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (2*H) h
      omega)
  exact mul_le_mul hl (kernel_grid hh R)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem kernel_basic {z : ℂ} (hz : ‖z‖ = 1) (R : ℕ) : kernel R z ≤ (R:ℝ)^2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  simp only [norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,le_refl]

theorem kernel_short {h : ℕ} (hh : 0 < h) {z : ℂ} (hz : z^h = 1) (hne : z ≠ 1)
    (R : ℕ) : kernel R z ≤ (h:ℝ)^2 := by
  have hu := grid_unit hh ((grid_mem hh).mpr hz)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have hl := partial_period hh hz hne R
  rw [Fin.sum_univ_eq_sum_range (fun i => z^(i+1))] at hl
  simp_rw [pow_succ] at hl
  rwa [← sum_mul,norm_mul,hu,mul_one] at hl

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeProduct -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

variable {ι : Type*} [Fintype ι]

def steps (u : ℤ) (x : ι → ℤ) : Option ι → ℤ
  | none => u
  | some i => x i

def dotNat (v : ι → ℕ) (t : ι → ℤ) := ∑ i, (v i:ℤ) * t i

omit [Fintype ι] in
theorem char_product {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (v : ι → ℕ) (t : ι → ℤ) :
    z^(∑ i ∈ s, (v i:ℤ)*t i) = ∏ i ∈ s, (z^t i)^(v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,zpow_add₀ hz,ih,mul_comm (v i:ℤ),zpow_mul,zpow_natCast]

def factor (R : ℕ) (u : ℤ) (x : ι → ℤ) (z : ℂ) :=
  kernel R (z^u) * ∏ i, kernel R (z^(x i))

theorem factor_nonneg (R : ℕ) (u : ℤ) (x : ι → ℤ) (z : ℂ) :
    0 ≤ factor R u x z :=
  mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)

variable [DecidableEq ι]

def family (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℕ) :=
  Fintype.piFinset (fun _ : ι => range R)

theorem family_card (R : ℕ) : (family ι R).card = R^(Fintype.card ι) := by
  simp [family]

theorem product_series {z : ℂ} (hz : z ≠ 0) (t : ι → ℤ) (R : ℕ) :
    series (family ι R) (fun v => dotNat v t) z =
      ∏ i, ∑ j ∈ range R, (z^t i)^j := by
  simp only [series,dotNat,char_product hz,family]
  exact sum_prod_piFinset _ (fun i j => (z^t i)^j)

theorem factor_series {z : ℂ} (hz : z ≠ 0) (u : ℤ) (x : ι → ℤ) (R : ℕ) :
    ‖series (family (Option ι) R) (fun v => dotNat v (steps u x)) z‖^2 =
      factor R u x z := by
  rw [product_series hz,Fintype.prod_option,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
  rfl

theorem factor_total (R H : ℕ) (u : ℤ) (z : ℂ) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => side H), factor R u x z =
      kernel R (z^u) * (∑ t ∈ side H, kernel R (z^t))^(Fintype.card ι) := by
  unfold factor
  rw [← mul_sum,sum_prod_piFinset (side H) (fun _ : ι => fun t => kernel R (z^t)),
    prod_const,card_univ]

theorem cover_from_mass {R b g : ℕ} (hb : 0 < b) (hg : 0 < g) {a u : ℤ}
    (ha : a ∣ (g:ℤ)*b) {x : ι → ℤ}
    (h : ∑ z ∈ nontrivialGrid b, factor R u x z <
      (R:ℝ)^2 * ((R:ℝ)^2)^(Fintype.card ι)) :
    Covers a g R (steps ((g:ℤ)*u) x) := by
  let A := family (Option ι) R
  let f := fun v : Option ι → ℕ => dotNat v (steps u x)
  have h' : ∑ z ∈ nontrivialGrid b, ‖series A f z‖^2 < (A.card:ℝ)^2 := by
    have hcard : (A.card:ℝ)^2 = (R:ℝ)^2 * ((R:ℝ)^2)^(Fintype.card ι) := by
      rw [show A.card = _ from family_card R,Fintype.card_option,Nat.cast_pow,
        pow_succ (R:ℝ) (Fintype.card ι),mul_pow,← pow_mul,mul_comm (Fintype.card ι),pow_mul,mul_comm]
    rw [hcard]
    refine lt_of_eq_of_lt ?_ h
    exact sum_congr rfl fun z hz => factor_series (grid_ne hb (mem_erase.mp hz).2) u x R
  intro r
  obtain ⟨v,hv,w,hw,he⟩ := represented hb h' r
  let m := fun i => (v i:ℤ)-w i
  let z := fun i => steps (m none) (fun j => (g:ℤ)*m (some j)) i
  have hl (i : Option ι) : |m i| ≤ (R:ℤ) := by
    have hi := mem_range.mp (Fintype.mem_piFinset.mp hv i)
    have hj := mem_range.mp (Fintype.mem_piFinset.mp hw i)
    unfold m
    exact abs_le.mpr (by omega)
  refine ⟨z,?_,?_⟩
  · intro i
    cases i with
    | none =>
      exact (hl _).trans (le_mul_of_one_le_left (by positivity) (by omega))
    | some i =>
      change |(g:ℤ)*m (some i)| ≤ _
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hl _) (by positivity)
  · have heq : dot z (steps ((g:ℤ)*u) x) - g*r = g*(f v - f w - r) := by
      unfold dot f dotNat
      rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
      simp only [z,m,steps]
      rw [show ((v none:ℤ)*u + ∑ i, (v (some i):ℤ)*x i) -
          ((w none:ℤ)*u + ∑ i, (w (some i):ℤ)*x i) =
          ((v none:ℤ)-w none)*u + ∑ i, ((v (some i):ℤ)-w (some i))*x i by
            simp only [sub_mul,sum_sub_distrib]
            ring]
      rw [mul_sub,mul_add,mul_sum]
      simp only [mul_assoc]
      ring
    rw [heq]
    exact ha.trans (mul_dvd_mul_left _ he)

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeMass -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

def totalWeight (R d : ℕ) : ℝ := (R:ℝ)^2 * ((R:ℝ)^2)^d
def reference (H R d : ℕ) : ℝ := totalWeight R d * (6*(H:ℝ))^d

theorem total_pos {R : ℕ} (hr : 0 < R) (d : ℕ) : 0 < totalWeight R d := by
  unfold totalWeight
  positivity

theorem reference_nonneg (H R d : ℕ) : 0 ≤ reference H R d := by
  unfold reference totalWeight
  positivity

theorem unit_nontrivial {b : ℕ} (hb : 0 < b) {u : ℤ} (hu : IsCoprime (b:ℤ) u)
    {z : ℂ} (hz : z ∈ nontrivialGrid b) : z^u ≠ 1 := by
  obtain ⟨hne,hz'⟩ := mem_erase.mp hz
  obtain ⟨s,t,h⟩ := hu
  intro he
  apply hne
  calc
    z = z^(s*(b:ℤ)+t*u) := by rw [h,zpow_one]
    _ = 1 := by
      rw [zpow_add₀ (grid_ne hb hz'),mul_comm s,mul_comm t,zpow_mul,zpow_mul,
        zpow_natCast,(grid_mem hb).mp hz',he,one_zpow,one_zpow,one_mul]

theorem kernel_side_bounded {H R h s : ℕ} (hh : 0 < h) (hH : h ≤ H) {z : ℂ}
    (hz : IsPrimitiveRoot z h) (hs : 0 < s) (hh' : s ≤ h) (hr : s ≤ R) :
    ∑ x ∈ side H, kernel R (z^x) ≤ 6*(H:ℝ)*R^2/s := by
  apply (kernel_side hh hH hz R).trans
  have hs' : 0 < (s:ℝ) := by positivity
  have hp : 0 < (h:ℝ) := by positivity
  have hsum : ((R:ℝ)+h)*s ≤ 2*R*h := by
    have h1 : (s:ℝ) ≤ h := by exact_mod_cast hh'
    have h2 : (s:ℝ) ≤ R := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hp hs']
  linarith only [mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (H:ℝ)*R by positivity),hsum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mass_one {H R b : ℕ} (hb : 0 < b) (hH : b ≤ H) (hr : 0 < R)
    {u : ℤ} (hu : IsCoprime (b:ℤ) u) {z : ℂ} (hz : z ∈ nontrivialGrid b)
    (hd : 3 ≤ Fintype.card ι) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => side H), factor R u x z ≤
      reference H R (Fintype.card ι) / (R:ℝ)^(Fintype.card ι) +
      ∑ h ∈ Icc 1 R, if orderOf z = h then
        reference H R (Fintype.card ι) / ((R:ℝ)^2*h) else 0 := by
  let d := Fintype.card ι
  let h := orderOf z
  have hz' := (mem_erase.mp hz).2
  have hzb : z^b = 1 := (grid_mem hb).mp hz'
  have hdv : h ∣ b := orderOf_dvd_of_pow_eq_one hzb
  have hh : 0 < h := Nat.pos_of_dvd_of_pos hdv hb
  have hh' : h ≤ H := (Nat.le_of_dvd hb hdv).trans hH
  have hzp : IsPrimitiveRoot z h := IsPrimitiveRoot.orderOf z
  rw [factor_total]
  have hkernel : 0 ≤ ∑ t ∈ side H, kernel R (z^t) := sum_nonneg fun _ _ => sq_nonneg _
  have hr' : 0 < (R:ℝ) := by positivity
  have hp : 0 < (h:ℝ) := by positivity
  by_cases hs : h ≤ R
  · apply le_add_of_nonneg_of_le (div_nonneg (reference_nonneg _ _ _) (by positivity))
    rw [sum_eq_single_of_mem h (mem_Icc.mpr ⟨hh,hs⟩),ite_eq_left (show orderOf z = h from rfl)]
    · have hzpow : (z^u)^h = 1 := by
        rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hzp.pow_eq_one,one_zpow]
      have h₁ := kernel_short hh hzpow (unit_nontrivial hb hu hz) R
      have h₂ := kernel_side_bounded hh hh' hzp hh le_rfl hs
      refine (mul_le_mul h₁ (pow_le_pow_left₀ hkernel h₂ d) (by positivity) (sq_nonneg _)).trans ?_
      have hc : (h:ℝ)^3 ≤ (h:ℝ)^d := pow_le_pow_right₀ (by exact_mod_cast hh) hd
      change (h:ℝ)^2 * (6*H*R^2/h)^d ≤ reference H R d / ((R:ℝ)^2*h)
      rw [div_pow,mul_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      unfold reference totalWeight
      have hmul := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ (R:ℝ)^2 * ((R:ℝ)^2)^d * (6*(H:ℝ))^d by positivity)
      linarith only [hmul]
    · exact fun k _ hk => ite_eq_right (Ne.symm hk)
  · have he : 0 ≤ ∑ h ∈ Icc 1 R, if orderOf z = h then
        reference H R (Fintype.card ι) / ((R:ℝ)^2*h) else 0 :=
      sum_nonneg fun _ _ => ite_nonneg (div_nonneg (reference_nonneg _ _ _) (by positivity)) le_rfl
    apply le_add_of_le_of_nonneg _ he
    have h₁ := kernel_basic (show ‖z^u‖ = 1 by
      rw [norm_zpow,grid_unit hb hz',one_zpow]) R
    have h₂ := kernel_side_bounded hh hh' hzp hr (le_of_not_ge hs) le_rfl
    refine (mul_le_mul h₁ (pow_le_pow_left₀ hkernel h₂ d) (by positivity) (sq_nonneg _)).trans ?_
    exact le_of_eq (by unfold reference totalWeight d; rw [div_pow,mul_pow]; ring)

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeCount -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

theorem coeff_order {b l : ℕ} (hl : 0 < l) {A : ℝ} (ha : 0 ≤ A) :
    (∑ z ∈ nontrivialGrid b, if orderOf z = l then A/l else 0) ≤ A := by
  classical
  let s := (nontrivialGrid b).filter (fun z => orderOf z = l)
  have hs : s ⊆ grid l := by
    intro z hz
    apply (grid_mem hl).mpr
    rw [← (mem_filter.mp hz).2,pow_orderOf_eq_one]
  have hcard : (s.card:ℝ) ≤ l := Nat.cast_le.mpr ((card_le_card hs).trans_eq (grid_card hl))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ A/l)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem order_sum {b R d : ℕ} (hr : 0 < R) (hb : 0 < b)
    (hsize : b*R ≤ R^d) {A : ℝ} (ha : 0 ≤ A) :
    (∑ z ∈ nontrivialGrid b, (A/(R:ℝ)^d + ∑ l ∈ Icc 1 R, if orderOf z = l then
      A/((R:ℝ)^2*l) else 0)) ≤ 2*A/R := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have hr' : 0 < (R:ℝ) := by positivity
  have h1 : ((nontrivialGrid b).card:ℝ) * (A/(R:ℝ)^d) ≤ A/R := by
    have hcard : (nontrivialGrid b).card ≤ b := (card_le_card
      (erase_subset _ _)).trans_eq (grid_card hb)
    have hle : ((nontrivialGrid b).card:ℝ)*R ≤ (R:ℝ)^d :=
      by exact_mod_cast (Nat.mul_le_mul_right R hcard).trans hsize
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hr']
    linarith only [mul_le_mul_of_nonneg_left hle ha]
  have h₂ (l : ℕ) (hl : l ∈ Icc 1 R) :
      (∑ z ∈ nontrivialGrid b, if orderOf z = l then A/((R:ℝ)^2*l) else 0) ≤ A/(R:ℝ)^2 := by
    simp only [div_mul_eq_div_div]
    exact coeff_order (mem_Icc.mp hl).1 (by positivity)
  have hs := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hs
  have h3 : (R:ℝ)*(A/(R:ℝ)^2) = A/R := by field_simp
  rw [h3] at hs
  exact (add_le_add h1 hs).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem total_mass {H R b : ℕ} (hb : 0 < b) (hH : b ≤ H) (hr : 0 < R)
    {u : ℤ} (hu : IsCoprime (b:ℤ) u)
    (hd : 3 ≤ Fintype.card ι) (hsize : b*R ≤ R^(Fintype.card ι)) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => side H), ∑ z ∈ nontrivialGrid b, factor R u x z
    ≤ 2*reference H R (Fintype.card ι)/R := by
  rw [sum_comm]
  exact (sum_le_sum fun z hz => mass_one hb hH hr hu hz hd).trans
    (order_sum hr hb hsize (reference_nonneg _ _ _))

open Classical in
def uncovered (ι : Type*) [Fintype ι] [DecidableEq ι]
    (a u : ℤ) (g R H : ℕ) :=
  (Fintype.piFinset (fun _ : ι => side H)).filter
    fun x => ¬ Covers a g R (steps ((g:ℤ)*u) x)

theorem coverage_count {H R b g : ℕ} (hb : 0 < b) (hH : b ≤ H) (hr : 0 < R)
    (hg : 0 < g) {a u : ℤ} (ha : a ∣ (g:ℤ)*b) (hu : IsCoprime (b:ℤ) u)
    (hd : 3 ≤ Fintype.card ι) (hsize : b*R ≤ R^(Fintype.card ι)) :
    ((uncovered ι a u g R H).card:ℝ) ≤ 2*(6*(H:ℝ))^(Fintype.card ι)/R := by
  classical
  let S := uncovered ι a u g R H
  let A := Fintype.piFinset (fun _ : ι => side H)
  have hsub : S ⊆ A := filter_subset _ _
  have hm (x : ι → ℤ) (hx : x ∈ S) :
      totalWeight R (Fintype.card ι) ≤ ∑ z ∈ nontrivialGrid b, factor R u x z := by
    exact le_of_not_gt (fun h => (mem_filter.mp hx).2 (cover_from_mass hb hg ha h))
  have h := (sum_le_sum hm).trans ((sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => sum_nonneg fun z _ => factor_nonneg R u x z)).trans (total_mass hb hH hr hu hd hsize))
  rw [sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (total_pos hr (Fintype.card ι))
  exact h.trans_eq (by unfold reference; ring)


/- In an arbitrary signed box with fixed first two anchors, a power-small
fraction of the remaining coordinates fails the residue covering test. -/
open Classical in
theorem coverage_gcd {H R : ℕ} {a t : ℤ} (ha : a ≠ 0) (hH : a.natAbs ≤ H)
    (hr : 0 < R) (hd : 3 ≤ Fintype.card ι) (hsize : H*R ≤ R^(Fintype.card ι)) :
    (((Fintype.piFinset (fun _ : ι => side H)).filter
      (fun x => ¬ Covers a (Int.gcd a t) R (steps t x))).card:ℝ)
      ≤ 2*(6*(H:ℝ))^(Fintype.card ι)/R := by
  let g := Int.gcd a t
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left t ha
  obtain ⟨k,u,hku,hk,hu⟩ := Int.exists_gcd_one hg
  let b := k.natAbs
  have hb : 0 < b := by
    by_contra! h
    have hk0 : k = 0 := by unfold b at h; omega
    rw [hk0,zero_mul] at hk
    exact ha hk
  have hab : g*b = a.natAbs := by
    have h := congrArg Int.natAbs hk
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    rw [mul_comm]
    exact h.symm
  have hbH : b ≤ H := (le_mul_of_one_le_left (Nat.zero_le b) hg).trans (hab.le.trans hH)
  have hdiv : a ∣ (g:ℤ)*b := by
    rw [← Nat.cast_mul,hab,Int.natCast_natAbs]
    exact self_dvd_abs _
  have hcop : IsCoprime (b:ℤ) u := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd_def,Int.natAbs_natCast]
    exact hku
  have h := coverage_count hb hbH hr hg hdiv hcop hd
    ((Nat.mul_le_mul_right _ hbH).trans hsize)
  unfold uncovered at h
  have htu : (g:ℤ)*u = t := (mul_comm _ _).trans hu.symm
  rw [htu] at h
  exact h

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeAnchors -/

section

/-! The first anchor is fitted exactly in the covering argument. -/
open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice

theorem anchor_integer {a t : ℤ} (ha : a ≠ 0) {x E : ℝ}
    (h₀ : NearZ (x*a) 0) (h₁ : NearZ (x*t) E) (hs : |(a:ℝ)| * E < 1) :
    ∃ k : ℤ, (Int.gcd a t:ℝ)*x = k := by
  obtain ⟨m,hm⟩ := h₀
  obtain ⟨n,hn⟩ := h₁
  have hma : x*a = m := sub_eq_zero.mp (abs_nonpos_iff.mp hm)
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hv : |((m*t-n*a:ℤ):ℝ)| < 1 := by
    have heq : ((m*t-n*a:ℤ):ℝ) = (a:ℝ)*(x*t-n) := by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,← hma]
      ring
    rw [heq,abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hs
  have hv' : |m*t-n*a| < (1:ℤ) := by exact_mod_cast hv
  have hmt : (m:ℝ)*t = (n:ℝ)*a := by
    have hh := abs_lt.mp hv'
    exact_mod_cast (show m*t = n*a by omega)
  have hnt : x*t = n := by
    apply mul_right_cancel₀ ha'
    rw [← hmt,← hma]
    ring
  refine ⟨m*Int.gcdA a t + n*Int.gcdB a t,?_⟩
  rw [← Int.cast_natCast,Int.gcd_eq_gcd_ab]
  push_cast
  rw [← hma,← hnt]
  ring

theorem common_slope {a t : ℤ} (ha : a ≠ 0) {x y A B E : ℝ}
    (hx : NearZ (A-x*a) 0) (hy : NearZ (A-y*a) 0)
    (hx' : NearZ (B-x*t) E) (hy' : NearZ (B-y*t) E)
    (hs : |(a:ℝ)| * (2*E) < 1)
    {z : ℤ} {T : ℝ} (hz : NearZ (T-x*z) E) :
    NearZ ((Int.gcd a t:ℝ)*T - ((Int.gcd a t:ℝ)*y)*z) (Int.gcd a t*E) := by
  have h0 : NearZ ((x-y)*a) 0 := by
    have h := hy.sub hx
    rw [show A-y*a-(A-x*a) = (x-y)*a by ring,zero_add] at h
    exact h
  have h1 : NearZ ((x-y)*t) (2*E) := by
    have h := hy'.sub hx'
    rw [show B-y*t-(B-x*t) = (x-y)*t by ring,← two_mul] at h
    exact h
  obtain ⟨k,hk⟩ := anchor_integer ha h0 h1 hs
  have h := near_shift (hz.scale (le_refl (Int.gcd a t:ℝ))) (-(k*z))
  rw [Int.cast_neg,Int.cast_mul,← hk] at h
  convert h using 1
  ring

theorem side_natAbs {a : ℤ} {H : ℕ} (ha : a ∈ side H) : a.natAbs ≤ H := by
  have := mem_Icc.mp ha
  omega

/-- The number of anchors sharing a large common divisor with a fixed
nonzero anchor. This includes the possible value zero in the other slot. -/
theorem bad_gcd_count {a : ℤ} (ha : a ≠ 0) (H : ℕ) {G : ℝ} (hg : 0 < G) :
    (((side H).filter fun t => G < (Int.gcd a t:ℝ)).card:ℝ) ≤
      a.natAbs.divisors.card * (2*((H:ℝ)/G)+1) := by
  classical
  let A := (side H).filter fun t => G < (Int.gcd a t:ℝ)
  let B := a.natAbs.divisors ×ˢ side ⌊(H:ℝ)/G⌋₊
  let f := fun t : ℤ => (Int.gcd a t,t/(Int.gcd a t:ℤ))
  have he (t : ℤ) : (Int.gcd a t:ℤ)*(t/(Int.gcd a t:ℤ)) = t :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hmap : Set.MapsTo f ↑A ↑B := by
    intro t ht
    obtain ⟨ht,hg'⟩ := mem_filter.mp ht
    have hd : Int.gcd a t ∣ a.natAbs := Nat.gcd_dvd_left _ _
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,?_⟩
    have hl : (Int.gcd a t) * (t/(Int.gcd a t:ℤ)).natAbs ≤ H := by
      have he' := congrArg Int.natAbs (he t)
      rw [Int.natAbs_mul,Int.natAbs_natCast] at he'
      exact he'.le.trans (side_natAbs ht)
    have hq : (t/(Int.gcd a t:ℤ)).natAbs ≤ ⌊(H:ℝ)/G⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hg,mul_comm]
      exact (mul_le_mul_of_nonneg_right hg'.le (by positivity)).trans (by exact_mod_cast hl)
    change t/(Int.gcd a t:ℤ) ∈ side _
    exact mem_Icc.mpr (by omega)
  have hinj : Set.InjOn f ↑A := by
    intro x _ y _ h
    have hh := congrArg (fun p : ℕ × ℤ => (p.1:ℤ)*p.2) h
    simpa only [f,he] using hh
  have hc := card_le_card_of_injOn _ hmap hinj
  unfold B at hc
  rw [card_product,side_card] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (by positivity : 0 ≤ (H:ℝ)/G)])
    (by positivity)

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeIncidence -/

section

/-! Weighted finite double-counting for common incidence patterns. -/
open Finset
noncomputable section
open Classical
namespace IndependentPowerAudit.Lattice
variable {Ω ι : Type*} [DecidableEq ι] {A : Finset Ω} {S : Finset ι}
  {P : Ω → Finset ι} {μ : Ω → ℝ}

def fiber (A : Finset Ω) (P : Ω → Finset ι) (i : ι) := A.filter fun w => i ∈ P w

theorem weighted_count (hsub : ∀ w ∈ A, P w ⊆ S) (μ : Ω → ℝ) :
    (∑ i ∈ S, ∑ w ∈ fiber A P i, μ w) = ∑ w ∈ A, μ w * (P w).card := by
  simp only [fiber,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hsub w hw),sum_const,
    nsmul_eq_mul,mul_comm]

/-- Discard atoms with few incident steps. -/
theorem popular_atoms {Z : ℝ} (hz : 0 < Z) (hs : S.Nonempty) (hsub : ∀ w ∈ A, P w ⊆ S)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hm : ∑ w ∈ A, μ w ≤ 1)
    (ht : ∀ i ∈ S, 1 ≤ Z * ∑ w ∈ fiber A P i, μ w) :
    ∃ B ⊆ A, 1 ≤ (2*Z) * ∑ w ∈ B, μ w ∧
      ∀ w ∈ B, (S.card:ℝ) ≤ (2*Z) * (P w).card := by
  let B := A.filter fun w => (S.card:ℝ) ≤ (2*Z)*(P w).card
  refine ⟨B,filter_subset _ _,?_,fun w hw => (mem_filter.mp hw).2⟩
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht' := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum,weighted_count hsub] at ht'
  have hb (w : Ω) (hw : w ∈ A) :
      2*Z*(μ w * (P w).card) ≤ (S.card:ℝ)*μ w + S.card*(2*Z)*
      (if (S.card:ℝ) ≤ 2*Z*(P w).card then μ w else 0) := by
    have h := hμ w hw
    split
    · have hc : ((P w).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (hsub w hw))
      have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*Z*μ w by positivity)
      linarith only [h1,mul_nonneg hs'.le h]
    · rename_i he
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge he) h]
  have hsum := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at hsum
  apply le_of_mul_le_mul_left _ hs'
  unfold B
  linarith only [hsum,ht',mul_le_mul_of_nonneg_left hm hs'.le]

theorem total_density {X L : ℝ} (hx : 0 ≤ X) (_hl : 0 ≤ L)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hs : 1 ≤ X * ∑ w ∈ A, μ w)
    (hsub : ∀ w ∈ A, P w ⊆ S) (hd : ∀ w ∈ A, (S.card:ℝ) ≤ L * (P w).card) :
    (S.card:ℝ) ≤ X*L * ∑ i ∈ S, ∑ w ∈ fiber A P i, μ w := by
  rw [weighted_count hsub,mul_assoc X,mul_sum]
  have hh := sum_le_sum (s:=A) (fun w hw => mul_le_mul_of_nonneg_left (hd w hw) (hμ w hw))
  have he : (∑ w ∈ A, μ w * (S.card:ℝ)) ≤ ∑ w ∈ A, L*(μ w*(P w).card) := by
    refine hh.trans_eq ?_
    exact sum_congr rfl fun _ _ => by ring
  rw [← sum_mul] at he
  exact (le_mul_of_one_le_left (by positivity) hs).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hx)

theorem select_step {X L : ℝ} (hx : 0 ≤ X) (hl : 0 ≤ L) (hS : S.Nonempty)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hs : 1 ≤ X * ∑ w ∈ A, μ w)
    (hsub : ∀ w ∈ A, P w ⊆ S) (hd : ∀ w ∈ A, (S.card:ℝ) ≤ L * (P w).card) :
    ∃ i ∈ S, 1 ≤ X*L * ∑ w ∈ fiber A P i, μ w := by
  apply exists_le_of_sum_le hS
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  exact total_density hx hl hμ hs hsub hd

theorem frequent_tuples {X L : ℝ} (hx : 0 ≤ X) (hl : 0 ≤ L)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hs : 1 ≤ X * ∑ w ∈ A, μ w)
    (hm : ∑ w ∈ A, μ w ≤ 1)
    (hsub : ∀ w ∈ A, P w ⊆ S) (hd : ∀ w ∈ A, (S.card:ℝ) ≤ L * (P w).card) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ 2*(X*L)*T.card ∧
      ∀ i ∈ T, 1 ≤ 2*(X*L)*∑ w ∈ fiber A P i, μ w := by
  let B := fun i => ∑ w ∈ fiber A P i, μ w
  have h₁ := total_density hx hl hμ hs hsub hd
  have h₂ (i : ι) (_hi : i ∈ S) :
      2*(X*L)*B i ≤ 1 + if 1 ≤ 2*(X*L)*B i then 2*(X*L) else 0 := by
    have hb : B i ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun w hw _ => hμ w hw)).trans hm
    split
    · linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(X*L))]
    · linarith
  let T := S.filter fun i => 1 ≤ 2*(X*L)*B i
  refine ⟨T,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hh := sum_le_sum h₂
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  change (S.card:ℝ) ≤ X*L * ∑ i ∈ S, B i at h₁
  unfold T
  linarith only [h₁,hh]

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeSelection -/

section

/-! First choose anchors in two stages, before extracting the remaining tuple. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {Ω : Type*} {A : Finset Ω} {S : Finset ℤ}
  {P : Ω → Finset ℤ} {μ : Ω → ℝ}

theorem positive_total_nonempty {X : ℝ} (h : 1 ≤ X*∑ w ∈ A, μ w) : A.Nonempty := by
  by_contra! he
  norm_num [he] at h

theorem select_filtered {X Z : ℝ} (hx : 0 ≤ X) (hz : 0 < Z) (hs : S.Nonempty)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hm : 1 ≤ X*∑ w ∈ A, μ w)
    (hsub : ∀ w ∈ A, P w ⊆ S)
    (hd : ∀ w ∈ A, (S.card:ℝ) ≤ 2*Z*(P w).card)
    (p : ℤ → Prop) [DecidablePred p]
    (herr : 4*Z*((S.filter fun i => ¬p i).card:ℝ) ≤ S.card) :
    ∃ i ∈ S, p i ∧ 1 ≤ X*(4*Z)*∑ w ∈ fiber A P i, μ w := by
  let B := fun w => (P w).filter p
  have hb (w : Ω) (hw : w ∈ A) : B w ⊆ S := (filter_subset _ _).trans (hsub w hw)
  have he (w : Ω) (hw : w ∈ A) : (S.card:ℝ) ≤ 4*Z*(B w).card := by
    have hneg : (P w).filter (fun i => ¬p i) ⊆ S.filter fun i => ¬p i :=
      filter_subset_filter _ (hsub w hw)
    have hc : ((P w).card:ℝ) = (B w).card + ((P w).filter fun i => ¬p i).card := by
      exact_mod_cast (card_filter_add_card_filter_not (s:=P w) p).symm
    have hw' := hd w hw
    rw [hc] at hw'
    linarith only [hw',herr,mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card hneg) : (_:ℝ) ≤ _) hz.le]
  obtain ⟨i,hi,h⟩ := select_step hx (by positivity) hs hμ hm hb he
  obtain ⟨w,hw⟩ := positive_total_nonempty h
  have hp : p i := (mem_filter.mp (mem_filter.mp hw).2).2
  refine ⟨i,hi,hp,?_⟩
  simpa only [fiber,B,mem_filter,hp,and_true] using h

theorem short_count (S : Finset ℤ) (H : ℕ) {G : ℝ} (hg : 0 < G) :
    ((S.filter fun a : ℤ => ¬ (H:ℝ) ≤ G*|(a:ℝ)|).card:ℝ) ≤ 2*((H:ℝ)/G)+1 := by
  have hsub : (S.filter fun a : ℤ => ¬ (H:ℝ) ≤ G*|(a:ℝ)|) ⊆ side ⌊(H:ℝ)/G⌋₊ := by
    intro a ha
    have hh : a.natAbs ≤ ⌊(H:ℝ)/G⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hg,mul_comm,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact (lt_of_not_ge (mem_filter.mp ha).2).le
    exact mem_Icc.mpr (by omega)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [side_card]
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ (H:ℝ)/G)]

def anchorLoss (Z : ℝ) := 2*Z*(4*Z)*(4*Z)

set_option maxHeartbeats 500000 in
theorem choose_anchors {H N : ℕ} {Z G : ℝ}
    (hz : 1 ≤ Z) (hg : 0 < G) (hH : 0 < H) (hn : H ≤ N)
    (hcap : Cap N Z) (hs : S.Nonempty) (hbox : S ⊆ side H)
    (herr : 4*Z*(Z*(2*((H:ℝ)/G)+1)) ≤ S.card)
    (hsub : ∀ w ∈ A, P w ⊆ S) (hμ : ∀ w ∈ A, 0 ≤ μ w) (hm : ∑ w ∈ A, μ w ≤ 1)
    (ht : ∀ i ∈ S, 1 ≤ Z * ∑ w ∈ fiber A P i, μ w) :
    ∃ a ∈ S, ∃ t ∈ S, a ≠ 0 ∧ (H:ℝ) ≤ G*|(a:ℝ)| ∧ (Int.gcd a t:ℝ) ≤ G ∧
    ∃ B ⊆ A, 1 ≤ anchorLoss Z * ∑ w ∈ B, μ w ∧
      ∀ w ∈ B, a ∈ P w ∧ t ∈ P w ∧ (S.card:ℝ) ≤ (2*Z)*(P w).card := by
  have hz' : 0 < Z := by linarith
  obtain ⟨B,hB,hb,hd⟩ := popular_atoms hz' hs hsub hμ hm ht
  have herr₀ : 4*Z*((S.filter fun a : ℤ => ¬ (H:ℝ) ≤ G*|(a:ℝ)|).card:ℝ) ≤ S.card := by
    apply le_trans _ herr
    exact mul_le_mul_of_nonneg_left ((short_count S H hg).trans
      (le_mul_of_one_le_left (by positivity) hz)) (by positivity)
  obtain ⟨a,ha,hsize,hb₁⟩ := select_filtered (by positivity) hz' hs
    (fun w hw => hμ w (hB hw)) hb (fun w hw => hsub w (hB hw)) hd (fun a => (H:ℝ) ≤ G*|(a:ℝ)|) herr₀
  have hne : a ≠ 0 := by
    rintro rfl
    simp [hH.ne'] at hsize
  have hnat := side_natAbs (hbox ha)
  have herr₁ : 4*Z*((S.filter fun t => ¬ (Int.gcd a t:ℝ) ≤ G).card:ℝ) ≤ S.card := by
    apply le_trans _ herr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [not_le]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hbox))).trans
      ((bad_gcd_count hne H hg).trans (mul_le_mul_of_nonneg_right
        (hcap _ (by omega) (by omega)) (by positivity)))
  have hB₁ : fiber B P a ⊆ B := filter_subset _ _
  have hA₁ := hB₁.trans hB
  obtain ⟨t,ht,hgcd,hb₂⟩ := select_filtered (by positivity) hz' hs
    (fun w hw => hμ w (hA₁ hw)) hb₁ (fun w hw => hsub w (hA₁ hw))
    (fun w hw => hd w (hB₁ hw)) (fun t => (Int.gcd a t:ℝ) ≤ G) herr₁
  refine ⟨a,ha,t,ht,hne,hsize,hgcd,_,(filter_subset _ _).trans hA₁,hb₂,?_⟩
  intro w hw
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  exact ⟨(mem_filter.mp hw).2,ht,hd w (hB₁ hw)⟩

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeTuples -/

section

/-! Count covering tuples inside the steps supported by each atom. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {Ω : Type*} {A B : Finset Ω} {S : Finset ℤ}
  {P : Ω → Finset ℤ} {μ : Ω → ℝ} {d H R : ℕ}

def box (d : ℕ) (S : Finset ℤ) := Fintype.piFinset (fun _ : Fin d => S)

theorem box_card (d : ℕ) (S : Finset ℤ) : (box d S).card = S.card^d :=
  Fintype.card_piFinset_const _ _

theorem box_mono {I : Finset ℤ} (hi : I ⊆ S) : box d I ⊆ box d S :=
  fun _ hx => Fintype.mem_piFinset.mpr fun i => hi (Fintype.mem_piFinset.mp hx i)

def covered (a t : ℤ) (d R : ℕ) (I : Finset ℤ) := (box d I).filter fun x =>
  Covers a (Int.gcd a t) R (steps t x)

theorem covered_count {a t : ℤ} {I : Finset ℤ} (ha : a ≠ 0) (hH : a.natAbs ≤ H)
    (hr : 0 < R) (hd : 3 ≤ d) (hsize : H*R ≤ R^d) (hi : I ⊆ side H)
    {Z : ℝ} (hz : 0 < Z) (hs : (H:ℝ) ≤ Z*S.card)
    (hdens : (S.card:ℝ) ≤ 2*Z*I.card) (hl : 4*(12*Z^2)^d ≤ (R:ℝ)) :
    ((box d S).card:ℝ) ≤ 2*(2*Z)^d*(covered a t d R I).card := by
  let p := fun x : Fin d → ℤ => Covers a (Int.gcd a t) R (steps t x)
  have he := coverage_gcd (ι:=Fin d) (t:=t) ha hH hr (by simpa using hd) (by simpa using hsize)
  rw [Fintype.card_fin] at he
  have h₁ : (((box d I).filter fun x => ¬p x).card:ℝ) ≤ 2*(6*(H:ℝ))^d/R :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (box_mono hi)))).trans he
  have h₂ : 6*(H:ℝ) ≤ 12*Z^2*I.card := by
    linarith only [hs,mul_le_mul_of_nonneg_left hdens hz.le]
  have h₃ : 2*(6*(H:ℝ))^d/R ≤ (I.card:ℝ)^d/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := pow_le_pow_left₀ (by positivity) h₂ d
    rw [mul_pow (12*Z^2)] at h
    linarith only [h,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (I.card:ℝ)^d)]
  have hc : ((covered a t d R I).card:ℝ) + ((box d I).filter fun x => ¬p x).card =
      (I.card:ℝ)^d := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=box d I) p).trans (box_card d I)
  have h₄ := pow_le_pow_left₀ (by positivity) hdens d
  rw [mul_pow] at h₄
  rw [box_card,Nat.cast_pow]
  exact h₄.trans ((mul_le_mul_of_nonneg_left (show (I.card:ℝ)^d ≤ 2*(covered a t d R I).card
    by linarith only [hc,h₁,h₃]) (by positivity)).trans_eq (by ring))

def tupleLoss (d : ℕ) (Z : ℝ) := 2*(anchorLoss Z*(2*(2*Z)^d))

theorem popular_covers {a t : ℤ} (ha : a ≠ 0) (hH : a.natAbs ≤ H)
    (hr : 0 < R) (hd : 3 ≤ d) (hsize : H*R ≤ R^d) (hbox : S ⊆ side H)
    {Z : ℝ} (hz : 0 < Z) (hs : (H:ℝ) ≤ Z*S.card) (hl : 4*(12*Z^2)^d ≤ (R:ℝ))
    (hsub : ∀ w ∈ A, P w ⊆ S) (hμ : ∀ w ∈ A, 0 ≤ μ w) (hm : ∑ w ∈ A, μ w ≤ 1)
    (hB : B ⊆ A) (hb : 1 ≤ anchorLoss Z * ∑ w ∈ B, μ w)
    (hpop : ∀ w ∈ B, a ∈ P w ∧ t ∈ P w ∧ (S.card:ℝ) ≤ (2*Z)*(P w).card) :
    ∃ T ⊆ box d S, (S.card:ℝ)^d ≤ tupleLoss d Z*T.card ∧
      ∀ x ∈ T, Covers a (Int.gcd a t) R (steps t x) ∧
        ∃ C ⊆ A, 1 ≤ tupleLoss d Z*∑ w ∈ C, μ w ∧
          ∀ w ∈ C, a ∈ P w ∧ ∀ i, steps t x i ∈ P w := by
  let F := fun w => covered a t d R (P w)
  have hf (w : Ω) (hw : w ∈ B) : F w ⊆ box d S :=
    (filter_subset _ _).trans (box_mono (hsub w (hB hw)))
  have hh (w : Ω) (hw : w ∈ B) : ((box d S).card:ℝ) ≤ 2*(2*Z)^d*(F w).card :=
    covered_count ha hH hr hd hsize ((hsub w (hB hw)).trans hbox)
      hz hs (hpop w hw).2.2 hl
  have hmb : ∑ w ∈ B, μ w ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hB (fun w hw _ => hμ w hw)).trans hm
  obtain ⟨T,hT,hc,h⟩ := frequent_tuples (by unfold anchorLoss; positivity)
    (by positivity) (fun w hw => hμ w (hB hw)) hb hmb hf hh
  rw [box_card,Nat.cast_pow] at hc
  refine ⟨T,hT,hc,?_⟩
  intro x hx
  obtain ⟨w,hw⟩ := positive_total_nonempty (h x hx)
  refine ⟨(mem_filter.mp (mem_filter.mp hw).2).2,fiber B F x,
    (filter_subset _ _).trans hB,h x hx,?_⟩
  intro z hz
  obtain ⟨hz,hx⟩ := mem_filter.mp hz
  refine ⟨(hpop _ hz).1,?_⟩
  rintro (_|i)
  · exact (hpop _ hz).2.1
  · exact Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeWitnesses -/

section

/-! Passing from common incidence measure to simultaneous spatial witnesses. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {Ω ι : Type*} {A C : Finset Ω} {S : Finset ℤ}
  {P : Ω → Finset ℤ} {μ φ : Ω → ℝ} {r : Ω → ℤ} {θ : ℤ → ℝ}
  {N H D R g d : ℕ} {Z X G E : ℝ}

structure Law (N : ℕ) (Z : ℝ) (A : Finset Ω) (r : Ω → ℤ) (μ : Ω → ℝ) : Prop where
  nonneg : ∀ w ∈ A, 0 ≤ μ w
  total : ∑ w ∈ A, μ w ≤ 1
  spatial : ∀ w ∈ A, r w ∈ side N
  marginal : ∀ z ∈ side N, (N:ℝ)*∑ w ∈ A.filter (fun w => r w = z), μ w ≤ Z

theorem spatial_count (law : Law N Z A r μ) (hC : C ⊆ A)
    (hx : 0 ≤ X) (hm : 1 ≤ X*∑ w ∈ C, μ w) (hd : Z*X ≤ (D:ℝ)) :
    C.image r ⊆ side N ∧ N ≤ D*(C.image r).card := by
  have hsub : C.image r ⊆ side N := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact law.spatial w (hC hw)
  have he (z : ℤ) (hz : z ∈ C.image r) :
      (N:ℝ)*∑ w ∈ C.filter (fun w => r w = z), μ w ≤ Z := by
    apply le_trans _ (law.marginal z (hsub hz))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hC)
      (fun w hw _ => law.nonneg w (mem_filter.mp hw).1)
  have hh := sum_le_sum he
  rw [← mul_sum,sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem r),sum_const,
    nsmul_eq_mul] at hh
  have h : (N:ℝ) ≤ D*((C.image r).card:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hh hx,
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (C.image r).card)]
  exact ⟨hsub,by exact_mod_cast h⟩

theorem common_witnesses {a : ℤ} {t : ι → ℤ}
    (hinc : ∀ w ∈ A, ∀ z ∈ P w, NearZ (z*φ w-r w*θ z) E)
    (hC : C ⊆ A) (hc : ∀ w ∈ C, a ∈ P w ∧ ∀ i, t i ∈ P w)
    (n : ℤ) (hn : n ∈ C.image r) :
    ∃ y : ℝ, NearZ (a*y-n*θ a) E ∧ ∀ i, NearZ (t i*y-n*θ (t i)) E := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
  exact ⟨φ w,hinc w (hC hw) a (hc w hw).1,fun i => hinc w (hC hw) _ ((hc w hw).2 i)⟩

theorem abs_le_side {a : ℤ} (ha : a ∈ side H) : |(a:ℝ)| ≤ H := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast side_natAbs ha

def tupleError (d N D g R : ℕ) (G E : ℝ) :=
  4*preciseError (Option (Fin d)) N D g R G E / R

def maxError (d N D : ℕ) (G E : ℝ) :=
  6144*((d:ℝ)+1)*D^2*G^3*E/N

def budget (d D R : ℕ) (G E : ℝ) :=
  8192*(D:ℝ)^2*(6*((d:ℝ)+1)*G*R*G*E)

theorem error_le (hr : 0 < R) (hg : (g:ℝ) ≤ G) (he : 0 ≤ E) :
    (g:ℝ)*tupleError d N D g R G E ≤ maxError d N D G E := by
  have hg' : 0 ≤ G := (Nat.cast_nonneg g).trans hg
  unfold tupleError preciseError rawError maxError
  rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have hr' : (R:ℝ) ≠ 0 := by positivity
  calc
    _ = 6144*((d:ℝ)+1)*D^2*g^2*G*E/N := by
          rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_right_comm]
          congr 1
          field_simp
          ring
    _ ≤ _ := by
          rw [show G^3 = G^2*G by ring,← mul_assoc _ (G^2)]
          gcongr

theorem precision_lemmas {a : ℤ}
    (ha : a ∈ side N) (hn : 0 < N) (hr : 0 < R) (hg : (g:ℝ) ≤ G) (he : 0 ≤ E)
    (hbudget : budget d D R G E ≤ 1) :
    1024*(D:ℝ)^2*rawError (Option (Fin d)) g R G E ≤ 1 ∧
    32*|(a:ℝ)| * preciseError (Option (Fin d)) N D g R G E ≤ 1 ∧
    |(a:ℝ)| *(2*tupleError d N D g R G E) < 1 := by
  have hg' : 0 ≤ G := (Nat.cast_nonneg g).trans hg
  let B := rawError (Option (Fin d)) g R G E
  let δ := preciseError (Option (Fin d)) N D g R G E
  have hb : 0 ≤ B := by unfold B rawError; positivity
  have hδ : 0 ≤ δ := by unfold δ preciseError rawError; positivity
  have h : 8192*(D:ℝ)^2*B ≤ 1 := by
    apply le_trans _ hbudget
    unfold budget B rawError
    rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    gcongr
  have h₀ : 1024*(D:ℝ)^2*B ≤ 1 := by
    exact le_trans (by gcongr; norm_num) h
  have h₁ : 32*|(a:ℝ)| *δ ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le_side ha) (by norm_num : (0:ℝ) ≤ 32)) hδ)
    change 32*(N:ℝ)*(256*D^2*B/N) ≤ 1
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]
  refine ⟨h₀,h₁,?_⟩
  change |(a:ℝ)| *(2*(4*δ/R)) < 1
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [h₁,(show (1:ℝ) ≤ R by exact_mod_cast hr)]

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeCompare -/

section

/-! Pigeonhole the denominator, compare slopes, and recover many distinct steps. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {d : ℕ} {S : Finset ℤ}

theorem many_equal {ι : Type*} {T : Finset ι} {U : ℕ}
    {p : ι → ℕ → Prop} (hu : 0 < U)
    (h : ∀ x ∈ T, ∃ q : ℕ, 0 < q ∧ q ≤ U ∧ p x q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ U ∧ ∃ B ⊆ T, T.card ≤ U*B.card ∧ ∀ x ∈ B, p x q := by
  let B := fun q => T.filter fun x => p x q
  have ht : T.card ≤ ∑ q ∈ Icc 1 U, (B q).card := by
    simp only [B,Finset.card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    obtain ⟨q,hq,hq',hp⟩ := h x hx
    exact (ite_eq_left hp).symm.le.trans
      (single_le_sum (f:=fun j => if p x j then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hq,hq'⟩))
  have he : (∑ _q ∈ Icc 1 U, T.card) ≤ ∑ q ∈ Icc 1 U, U*(B q).card := by
    rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_sum]
    exact Nat.mul_le_mul_left _ ht
  obtain ⟨q,hq,hq'⟩ := exists_le_of_sum_le (nonempty_Icc.mpr hu) he
  exact ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,B q,filter_subset _ _,hq',
    fun _ hx => (mem_filter.mp hx).2⟩

theorem many_coordinates {T : Finset (Fin d → ℤ)} {Y : ℝ}
    (hd : 0 < d) (hs : S.Nonempty) (hT : T ⊆ box d S)
    (hy : 0 ≤ Y) (ht : (S.card:ℝ)^d ≤ Y*T.card)
    (p : ℤ → Prop) (hp : ∀ x ∈ T, ∀ i, p (x i)) :
    ∃ I ⊆ S, (S.card:ℝ) ≤ Y*I.card ∧ ∀ z ∈ I, p z := by
  let I := S.filter p
  have hI : T ⊆ box d I := fun x hx => Fintype.mem_piFinset.mpr fun i =>
    mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hT hx) i,hp _ hx i⟩
  refine ⟨I,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hsub : (I.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have h₀ : (T.card:ℝ) ≤ (I.card:ℝ)^d := by
    exact_mod_cast (card_le_card hI).trans_eq (box_card d I)
  have hh := ht.trans (mul_le_mul_of_nonneg_left h₀ hy)
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ',pow_succ',← mul_assoc] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (S.card:ℝ)^k)
  exact hh.trans (by gcongr)

def Fitted (a t : ℤ) (θ : ℤ → ℝ) (E : ℝ) (x : Fin d → ℤ) (q : ℕ) :=
  ∃ y : ℝ, NearZ (q*θ a-y*a) 0 ∧ NearZ (q*θ t-y*t) E ∧
    ∀ i, NearZ (q*θ (x i)-y*x i) E

theorem compare_tuples {T : Finset (Fin d → ℤ)} {L E : ℝ} {a t : ℤ} {θ : ℤ → ℝ} {U : ℕ}
    (hd : 0 < d) (hs : S.Nonempty) (hT : T ⊆ box d S)
    (hl : 0 ≤ L) (ht : (S.card:ℝ)^d ≤ L*T.card)
    (ha : a ≠ 0) (hu : 0 < U) (he : |(a:ℝ)| *(2*E) < 1)
    (hfit : ∀ x ∈ T, ∃ q : ℕ, 0 < q ∧ q ≤ U ∧ Fitted a t θ E x q) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ U*Int.gcd a t ∧ ∃ α : ℝ, ∃ I ⊆ S,
      (S.card:ℝ) ≤ L*U*I.card ∧
        ∀ z ∈ I, NearZ (Q*θ z-α*z) (Int.gcd a t*E) := by
  obtain ⟨q,hq,hq',B,hB,hb,h⟩ := many_equal hu hfit
  have hcount : (S.card:ℝ)^d ≤ L*U*B.card := by
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hl)
  have hne : B.Nonempty := by
    have hs' : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at hcount
    exact (not_le.mpr (by positivity)) hcount
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy₀,hy₁,_⟩ := h x hx
  let g := Int.gcd a t
  refine ⟨q*g,Nat.mul_pos hq (Int.gcd_pos_of_ne_zero_left _ ha),Nat.mul_le_mul_right _ hq',
    g*y,?_⟩
  apply many_coordinates hd hs (hB.trans hT) (by positivity) hcount
  intro v hv i
  obtain ⟨u,hu₀,hu₁,hu₂⟩ := h v hv
  have hh := common_slope ha hu₀ hy₀ hu₁ hy₁ he (hu₂ i)
  rw [Nat.cast_mul,mul_comm (q:ℝ),mul_assoc (g:ℝ)]
  exact hh

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeRecovery -/

section

/-! A finite quantitative version of Q8, in any dimension d+2 ≥ 5. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Lattice

variable {Ω : Type*} {A : Finset Ω} {S : Finset ℤ} {P : Ω → Finset ℤ}
  {μ φ : Ω → ℝ} {r : Ω → ℤ} {θ : ℤ → ℝ}
  {N H D R d : ℕ} {Z G E : ℝ}

/-- Inequalities for choosing the number of coordinates and the auxiliary scales. -/
structure Parameters (d N H D R : ℕ) (Z G E : ℝ) : Prop where
  hz : 1 ≤ Z
  hg : 1 ≤ G
  he : 0 ≤ E
  hH : 0 < H
  hn : H ≤ N
  hD : 0 < D
  hN : 16*D ≤ N
  hr : 0 < R
  hd : 3 ≤ d
  hcap : Cap N Z
  hsize : H*R ≤ R^d
  hlarge : 4*(12*Z^2)^d ≤ (R:ℝ)
  hspatial : Z*tupleLoss d Z ≤ (D:ℝ)
  hbudget : budget d D R G E ≤ 1
  hexception : Z*(4*Z*(Z*(2*((H:ℝ)/G)+1))) ≤ (H:ℝ)

theorem loss_pos (d : ℕ) (hz : 0 < Z) : 0 < tupleLoss d Z := by
  unfold tupleLoss anchorLoss
  positivity

theorem fit_covered {a t : ℤ} {x : Fin d → ℤ}
    (par : Parameters d N H D R Z G E)
    (law : Law N Z A r μ)
    (hinc : ∀ w ∈ A, ∀ z ∈ P w, NearZ (z*φ w-r w*θ z) E)
    (hbox : S ⊆ side H) (hsub : ∀ w ∈ A, P w ⊆ S)
    (ha : a ≠ 0) (hbound : (H:ℝ) ≤ G*|(a:ℝ)|) (hg : (Int.gcd a t:ℝ) ≤ G)
    (hcov : Covers a (Int.gcd a t) R (steps t x))
    {C : Finset Ω} (hC : C ⊆ A) (hm : 1 ≤ tupleLoss d Z*∑ w ∈ C, μ w)
    (hc : ∀ w ∈ C, a ∈ P w ∧ ∀ i, steps t x i ∈ P w) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 8*D*Int.gcd a t ∧
      Fitted a t θ (tupleError d N D (Int.gcd a t) R G E) x q := by
  obtain ⟨w,hw⟩ := positive_total_nonempty hm
  have hw' := hsub w (hC hw)
  have hz := lt_of_lt_of_le zero_lt_one par.hz
  obtain ⟨hs,hd⟩ := spatial_count law hC (loss_pos d hz).le hm par.hspatial
  have hat : a ∈ side N := by
    have := mem_Icc.mp (hbox (hw' (hc w hw).1))
    have := par.hn
    exact mem_Icc.mpr (by omega)
  have hsteps (i) : |(steps t x i:ℝ)| ≤ G*|(a:ℝ)| :=
    (abs_le_side (hbox (hw' ((hc w hw).2 i)))).trans hbound
  obtain ⟨h₀,h₁,_⟩ := precision_lemmas hat (par.hH.trans_le par.hn) par.hr hg par.he par.hbudget
  obtain ⟨q,hq,hq',α,hα,hi⟩ := align_tuple (θ₀:=θ a) (θ:=fun i => θ (steps t x i))
    par.hD par.hN (Int.gcd_pos_of_ne_zero_left _ ha) par.hr ha hsteps par.hg par.he hs hd
    (common_witnesses hinc hC hc) hcov h₀ h₁
  exact ⟨q,hq,hq',α,hα,hi none,fun i => hi (some i)⟩

set_option maxHeartbeats 600000 in
theorem recover_finite (par : Parameters d N H D R Z G E) (law : Law N Z A r μ)
    (hs : (H:ℝ) ≤ Z*S.card) (hbox : S ⊆ side H)
    (hsub : ∀ w ∈ A, P w ⊆ S)
    (hinc : ∀ w ∈ A, ∀ z ∈ P w, NearZ (z*φ w-r w*θ z) E)
    (hfreq : ∀ z ∈ S, 1 ≤ Z*∑ w ∈ fiber A P z, μ w) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ 8*D*G^2 ∧ ∃ α : ℝ, ∃ I ⊆ S,
      (H:ℝ) ≤ 8*D^2*G*I.card ∧
        ∀ z ∈ I, NearZ (Q*θ z-α*z) (maxError d N D G E) := by
  have hz := lt_of_lt_of_le zero_lt_one par.hz
  have hg := lt_of_lt_of_le zero_lt_one par.hg
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at hs
    exact (not_le.mpr (by exact_mod_cast par.hH)) hs
  have he : 4*Z*(Z*(2*((H:ℝ)/G)+1)) ≤ S.card :=
    le_of_mul_le_mul_left (par.hexception.trans hs) hz
  obtain ⟨a,ha,t,_,hna,hsize,hgcd,B,hB,hb,hpop⟩ := choose_anchors
    par.hz hg par.hH par.hn par.hcap hne hbox he hsub law.nonneg law.total hfreq
  obtain ⟨T,hT,ht,h⟩ := popular_covers hna (side_natAbs (hbox ha))
    par.hr par.hd par.hsize hbox hz hs par.hlarge hsub law.nonneg law.total hB hb hpop
  have hfit (x) (hx : x ∈ T) : ∃ q : ℕ, 0 < q ∧ q ≤ 8*D*Int.gcd a t ∧
      Fitted a t θ (tupleError d N D (Int.gcd a t) R G E) x q := by
    obtain ⟨hcov,C,hC,hm,hc⟩ := h x hx
    exact fit_covered par law hinc hbox hsub hna hsize hgcd hcov hC hm hc
  have hat : a ∈ side N := by
    have := mem_Icc.mp (hbox ha)
    have := par.hn
    exact mem_Icc.mpr (by omega)
  have hsmall := (precision_lemmas hat (par.hH.trans_le par.hn) par.hr hgcd
    par.he par.hbudget).2.2
  obtain ⟨Q,hQ,hQ',α,I,hI,hi,hz'⟩ := compare_tuples
    (lt_of_lt_of_le (by decide : 0 < 3) par.hd) hne hT (loss_pos d hz).le ht
    hna (Nat.mul_pos (Nat.mul_pos (by decide) par.hD) (Int.gcd_pos_of_ne_zero_left _ hna))
    hsmall hfit
  refine ⟨Q,hQ,?_,α,I,hI,?_,fun z hz => (hz' z hz).mono (error_le par.hr hgcd par.he)⟩
  · apply le_trans (Nat.cast_le.mpr hQ')
    push_cast
    rw [sq,mul_assoc (8*(D:ℝ))]
    gcongr
  · apply le_trans (hs.trans (mul_le_mul_of_nonneg_left hi hz.le))
    push_cast
    calc
      _ = (Z*tupleLoss d Z)*(8*(D:ℝ)*Int.gcd a t)*I.card := by ring
      _ ≤ (D:ℝ)*(8*D*G)*I.card := by
        have := par.hspatial
        gcongr
      _ = _ := by ring

theorem recover_incidence (par : Parameters d N H D R Z G E) (law : Law N Z A r μ)
    (hs : (H:ℝ) ≤ Z*S.card) (hbox : S ⊆ side H)
    (hfreq : ∀ z ∈ S, 1 ≤ Z*∑ w ∈ A.filter (fun w => NearZ (z*φ w-r w*θ z) E), μ w) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ 8*D*G^2 ∧ ∃ α : ℝ, ∃ I ⊆ S,
      (H:ℝ) ≤ 8*D^2*G*I.card ∧
        ∀ z ∈ I, NearZ (Q*θ z-α*z) (maxError d N D G E) := by
  let F := fun w => S.filter (fun z => NearZ (z*φ w-r w*θ z) E)
  refine recover_finite par law hs hbox (P:=F) (φ:=φ)
    (fun _ _ => filter_subset _ _) (fun _ _ _ hz => (mem_filter.mp hz).2) ?_
  intro z hz
  simpa only [fiber,F,mem_filter,hz,true_and] using hfreq z hz

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeScales -/

section

/-! Explicit inequalities for d = 1999 further coordinates (2001 in all). -/
open Finset
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {Z G V : ℝ} {D R H n : ℕ}

theorem ceil_double {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  linarith only [hx,Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

theorem exception_small (hz : 12 ≤ Z) (hH : Z^4 ≤ (H:ℝ)) :
    Z*(4*Z*(Z*(2*((H:ℝ)/Z^4)+1))) ≤ (H:ℝ) := by
  have hp : 0 < Z := by linarith
  field_simp
  linarith only [hH,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg H)]

theorem tuple_loss_le (hz : 128 ≤ Z) : Z*tupleLoss 1999 Z ≤ Z^4010 := by
  have hp : 1 ≤ Z := by linarith
  have hp' : 0 < Z := by linarith
  have h : 2*Z ≤ Z^2 := by nlinarith
  unfold tupleLoss anchorLoss
  calc
    _ = 128*Z^4*(2*Z)^1999 := by generalize (2*Z)^1999 = x; ring
    _ ≤ Z*Z^4*(Z^2)^1999 := by gcongr
    _ = Z^4003 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

theorem coefficients_large (hz : 12 ≤ Z) :
    4*(12*Z^2)^1999 ≤ Z^9000 := by
  have hp : 1 ≤ Z := by linarith
  have hp' : 0 < Z := by linarith
  calc
    _ ≤ Z*(Z*Z^2)^1999 := by gcongr; linarith
    _ = Z^5998 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

theorem cost_le (hz : 100000000 ≤ Z) (hv : V ≤ Z) (hv' : 0 ≤ V)
    (hd : (D:ℝ) ≤ Z^4011) :
    100000000*(D:ℝ)^2*(Z^4)^3*V ≤ Z^9000 := by
  have hp : 1 ≤ Z := by linarith
  have hp' : 0 < Z := by linarith
  calc
    _ ≤ Z*(Z^4011)^2*(Z^4)^3*Z := by gcongr
    _ = Z^8036 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

theorem budget_small {k : ℝ} (hk : 0 < k) (hg : 1 ≤ G) (hv : 0 ≤ V)
    (hc : 100000000*(D:ℝ)^2*G^3*V ≤ Z) (hzk : Z*R ≤ k) :
    budget 1999 D R G (V/k) ≤ 1 := by
  have hg' : 0 < G := by linarith
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by decide : 2 ≤ 3))
    (show 0 ≤ 100000000*(D:ℝ)^2*V by positivity)
  have h₀ : 98304000*(D:ℝ)^2*G^2*V ≤ Z := by
    linarith only [h,hc,show 0 ≤ (D:ℝ)^2*G^2*V by positivity]
  unfold budget
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg R),hzk]

theorem cost_controls {k : ℝ} (hk : 0 < k) (hn : 0 < n) (hd : 0 < D)
    (hg : 1 ≤ G) (hv : 1 ≤ V) (hc : 100000000*(D:ℝ)^2*G^3*V ≤ Z) :
    8*(D:ℝ)*G^2 ≤ Z ∧ 8*(D:ℝ)^2*G ≤ Z ∧
    maxError 1999 (2*n) D G (V/k) ≤ Z/(k*n) := by
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hg' : 0 < G := by linarith
  have hv' : 0 < V := by linarith
  constructor
  · apply le_trans _ hc
    rw [← mul_one (8*(D:ℝ)*G^2)]
    have h : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith
    have h' : G^2 ≤ G^3 := pow_le_pow_right₀ hg (by decide)
    gcongr; norm_num
  constructor
  · apply le_trans _ hc
    rw [← mul_one (8*(D:ℝ)^2*G)]
    have h : G ≤ G^3 := le_self_pow₀ hg (by decide)
    gcongr; norm_num
  unfold maxError
  push_cast
  field_simp
  linarith only [hc,show 0 ≤ (D:ℝ)^2*G^3*V by positivity]

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeParameters -/

section

open Finset Filter
noncomputable section
namespace IndependentPowerAudit.Lattice

/-- A compact set of scale inequalities with Z = V², V the incidence loss. -/
structure Scales (n H R : ℕ) (V : ℝ) : Prop where
  hv : 100000000 ≤ V
  hcap : Cap (2*n) (V^2)
  hr : (V^2)^9000 ≤ (R:ℝ)
  hH : R ≤ H
  hn : H ≤ n
  hsize : n ≤ R^1998
  hk : (V^2)^9000*R ≤ K n

variable {n H R : ℕ} {V : ℝ}

theorem scales_parameters (s : Scales n H R V) :
    ∃ D : ℕ, ∃ G : ℝ, Parameters 1999 (2*n) H D R (V^2) G (V/K n) ∧
      8*(D:ℝ)*G^2 ≤ V^20000 ∧ 8*(D:ℝ)^2*G ≤ V^20000 ∧
      maxError 1999 (2*n) D G (V/K n) ≤ V^20000/(K n*n) := by
  let Z := V^2
  let D := ⌈Z^4010⌉₊
  have hv : 1 ≤ V := by linarith only [s.hv]
  have hv' : 0 < V := by linarith only [hv]
  have hvz : V ≤ Z := le_self_pow₀ hv (by decide : (2:ℕ) ≠ 0)
  have hz := s.hv.trans hvz
  have hz' : 1 ≤ Z := hv.trans hvz
  have hz₀ : 0 < Z := by linarith only [hz']
  have hg : 1 ≤ Z^4 := one_le_pow₀ hz'
  have hr : Z^9000 ≤ (R:ℝ) := s.hr
  have hr' : 0 < R := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < Z^9000) hr)
  have hh : 0 < H := hr'.trans_le s.hH
  have hn : 0 < n := hh.trans_le s.hn
  have hk : 0 < K n := by unfold K; positivity
  have hd : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hD : (D:ℝ) ≤ Z^4011 := by
    apply le_trans (ceil_double (one_le_pow₀ hz'))
    rw [show (4011:ℕ) = 4010+1 by decide,pow_succ' Z 4010]
    exact mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
  have hN : 16*D ≤ 2*n := by
    have ht : 16*(D:ℝ) ≤ n := by
      calc
        _ ≤ Z*Z^4011 := by gcongr; linarith only [hz]
        _ = Z^4012 := by ring
        _ ≤ Z^9000 := pow_le_pow_right₀ hz' (by decide)
        _ ≤ R := hr
        _ ≤ n := by exact_mod_cast s.hH.trans s.hn
    exact (show 16*D ≤ n by exact_mod_cast ht).trans (by omega)
  have hc := cost_le hz hvz hv'.le hD
  have hy : Z^9000 ≤ V^20000 := by
    unfold Z
    rw [← pow_mul]
    exact pow_le_pow_right₀ hv (by decide)
  refine ⟨D,Z^4,?_,cost_controls hk hn hd hg hv (hc.trans hy)⟩
  refine ⟨hz',hg,by positivity,hh,s.hn.trans (by omega),hd,hN,hr',by decide,s.hcap,
    ?_,?_,?_,budget_small hk hg hv'.le hc s.hk,?_⟩
  · rw [show (1999:ℕ) = 1998+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right R (s.hn.trans s.hsize)
  · exact (coefficients_large (by linarith only [hz] : 12 ≤ Z)).trans hr
  · exact (tuple_loss_le (by linarith only [hz] : 128 ≤ Z)).trans (Nat.le_ceil _)
  · apply exception_small (by linarith only [hz] : 12 ≤ Z)
    exact (pow_le_pow_right₀ hz' (by decide : 4 ≤ 9000)).trans
      (hr.trans (by exact_mod_cast s.hH))

end IndependentPowerAudit.Lattice

end

end

/-! ## LatticeAsymptotic -/

section

/-! Choosing integer scales. All thresholds are uniform in the incidence law. -/
open Finset Filter
noncomputable section
namespace IndependentPowerAudit.Lattice

def boxSize (n : ℕ) := ⌈400*(2*radius n)⌉₊
def coeffSize (n : ℕ) := ⌈(n:ℝ)^(3/4000:ℝ)⌉₊

theorem boxSize_bounds {n : ℕ} (hn : 1 ≤ n) :
    400*(2*radius n) ≤ (boxSize n:ℝ) ∧ (boxSize n:ℝ) ≤ 801*radius n := by
  have h : 1 ≤ radius n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  refine ⟨Nat.le_ceil _,?_⟩
  unfold boxSize
  linarith only [h,Nat.ceil_lt_add_one (by linarith : 0 ≤ 400*(2*radius n))]

theorem coeffSize_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)^(3/4000:ℝ) ≤ (coeffSize n:ℝ) ∧
      (coeffSize n:ℝ) ≤ 2*(n:ℝ)^(3/4000:ℝ) :=
  ⟨Nat.le_ceil _,ceil_double (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))⟩

theorem cap_double {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Cap (2*n) (((n:ℝ)^c)^2) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (cap_eventually hc)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 2] with n hM' hn
  intro m hm hm'
  apply le_trans (hM (2*n) (by omega) m hm hm')
  have h : (2*n:ℕ) ≤ n^2 := by nlinarith
  have h' := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h : (_:ℝ) ≤ _) hc.le
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm _ c,
    Real.rpow_mul_natCast (by positivity)] at h'
  exact h'

theorem scales_eventually {c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/10^20) :
    ∀ᶠ n : ℕ in atTop, Scales n (boxSize n) (coeffSize n) ((n:ℝ)^c) := by
  have hs : c*2*9000 + 3/4000 < 1/1000 := by linarith
  have hv : ∀ᶠ n : ℕ in atTop, 100000000 ≤ (n:ℝ)^c := by
    simpa using absorb 100000000 hc
  filter_upwards [eventually_ge_atTop 1,hv,cap_double hc,
    absorb 801 (by norm_num : (999/1000:ℝ) < 1),absorb 2 hs] with n hn hv hcap hH hk
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  obtain ⟨hr,hr'⟩ := coeffSize_bounds hn
  obtain ⟨hb,hb'⟩ := boxSize_bounds hn
  have he : (((n:ℝ)^c)^2)^9000 = (n:ℝ)^(c*2*9000) := by
    rw [← Real.rpow_mul_natCast hn₀.le,← Real.rpow_mul_natCast hn₀.le]
    norm_num
  refine ⟨hv,hcap,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : c*2*9000 ≤ 3/4000)).trans hr
  · apply Nat.cast_le (α:=ℝ) |>.mp
    have h : (n:ℝ)^(3/4000:ℝ) ≤ radius n :=
      Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
    have h' : 0 ≤ radius n := by unfold radius; positivity
    linarith only [hr',h,h',hb]
  · rw [Real.rpow_one] at hH
    exact_mod_cast hb'.trans hH
  · have hr₀ := pow_le_pow_left₀ (by positivity) hr 1998
    rw [← Real.rpow_mul_natCast hn₀.le] at hr₀
    have h := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num :
      (1:ℝ) ≤ 3/4000*(1998:ℕ))
    rw [Real.rpow_one] at h
    exact_mod_cast h.trans hr₀
  · rw [he]
    apply (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (n:ℝ)^(c*2*9000))).trans
    rw [mul_left_comm,← Real.rpow_add hn₀]
    exact hk

end IndependentPowerAudit.Lattice

end

end

/-! ## Lattice -/

section

/-! The common-incidence implication of Q8 at the specified exponents. -/
open Finset Filter Classical
noncomputable section
namespace IndependentPowerAudit.Lattice
variable {n R : ℕ} {V : ℝ}

theorem recover_scaled {Ω : Type*} (s : Scales n (boxSize n) R V)
    (A : Finset Ω) (μ : Ω → ℝ) (r : Ω → ℤ) (φ : Ω → ℝ) (S : Finset ℤ) (θ : ℤ → ℝ)
    (hμ : ∀ w ∈ A, 0 ≤ μ w) (hm : ∑ w ∈ A, μ w ≤ 1)
    (hr : ∀ w ∈ A, r w ∈ side (2*n))
    (hmarg : ∀ z ∈ side (2*n), (n:ℝ)*∑ w ∈ A.filter (fun w => r w = z), μ w ≤ V)
    (hsize : 2*radius n ≤ V*S.card)
    (hbox : ∀ t ∈ S, |(t:ℝ)| ≤ 400*(2*radius n))
    (hfreq : ∀ t ∈ S, 1 ≤ V*∑ w ∈ A.filter
      (fun w => NearZ (t*φ w-r w*θ t) (V/K n)), μ w) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ V^20000 ∧ ∃ α : ℝ, ∃ I ⊆ S,
      2*radius n ≤ V^20000*I.card ∧
        ∀ t ∈ I, NearZ (Q*θ t-α*t) (V^20000/(K n*n)) := by
  obtain ⟨D,G,par,hq,hi,he⟩ := scales_parameters s
  have hv : 801 ≤ V := by linarith only [s.hv]
  have hv' : 1 ≤ V := by linarith only [hv]
  have hv₀ : 0 < V := by linarith only [hv]
  have law : Law (2*n) (V^2) A r μ := by
    refine ⟨hμ,hm,hr,?_⟩
    intro z hz
    push_cast
    nlinarith only [hmarg z hz,mul_le_mul_of_nonneg_right
      (show 2 ≤ V by linarith only [hv]) hv₀.le]
  have hn : 1 ≤ n := par.hH.trans_le s.hn
  obtain ⟨hb,hb'⟩ := boxSize_bounds hn
  have hp : 0 ≤ radius n := by unfold radius; positivity
  have hs : (boxSize n:ℝ) ≤ V^2*S.card := by
    linarith only [hb',mul_le_mul_of_nonneg_left hsize hv₀.le,
      mul_le_mul_of_nonneg_right hv hp,hp]
  have hu : S ⊆ side (boxSize n) := by
    intro t ht
    have h : |t| ≤ (boxSize n:ℤ) := by exact_mod_cast (hbox t ht).trans hb
    exact mem_Icc.mpr (abs_le.mp h)
  have hf (t) (ht : t ∈ S) : 1 ≤ V^2*∑ w ∈ A.filter
      (fun w => NearZ (t*φ w-r w*θ t) (V/K n)), μ w := by
    have h := mul_le_mul_of_nonneg_left (hfreq t ht) hv₀.le
    rw [mul_one,← mul_assoc,← sq] at h
    exact hv'.trans h
  obtain ⟨Q,hQ,hQ',α,I,hI,hl,h⟩ := recover_incidence (φ:=φ) (θ:=θ) par law hs hu hf
  refine ⟨Q,hQ,hQ'.trans hq,α,I,hI,?_,fun t ht => (h t ht).mono he⟩
  exact (show 2*radius n ≤ (boxSize n:ℝ) by linarith only [hb,hp]).trans
    (hl.trans (mul_le_mul_of_nonneg_right hi (by positivity)))

theorem recover_eventually {c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/10^20) :
    ∀ᶠ n : ℕ in atTop,
      let Z := (n:ℝ)^c
      ∀ {Ω : Type*} (A : Finset Ω) (μ : Ω → ℝ) (r : Ω → ℤ) (φ : Ω → ℝ)
        (S : Finset ℤ) (θ : ℤ → ℝ),
      (∀ w ∈ A, 0 ≤ μ w) → (∑ w ∈ A, μ w ≤ 1) →
      (∀ w ∈ A, r w ∈ side (2*n)) →
      (∀ z ∈ side (2*n), (n:ℝ)*∑ w ∈ A.filter (fun w => r w = z), μ w ≤ Z) →
      2*radius n ≤ Z*S.card →
      (∀ t ∈ S, |(t:ℝ)| ≤ 400*(2*radius n)) →
      (∀ t ∈ S, 1 ≤ Z*∑ w ∈ A.filter
        (fun w => NearZ (t*φ w-r w*θ t) (Z/K n)), μ w) →
      ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ Z^20000 ∧ ∃ α : ℝ, ∃ I ⊆ S,
        2*radius n ≤ Z^20000*I.card ∧
          ∀ t ∈ I, NearZ (Q*θ t-α*t) (Z^20000/(K n*n)) := by
  filter_upwards [scales_eventually hc hmax] with n hs
  exact fun {_} => recover_scaled hs

end IndependentPowerAudit.Lattice

end

end

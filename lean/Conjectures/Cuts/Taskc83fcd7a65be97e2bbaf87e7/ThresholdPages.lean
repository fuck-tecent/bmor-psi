import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.CubicPack
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.CandidateSound
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Grid
noncomputable section

/-!
Packed cubic envelopes, one schedule per residue of the index modulo four.
A leaf is recorded as a 22-bit pair of its length and initial divisor index.
The balanced joining procedure and layout adapt wanyank, Apache-2.0,
Task6e0f1bf5168b5b9e6f14218d.MThr at 77ae03e9c.
-/
namespace QuadAP.ThresholdPages
open QuadAP.Cubic PrimePowerAP.WordOps QuadAP.Grid

/-- Only the upper test at the first node and the lower test at the last are unused. -/
def piece (q J n d : ℕ) (u : Bool) : P :=
  if n = 1 ∧ (if u then J = J0 q else J+1 = J0 q+Count q) then
    const (if u then 2^88 else -(2^88))
  else Candidate.poly q J n d u

def leafOk (q J n d : ℕ) : Bool :=
  decide (J0 q ≤ J ∧ J+4*(n-1) < J0 q+Count q ∧ n ≤ 2048 ∧ 4*n ≤ (Even4AP.rate q : ℕ)/128) &&
  stable q J n d &&
  decide (0 ≤ (Regs.data q d).il ∧ 0 ≤ (Regs.data q d).iu) &&
  (piece q J n d false).ok n && (piece q J n d true).ok n

def lower (z : ℕ) : ℕ := z &&& 4095
def divisor (z : ℕ) : ℕ := (z >>> 12) &&& 1023
def right (z k : ℕ) : ℕ := z >>> (22 <<< k)

def len : ℕ → ℕ → ℕ
  | 0, z => lower z
  | k+1, z => len k z + len k (right z k)

def walk (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, z, J => if lower z = 0 then true else leafOk q J (lower z) (divisor z)
  | k+1, z, J => walk q k z J && walk q k (right z k) (J+4*len k z)

def join (w m x y : ℕ) : ℕ := x + (y <<< (w*m))

def body (q w : ℕ) (u : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, z, J => if lower z = 0 then 0 else (piece q J (lower z) (divisor z) u).pack w (lower z)
  | k+1, z, J => join w (len k z) (body q w u k z J) (body q w u k (right z k) (J+4*len k z))

def check (q p k z : ℕ) : Bool :=
  (len k z == Count q / 4) && walk q k z (J0 q+p)

def word (q w p : ℕ) (u : Bool) (k z : ℕ) : ℕ :=
  body q w u k z (J0 q+p)

def Valid (q w J n : ℕ) (u : Bool) (x : ℕ) : Prop :=
  ∃ T : ℕ → ℕ, x = packed w n T ∧ Fits 94 n T ∧
    ∀ i < n, (if u then J0 q < J+4*i else J+4*i+1 < J0 q+Count q) →
      Gate q (J+4*i) u ((T i:ℤ)-2^89)

private theorem nil (q w J : ℕ) (u : Bool) : Valid q w J 0 u 0 := by
  refine ⟨fun _ => 0, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  simp [packed, PrimePowerAP.Packing.word]

theorem joined {q w J m n x y : ℕ} {u : Bool}
    (hl : Valid q w J m u x) (hr : Valid q w (J+4*m) n u y) :
    Valid q w J (m+n) u (join w m x y) := by
  obtain ⟨f,rfl,hf,lf⟩ := hl
  obtain ⟨g,rfl,hg,lg⟩ := hr
  let t (i : ℕ) := if i < m then f i else g (i-m)
  have ll : packed w m t = packed w m f := pack_congr w m (fun i hi => ite_eq_left hi)
  have rr : packed w n (fun j => t (m+j)) = packed w n g :=
    pack_congr w n (by intro j _; simp [t])
  refine ⟨t,?_,?_,?_⟩
  · unfold join
    rw [Nat.shiftLeft_eq,pow_mul, Nat.mul_comm _ ((2^w)^m)]
    exact ((congrArg₂ (· + ·) ll (congrArg ((2^w)^m * ·) rr)).symm.trans
      (PrimePowerAP.Packing.split (2^w) m n t).symm)
  · intro i hi
    by_cases h : i < m
    · simpa only [t,ite_eq_left h] using hf i h
    · simpa only [t,ite_eq_right h] using hg (i-m) (by omega)
  · intro i hi h
    by_cases hlt : i < m
    · simpa only [t,ite_eq_left hlt] using lf i hlt h
    · have e : J+4*i = J+4*m+4*(i-m) := by omega
      rw [e] at h ⊢
      simpa only [t,ite_eq_right hlt] using lg (i-m) (by omega) h

theorem leaf_sound {q w J n d : ℕ} (hm : Even4AP.Good q) (hw : 96 ≤ w)
    (ok : leafOk q J n d = true) (u : Bool) :
    Valid q w J n u ((piece q J n d u).pack w n) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hl,hu,hcap,hn⟩,hst⟩,hil,hiu⟩,hlow⟩,hup⟩ := ok
  have fit : (piece q J n d u).ok n = true := by cases u <;> assumption
  refine ⟨_,pack_eq _ hw hcap fit,value_fits _ fit,?_⟩
  intro i hi ht
  rw [value_eq _ fit hi]
  have he : piece q J n d u = Candidate.poly q J n d u := by
    unfold piece
    apply ite_eq_right
    intro bad
    cases u <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ht bad <;> omega
  rw [he]
  exact Candidate.poly_ok hm hl hu hn hst hil hiu u hi

theorem walk_sound {q w : ℕ} (hm : Even4AP.Good q) (hw : 96 ≤ w)
    (u : Bool) {k z J : ℕ} (ok : walk q k z J = true) :
    Valid q w J (len k z) u (body q w u k z J) := by
  induction k generalizing z J with
  | zero =>
    rw [walk] at ok
    rw [len,body]
    by_cases h : lower z = 0
    · rw [ite_eq_left h, h]
      exact nil q w J u
    rw [ite_eq_right h] at ok ⊢
    exact leaf_sound hm hw ok u
  | succ k ih =>
    rw [walk,Bool.and_eq_true] at ok
    rw [len,body]
    exact joined (ih ok.1) (ih ok.2)

theorem ok_sound {q w p : ℕ} (hm : Even4AP.Good q) (hw : 96 ≤ w)
    {k z : ℕ} (ok : check q p k z = true) (u : Bool) :
    ∃ T : ℕ → ℕ, word q w p u k z = packed w (Count q / 4) T ∧ Fits 94 (Count q / 4) T ∧
      ∀ i < Count q / 4, (if u then 0 < p+4*i else p+4*i+1 < Count q) →
        Gate q (J0 q+p+4*i) u ((T i:ℤ)-2^89) := by
  rw [check, Bool.and_eq_true,beq_iff_eq] at ok
  have h := walk_sound hm hw u ok.2
  rw [ok.1] at h
  obtain ⟨f,he,hf,hg⟩ := h
  refine ⟨f,he,hf,?_⟩
  intro i hi ht
  apply hg i hi
  cases u <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ht ⊢ <;> omega

theorem four_phases (q : ℕ) : 4*(Count q / 4) = Count q := by
  unfold Count
  omega

theorem last_phase (q : ℕ) {i : ℕ} (hi : i+1 = Count q / 4) :
    3+4*i+1 = Count q := by
  have := four_phases q
  omega

def Certified (q w : ℕ) (thr : ℕ → Bool → ℕ) : Prop :=
  ∀ p < 4, ∀ u : Bool, ∃ T : ℕ → ℕ,
    thr p u = packed w (Count q / 4) T ∧ Fits 94 (Count q / 4) T ∧
      ∀ i < Count q / 4, (if u then 0 < p+4*i else p+4*i+1 < Count q) →
        Gate q (J0 q+p+4*i) u ((T i:ℤ)-2^89)

end QuadAP.ThresholdPages

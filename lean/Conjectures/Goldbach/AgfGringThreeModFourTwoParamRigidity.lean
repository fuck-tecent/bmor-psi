import Mathlib
import Conjectures.Goldbach.OddPrimeInterpolation

/- Adapted from Conjectures.Goldbach.OddPrimeInterpolation in goldbach-proofs
   (Apache-2.0, including its credited DFQDZZ and OAI estimates).
   We project both measures onto 3 modulo 4, sample differences in steps of
   twelve, then interpolate separately in the classes 7 and 11 modulo 12. -/

open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace ThreeFourRigidity

variable {H : Type*} [AddCommGroup H]

def OddP (p : ℕ) : Prop := Prime p ∧ p % 4 = 3

def Preserves (g : ℕ → H) : Prop :=
  ∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
    a % 4 = 3 → b % 4 = 3 → c % 4 = 3 → d % 4 = 3 →
    a + b = c + d → g a + g b = g c + g d

def Triple (a b : ℕ) : Prop :=
  ∃ p : ℕ, OddP p ∧ OddP (p + 12*a) ∧ OddP (p + 12*(a+b))

noncomputable def noTripleRow (N a : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun b => ¬ Triple a b)

noncomputable def classPrimes (K N a : ℕ) : Finset ℕ :=
  (Icc K N).filter (fun t => Prime t ∧ t % 12 = a % 12)

def Supply : Prop :=
  ∀ K : ℕ, ∃ N r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
    (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
    16*r < (classPrimes K N 11).card ∧
    16*r < (classPrimes K N 7).card

noncomputable def diff12 (g : ℕ → H) (d : ℕ) : H :=
  if h : ∃ p : ℕ, OddP p ∧ OddP (p + 12*d) then
    g (Classical.choose h + 12*d) - g (Classical.choose h)
  else 0

lemma diff12_at (g : ℕ → H) (hg : Preserves g) {p d : ℕ}
    (hp : OddP p) (hq : OddP (p + 12*d)) :
    diff12 g d = g (p + 12*d) - g p := by
  classical
  have hw : ∃ z : ℕ, OddP z ∧ OddP (z + 12*d) := ⟨p,hp,hq⟩
  let z := Classical.choose hw
  have hz : OddP z ∧ OddP (z + 12*d) := Classical.choose_spec hw
  have he : g (z + 12*d) + g p = g (p + 12*d) + g z :=
    hg (z + 12*d) p (p + 12*d) z
      hz.2.1 hp.1 hq.1 hz.1.1
      hz.2.2 hp.2 hq.2 hz.1.2 (by omega)
  rw [diff12, dite_eq_left hw]
  change g (z + 12*d) - g z = g (p + 12*d) - g p
  calc
    _ = (g (z + 12*d) + g p) - (g z + g p) := by abel
    _ = _ := by rw [he]; abel

lemma diff12_add (g : ℕ → H) (hg : Preserves g) {a b : ℕ}
    (ht : Triple a b) :
    diff12 g (a+b) = diff12 g a + diff12 g b := by
  obtain ⟨p,hp,ha,hab⟩ := ht
  have he : p + 12*a + 12*b = p + 12*(a+b) := by omega
  have hb : OddP (p + 12*a + 12*b) := by rwa [he]
  rw [diff12_at g hg (p:=p) (d:=a+b) hp hab,
      diff12_at g hg (p:=p) (d:=a) hp ha,
      diff12_at g hg (p:=p+12*a) (d:=b) ha hb, he]
  abel

lemma repair_diff12 (g : ℕ → H) (hg : Preserves g) {N r : ℕ}
    (hr : 128*r ≤ N)
    (herr : (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 8*r ∧
      ∀ x ≤ N/4, x ∉ P → diff12 g x = x • c := by
  classical
  apply OddRepair.repair (diff12 g) hr
  apply le_trans _ herr
  refine sum_le_sum ?_
  intro a _
  apply card_le_card
  intro b hb
  obtain ⟨hb,hne⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,fun ht => hne (diff12_add g hg ht)⟩

lemma walk12 (g : ℕ → H) (hg : Preserves g)
    {K N r : ℕ} {c : H} {P : Finset ℕ}
    (hP : P.card ≤ 8*r)
    (hlin : ∀ x ≤ N/4, x ∉ P → diff12 g x = x • c)
    (p a d : ℕ) (hp : OddP p) (ha : OddP a)
    (hpK : p ≤ K) (hpa : p = a + 12*d)
    (hmany : 16*r < (classPrimes K N a).card) :
    g p = g a + d • c := by
  classical
  let W : ℕ → Finset ℕ := fun x => P.image (fun i => x + 12*i)
  have hW (x : ℕ) : (W x).card ≤ P.card := card_image_le
  have ex : ∃ t ∈ classPrimes K N a, t ∉ W p ∪ W a := by
    by_contra! h
    have hsub : classPrimes K N a ⊆ W p ∪ W a := fun t ht => h t ht
    have hle := card_le_card hsub
    have huni := card_union_le (W p) (W a)
    have hp' := hW p
    have ha' := hW a
    omega
  obtain ⟨t,ht,htbad⟩ := ex
  obtain ⟨htI,htprime,htmod⟩ := mem_filter.mp ht
  obtain ⟨htK,htN⟩ := mem_Icc.mp htI
  let m := t/12 - (a/12+d)
  have htp : t = p + 12*m := by
    have hdivt := Nat.mod_add_div t 12
    have hdiva := Nat.mod_add_div a 12
    dsimp [m]
    omega
  have hta : t = a + 12*(d+m) := by omega
  have hto : t % 4 = 3 := by have := hp.2; omega
  have htOP : OddP t := ⟨htprime,hto⟩
  have hmP : m ∉ P := by
    intro hm
    apply htbad
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m,hm,htp.symm⟩))
  have hdmP : d+m ∉ P := by
    intro hdm
    apply htbad
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d+m,hdm,hta.symm⟩))
  have hmt : OddP (p + 12*m) := by rwa [← htp]
  have hdmt : OddP (a + 12*(d+m)) := by rwa [← hta]
  have ep : g t - g p = m • c := by
    have e := diff12_at g hg (p:=p) (d:=m) hp hmt
    rw [← htp] at e
    exact e.symm.trans (hlin m (by omega) hmP)
  have ea : g t - g a = d • c + m • c := by
    have e := diff12_at g hg (p:=a) (d:=d+m) ha hdmt
    rw [← hta] at e
    rw [← e, hlin (d+m) (by omega) hdmP, add_nsmul]
  calc
    g p = g a + ((g t - g a) - (g t - g p)) := by abel
    _ = _ := by rw [ea,ep]; abel

lemma classMass_interval (K N a : ℕ) (hKN : K ≤ N) :
    classMass (N+1) 12 (a % 12) - classMass K 12 (a % 12) =
      ∑ t ∈ classPrimes K N a, Real.log (t : ℝ) := by
  classical
  let F : ℕ → ℝ := fun t =>
    if t % 12 = a % 12 then primeWeight t else 0
  have he := Finset.sum_Ico_eq_sub F (show K ≤ N+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at he
  calc
    _ = ∑ t ∈ Icc K N, F t := by
      simpa only [classMass, Finset.sum_filter, F] using he.symm
    _ = _ := by
      unfold classPrimes
      rw [Finset.sum_filter]
      refine sum_congr rfl ?_
      intro t _
      by_cases hp : Nat.Prime t <;>
        by_cases hm : t % 12 = a % 12 <;>
          simp [F, primeWeight, ← Nat.prime_iff, hp, hm]

lemma classMass_interval_le (K N a : ℕ) (hKN : K ≤ N) :
    classMass (N+1) 12 (a % 12) - classMass K 12 (a % 12) ≤
      ((classPrimes K N a).card : ℝ) * Real.log N := by
  rw [classMass_interval K N a hKN]
  calc
    _ ≤ ∑ _t ∈ classPrimes K N a, Real.log N := by
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨htI,hp,_⟩ := mem_filter.mp ht
      have hpos : (0 : ℝ) < t :=
        Nat.cast_pos.mpr (Nat.prime_iff.mpr hp).pos
      exact Real.log_le_log hpos
        (by exact_mod_cast (mem_Icc.mp htI).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Both errors are measured against the same N, even for the short initial segment of length K. -/
lemma class_many12 {K N r a : ℕ}
    (hKN : 4*K ≤ N)
    (hn : (0 : ℝ) < N)
    (hL : 128 ≤ Real.log N)
    (hr : (r : ℝ) * (Real.log N)^2 ≤ N)
    (ha : (a % 12).Coprime 12)
    (hi : |classError (N+1) 12 (a % 12)| ≤
      (N : ℝ) / (Real.log N)^2)
    (lo : |classError K 12 (a % 12)| ≤
      (N : ℝ) / (Real.log N)^2) :
    16*r < (classPrimes K N a).card := by
  have hφ : (12 : ℕ).totient = 4 := by decide
  have hi' := (abs_le.mp hi).1
  have lo' := (abs_le.mp lo).2
  rw [classError, ite_eq_left ha, hφ] at hi' lo'
  push_cast at hi' lo'
  have hL0 : 0 < Real.log N := by linarith
  have hKN' : (4 : ℝ)*K ≤ N := by exact_mod_cast hKN
  have hsq : (64 : ℝ) ≤ (Real.log N)^2 := by
    nlinarith only [hL, sq_nonneg (Real.log N - 128)]
  have herr : (N : ℝ)/(Real.log N)^2 ≤ (N : ℝ)/64 :=
    div_le_div_of_nonneg_left hn.le (by norm_num) hsq
  have hmass : 9*(N : ℝ)/64 ≤
      classMass (N+1) 12 (a % 12) - classMass K 12 (a % 12) := by
    linarith only [hi',lo',hKN',herr]
  have hcount := hmass.trans (classMass_interval_le K N a (by omega))
  have hrL : 128 * ((r : ℝ) * Real.log N) ≤ N := by
    calc
      _ ≤ (r : ℝ) * (Real.log N)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hL
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hL0.le)]
      _ ≤ _ := hr
  by_contra! h
  have h' : ((classPrimes K N a).card : ℝ) ≤ 16*(r : ℝ) := by
    exact_mod_cast h
  have hsmall := hcount.trans
    (mul_le_mul_of_nonneg_right h' hL0.le)
  linarith only [hsmall,hrL,hn]

lemma twelve_le_cutoff {N : ℕ} (hN : 8 ≤ N) :
    12 ≤ cutoff 64 N := by
  have hlog : 2 ≤ Nat.log 2 (N+2) :=
    Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
      (by norm_num; omega)
  unfold cutoff
  calc
    12 ≤ (2 : ℕ)^64 := by norm_num
    _ ≤ (Nat.log 2 (N+2))^64 := Nat.pow_le_pow_left hlog 64

/-- The only remaining input is the quantified missing-triple estimate. -/
theorem supply_of_missing
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4) :
    Supply := by
  intro K
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto
      (fun N : ℕ => (Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := hratio.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  suffices h : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
      16*r < (classPrimes K N 11).card ∧
      16*r < (classPrimes K N 7).card by
    exact h.exists
  filter_upwards [hbad, OddSieve.tiny_classes 2,
    eventually_ge_atTop (8 : ℕ), eventually_ge_atTop (4*K),
    hlog.eventually_ge_atTop 128, hsmall] with N hb hc h8 hK hL hs
  change (128 : ℝ) ≤ Real.log N at hL
  change (Real.log N)^2 / (N : ℝ) < 1 at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlarge : (Real.log N)^2 < (N : ℝ) := (div_lt_one hn).mp hs
  let r := ⌊(N : ℝ)/(Real.log N)^2⌋₊
  have hb' : 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N :=
    OddRepair.floor_budget hn hL hlarge hb
  have hcut := twelve_le_cutoff h8
  have many (a : ℕ) (ha : (a % 12).Coprime 12) :
      16*r < (classPrimes K N a).card := by
    apply class_many12 (K:=K) (N:=N) (r:=r) (a:=a)
      hK hn hL hb'.2.2 ha
    · exact hc 12 (a % 12) (N+1) (by decide) hcut
        (Nat.mod_lt _ (by decide)) le_rfl
    · exact hc 12 (a % 12) K (by decide) hcut
        (Nat.mod_lt _ (by decide)) (by omega)
  exact ⟨r,by omega,hb'.1,hb'.2.1,
    many 11 (by decide),many 7 (by decide)⟩


theorem interpolates (hs : Supply) (g : ℕ → H) (hg : Preserves g)
    (p : ℕ) (hp : Nat.Prime p) (ho : p % 4 = 3) :
    g p = g 3 + ((p - 3) / 4) • (g 7 - g 3) := by
  by_cases heq : p = 3
  · subst p
    norm_num
  have hpOP : OddP p := ⟨hp.prime,ho⟩
  have h7 : OddP 7 := ⟨Nat.prime_iff.mp (by decide),rfl⟩
  have h11 : OddP 11 := ⟨Nat.prime_iff.mp (by decide),rfl⟩
  have h19 : OddP 19 := ⟨Nat.prime_iff.mp (by decide),rfl⟩
  have h3 : OddP 3 := ⟨Nat.prime_iff.mp (by decide),rfl⟩
  obtain ⟨N,r,_,hr,herr,h11many,h7many⟩ := hs (p+19)
  obtain ⟨c,P,hP,hlin⟩ := repair_diff12 g hg hr herr
  have e19 : g 19 = g 7 + c := by
    simpa only [one_nsmul] using
      (walk12 g hg (K:=p+19) hP hlin 19 7 1 h19 h7 (by omega) rfl h7many)
  have e : g 3 + g 11 = g 7 + g 7 :=
    hg 3 11 7 7 h3.1 h11.1 h7.1 h7.1 rfl rfl rfl rfl rfl
  have e' : g 3 + g 19 = g 11 + g 11 :=
    hg 3 19 11 11 h3.1 h19.1 h11.1 h11.1 rfl rfl rfl rfl rfl
  have e11 : g 11 = g 3 + (2:ℕ) • (g 7 - g 3) := by
    calc
      _ = g 3 + g 11 - g 3 := by abel
      _ = _ := by rw [e]; abel
  have hc : c = (3:ℕ) • (g 7 - g 3) := by
    calc
      _ = (g 3 + g 19) - (g 3 + g 7) := by rw [e19]; abel
      _ = _ := by rw [e',e11]; abel
  have hmod : p % 3 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have hcl : p % 12 = 7 ∨ p % 12 = 11 := by omega
  let d := p / 12
  rcases hcl with ha|ha
  · have hw := walk12 g hg (K:=p+19) hP hlin p 7 d hpOP h7
      (by omega) (by dsimp [d]; omega) h7many
    have hd : (p-3)/4 = 1+3*d := by dsimp [d]; omega
    rw [hw,hd,add_nsmul,one_nsmul,mul_nsmul,← hc]
    abel
  · have hw := walk12 g hg (K:=p+19) hP hlin p 11 d hpOP h11
      (by omega) (by dsimp [d]; omega) h11many
    have hd : (p-3)/4 = 2+3*d := by dsimp [d]; omega
    rw [hw,hd,add_nsmul,mul_nsmul,← hc,e11]
    abel


open PolynomialTransfer OddPrimeTransfer
variable {N : ℕ} [NeZero N]

def sam12 (M : ℕ) (p : ℕ × ℕ) : ZMod M × ZMod M :=
  (-((12*p.1 : ℕ) : ZMod M), -((12*(p.1+p.2) : ℕ) : ZMod M))

lemma inj12 (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 12*(p.1+p.2) < N) :
    Set.InjOn (sam12 N) ↑S := by
  rintro ⟨i,j⟩ hi ⟨u,v⟩ hu he
  have h₁ := congrArg (fun z : ZMod N × ZMod N => (-z.1).val) he
  have h₂ := congrArg (fun z : ZMod N × ZMod N => (-z.2).val) he
  have hi' : 12*(i+j)<N := hs (i,j) hi
  have hu' : 12*(u+v)<N := hs (u,v) hu
  simp only [sam12, neg_neg] at h₁ h₂
  rw [ZMod.val_natCast_of_lt (show 12*i<N by omega),
      ZMod.val_natCast_of_lt (show 12*u<N by omega)] at h₁
  rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hu'] at h₂
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma sample12_le (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 12*(p.1+p.2) < N)
    (w : ZMod N × ZMod N → ℝ) (hw : ∀ q, 0 ≤ w q) :
    (∑ p ∈ S, w (sam12 N p)) ≤ ∑ q, w q := by
  classical
  rw [← sum_image (inj12 S hs)]
  exact sum_le_univ_sum_of_nonneg hw

lemma transfer_sample12 (f g : G N → ℝ) {ε B : ℝ}
    (h : ∀ r, ‖F f r - F g r‖ ≤ ε)
    (hf : E (fun t => f t ^ 2) ≤ B)
    (hg : E (fun t => g t ^ 2) ≤ B)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 12*(p.1+p.2) < N) :
    (∑ p ∈ S,
      (tr3 f f f (sam12 N p).1 (sam12 N p).2 -
       tr3 g g g (sam12 N p).1 (sam12 N p).2)^2) ≤
      9 * ε^2 * B^2 * (N : ℝ)^2 := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have he := transfer_common f g h hf hg
  simp only [E, ← sum_div] at he
  rw [div_le_iff₀ hpos, div_le_iff₀ hpos] at he
  refine (sample12_le S hs
    (fun q => (tr3 f f f q.1 q.2 - tr3 g g g q.1 q.2)^2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [Fintype.sum_prod_type_right]
  exact he.trans_eq (by ring)


lemma pad_exact (N : ℕ) (f : ℕ → ℝ) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    tr3 (pad24 (2*N) f) (pad24 (2*N) f) (pad24 (2*N) f)
      (sam12 (64*(2*N)+1) (a,b)).1 (sam12 (64*(2*N)+1) (a,b)).2 =
    (∑ k ∈ range (24*(2*N)+1),
      cut24 (2*N) f k * cut24 (2*N) f (k+12*a) *
        cut24 (2*N) f (k+12*(a+b))) / ((64*(2*N)+1 : ℕ) : ℝ) := by
  have h := pad24_tr3_exact (2*N) f (a:=2*a) (b:=2*b) (by omega) (by omega)
  simpa only [sam6,sam12,show 2*a+2*b = 2*(a+b) by omega, ← Nat.mul_assoc, show (6:ℕ)*2 = 12 by rfl] using h

lemma cut_good (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ≠ 0 → OddP k)
    {k : ℕ} (hk : cut24 (2*N) f k ≠ 0) : OddP k := by
  apply hf k
  intro he
  exact hk (by simp [cut24, he])

theorem pad_zero (N : ℕ) (f : ℕ → ℝ) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N)
    (hf : ∀ k, f k ≠ 0 → OddP k)
    (ht : ¬ Triple a b) :
    tr3 (pad24 (2*N) f) (pad24 (2*N) f) (pad24 (2*N) f)
      (sam12 (64*(2*N)+1) (a,b)).1 (sam12 (64*(2*N)+1) (a,b)).2 = 0 := by
  rw [pad_exact N f ha hb]
  have hz (k : ℕ) :
      cut24 (2*N) f k * cut24 (2*N) f (k+12*a) *
        cut24 (2*N) f (k+12*(a+b)) = 0 := by
    by_cases h₀ : cut24 (2*N) f k = 0
    · rw [h₀, zero_mul, zero_mul]
    by_cases h₁ : cut24 (2*N) f (k+12*a) = 0
    · rw [h₁, mul_zero, zero_mul]
    by_cases h₂ : cut24 (2*N) f (k+12*(a+b)) = 0
    · rw [h₂, mul_zero]
    exact (ht ⟨k,
      (cut_good N f hf h₀),
      (cut_good N f hf h₁),
      (cut_good N f hf h₂)⟩).elim
  rw [Finset.sum_eq_zero (fun k _ => hz k), zero_div]


lemma pad_lower (N : ℕ) (g : ℕ → ℝ) {a b : ℕ} {A : ℝ}
    (ha : a ≤ N) (hb : b ≤ N)
    (hg : ∀ k, 0 ≤ g k)
    (hA : A ≤ ∑ k ∈ range (2*N), g k * g (k+12*a) * g (k+12*(a+b))) :
    A / ((64*(2*N)+1 : ℕ) : ℝ) ≤
      tr3 (pad24 (2*N) g) (pad24 (2*N) g) (pad24 (2*N) g)
        (sam12 (64*(2*N)+1) (a,b)).1 (sam12 (64*(2*N)+1) (a,b)).2 := by
  have h := pad24_tr3_lower (2*N) g (a:=2*a) (b:=2*b) (A:=A) (by omega) (by omega) hg
  simpa only [sam6,sam12,show 2*a+2*b = 2*(a+b) by omega, ← Nat.mul_assoc,
    show (6:ℕ)*2 = 12 by rfl] using (h (by
      simpa only [show 2*a+2*b = 2*(a+b) by omega, ← Nat.mul_assoc,
        show (6:ℕ)*2 = 12 by rfl] using hA))

theorem noTripleRow_bound (N : ℕ) (f g : ℕ → ℝ) (D A L : ℝ)
    (hfourier : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k ∈ range (24*(2*N)+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((k : ℝ) * θ)‖ ≤ D)
    (hf : ∀ k, f k ≠ 0 → OddP k)
    (hg : ∀ k, 0 ≤ g k)
    (hf2 : ∀ k ≤ 24*(2*N), (f k)^2 ≤ L^2)
    (hg2 : ∀ k ≤ 24*(2*N), (g k)^2 ≤ L^2)
    (hmodel : ∀ a b : ℕ,
      A ≤ ∑ k ∈ range (2*N), g k * g (k+12*a) * g (k+12*(a+b)))
    (hA : 0 ≤ A) :
    ((∑ a ∈ range (N+1),
        (noTripleRow N a).card : ℕ) : ℝ) *
      (A / ((64*(2*N)+1 : ℕ) : ℝ))^2 ≤
    9 * (D / ((64*(2*N)+1 : ℕ) : ℝ))^2 *
      (L^2)^2 * ((64*(2*N)+1 : ℕ) : ℝ)^2 := by
  have hs : ∀ p ∈ range (N+1) ×ˢ range (N+1),
      12*(p.1+p.2) < 64*(2*N)+1 := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := mem_range.mp hp₁
    have h₂ := mem_range.mp hp₂
    omega
  have htr := transfer_sample12 (pad24 (2*N) f) (pad24 (2*N) g)
    (pad24_fourier_le (2*N) f g hfourier)
    (pad24_square_bound (2*N) f L hf2)
    (pad24_square_bound (2*N) g L hg2)
    (range (N+1) ×ˢ range (N+1)) hs
  refine le_trans ?_ htr
  rw [Finset.sum_product, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a ≤ N := Nat.le_of_lt_succ (mem_range.mp ha)
  calc
    _ = ∑ b ∈ range (N+1),
        if ¬ Triple a b then
          (A / ((64*(2*N)+1 : ℕ) : ℝ))^2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' : b ≤ N := Nat.le_of_lt_succ (mem_range.mp hb)
      split
      · rename_i ht
        rw [pad_zero N f ha' hb' hf ht, zero_sub, neg_sq]
        exact pow_le_pow_left₀
          (div_nonneg hA (Nat.cast_nonneg _))
          (pad_lower N g ha' hb' hg (hmodel a b)) 2
      · exact sq_nonneg _


open OddSieve InterpSieve

def mask (w : ℕ → ℝ) (k : ℕ) : ℝ := if k % 4 = 3 then w k else 0

private def shiftZero (p t : ℕ) : Finset ℕ :=
  (range p).filter (fun r => p ∣ r + t)

private def tripleBad (a b p : ℕ) : Finset ℕ :=
  (shiftZero p 0 ∪ shiftZero p (12*a)) ∪ shiftZero p (12*(a+b))

private lemma shiftZero_card (p t : ℕ) :
    (shiftZero p t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi0, hid⟩ := mem_filter.mp hi
  obtain ⟨hj0, hjd⟩ := mem_filter.mp hj
  have hi' : i + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hid
  have hj' : j + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hjd
  have h : i ≡ j [MOD p] :=
    Nat.ModEq.add_right_cancel' t (hi'.trans hj'.symm)
  exact h.eq_of_lt_of_lt (mem_range.mp hi0) (mem_range.mp hj0)

private lemma shiftZero_mem {p : ℕ} (hp : 0 < p) (k t : ℕ) :
    k % p ∈ shiftZero p t ↔ p ∣ k + t := by
  have e : (k % p + t) % p = (k + t) % p :=
    (Nat.mod_modEq k p).add_right t
  unfold shiftZero
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt k hp)]
  simp only [Nat.dvd_iff_mod_eq_zero, e]

private lemma tripleBad_card (a b p : ℕ) :
    (tripleBad a b p).card ≤ 3 := by
  unfold tripleBad
  calc
    _ ≤ (shiftZero p 0 ∪ shiftZero p (12*a)).card +
          (shiftZero p (12*(a+b))).card :=
      Finset.card_union_le _ _
    _ ≤ ((shiftZero p 0).card + (shiftZero p (12*a)).card) +
          (shiftZero p (12*(a+b))).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 :=
      Nat.add_le_add
        (Nat.add_le_add (shiftZero_card _ _) (shiftZero_card _ _))
        (shiftZero_card _ _)
    _ = 3 := by norm_num

private lemma tripleBad_small (a b p : ℕ) (h12 : p ∣ 12) :
    (tripleBad a b p).card ≤ 1 := by
  have ha : p ∣ 12*a := dvd_mul_of_dvd_left h12 a
  have hb : p ∣ 12*(a+b) := dvd_mul_of_dvd_left h12 (a+b)
  have e : tripleBad a b p = shiftZero p 0 := by
    ext i
    simp only [tripleBad, shiftZero, mem_union, mem_filter, Nat.add_zero,
      Nat.dvd_add_left ha, Nat.dvd_add_left hb]
    tauto
  rw [e]
  exact shiftZero_card _ _

private lemma triple_valid (Q a b : ℕ) :
    InterpSieve.Valid Q (tripleBad a b) (ps Q) := by
  intro p hp
  obtain ⟨hpr, hpQ⟩ := mem_ps.mp hp
  refine ⟨hpr, hpQ, ?_, tripleBad_card a b p⟩
  unfold tripleBad shiftZero
  exact Finset.union_subset
    (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)

private lemma tripleBad_mem {p : ℕ} (hp : 0 < p) (k a b : ℕ) :
    k % p ∈ tripleBad a b p ↔
      (p ∣ k ∨ p ∣ k + 12*a) ∨ p ∣ k + 12*(a+b) := by
  simp only [tripleBad, mem_union, shiftZero_mem hp, Nat.add_zero]


lemma triple_raw (Q N a b : ℕ) :
    raw (tripleBad a b) (restP Q 4) N 4 3 =
      ∑ k ∈ range N,
        mask (weight Q) k * mask (weight Q) (k+12*a) *
          mask (weight Q) (k+12*(a+b)) := by
  unfold raw
  refine sum_congr rfl fun k hk => ?_
  by_cases h : k % 4 = 3
  · have ha : (k+12*a) % 4 = 3 := by omega
    have hb : (k+12*(a+b)) % 4 = 3 := by omega
    have pass (t : ℕ) (ht : t % 4 = 3) :
        (∀ p ∈ ps Q, ¬ p ∣ t) ↔ (∀ p ∈ restP Q 4, ¬ p ∣ t) := by
      simpa only [mem_singleton, Nat.dvd_iff_mod_eq_zero] using
        (kept_class (Q:=Q) (by decide : 0 < (4:ℕ)) (by decide : Nat.Coprime 3 4) ht)
    have equiv : (∀ p ∈ restP Q 4, k % p ∉ tripleBad a b p) ↔
        (∀ p ∈ ps Q, ¬ p ∣ k) ∧
        (∀ p ∈ ps Q, ¬ p ∣ k + 12*a) ∧
        (∀ p ∈ ps Q, ¬ p ∣ k + 12*(a+b)) := by
      rw [pass _ h,pass _ ha,pass _ hb]
      have hm (p : ℕ) (hp : p ∈ restP Q 4) :=
        tripleBad_mem (mem_ps.mp (mem_sdiff.mp hp).1).1.pos k a b
      constructor
      · intro hh
        exact ⟨fun p hp hd => hh p hp ((hm p hp).mpr (Or.inl (Or.inl hd))),
          fun p hp hd => hh p hp ((hm p hp).mpr (Or.inl (Or.inr hd))),
          fun p hp hd => hh p hp ((hm p hp).mpr (Or.inr hd))⟩
      · rintro ⟨h₀,h₁,h₂⟩ p hp hx
        rcases (hm p hp).mp hx with (hd | hd) | hd
        · exact h₀ p hp hd
        · exact h₁ p hp hd
        · exact h₂ p hp hd
    simp only [h, true_and, equiv, mask, ha, hb, ite_true, weight]
    split_ifs <;> first | norm_num1; done | exfalso; tauto
  · simp [mask,h]

private lemma fifth_bound {u : ℝ} (h0 : 0 ≤ u) (h5 : 5*u ≤ 1) :
    (1-u)^5 ≤ 1-3*u := by
  have h₂ : 0 ≤ 10 - 5*u + u^2 := by
    linarith [sq_nonneg u]
  have h₃ : 0 ≤ 1 - 5*u := by linarith
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ u^3 * (10 - 5*u + u^2) + 2*u * (1 - 5*u) := by positivity
    _ = 1 - 3*u - (1-u)^5 := by ring

private lemma triple_factor (a b p : ℕ) (hp : p.Prime) :
    (1 - 1/(p : ℝ))^5 ≤
      1 - ((tripleBad a b p).card : ℝ) / p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have h0 : 0 ≤ 1 - 1/(p : ℝ) :=
    sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  have h1 : 1 - 1/(p : ℝ) ≤ 1 :=
    sub_le_self _ (by positivity)
  by_cases h5 : 5 ≤ p
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hu : 5 * (1/(p : ℝ)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hp0).mpr hp5
    have hc : ((tripleBad a b p).card : ℝ) ≤ 3 := by
      exact_mod_cast tripleBad_card a b p
    calc
      _ ≤ 1 - 3 * (1/(p : ℝ)) := fifth_bound (by positivity) hu
      _ = 1 - 3/(p : ℝ) := by rw [mul_one_div]
      _ ≤ _ := sub_le_sub_left
        (div_le_div_of_nonneg_right hc hp0.le) 1
  · have hp2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have h23 : p = 2 ∨ p = 3 := by omega
    have h12 : p ∣ 12 := by
      rcases h23 with rfl | rfl <;> decide
    have hc : ((tripleBad a b p).card : ℝ) ≤ 1 := by
      exact_mod_cast tripleBad_small a b p h12
    exact (pow_le_of_le_one h0 h1 (by decide : (5 : ℕ) ≠ 0)).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right hc hp0.le) 1)


lemma triple_model (Q N a b : ℕ) (h4 : 4 ≤ Q) :
    (N:ℝ) * rho (ps Q)^5 ≤ model (tripleBad a b) (restP Q 4) N 4 := by
  have hρ : rho (restP Q 4) = 2 * rho (ps Q) := by
    have h := ratio (by decide : 0 < (4:ℕ)) h4 4
    rw [show Nat.totient 4 = 2 by decide] at h
    push_cast at h
    linarith
  calc
    _ ≤ (N:ℝ) / (↑(4:ℕ) : ℝ) * rho (restP Q 4)^5 := by
      rw [hρ, Nat.cast_ofNat]
      have hpos := (rho_bound Q).1
      nlinarith only [show 0 ≤ (N:ℝ) * rho (ps Q)^5 by positivity]
    _ ≤ _ := by
      unfold rho model
      rw [← Finset.prod_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p hp
        have hpr := (mem_ps.mp (mem_sdiff.mp hp).1).1
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
        exact pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp1)) 5
      · intro p hp
        exact triple_factor a b p (mem_ps.mp (mem_sdiff.mp hp).1).1

theorem triple_sieve_24 {N Q : ℕ} (hQ : 4 ≤ Q) (hQX : Q ≤ 24*N)
    (a b : ℕ) :
    (N : ℝ) * rho (ps Q)^5 ≤
      (∑ k ∈ range N,
        mask (weight Q) k * mask (weight Q) (k+12*a) *
          mask (weight Q) (k+12*(a+b))) +
      3 * (Q : ℝ) * ((24*N : ℕ) : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
  have cop : ∀ p ∈ restP Q 4, Nat.Coprime 4 p := by
    intro p h
    have hs := mem_sdiff.mp h
    have hp := (mem_ps.mp hs.1).1
    exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
      hs.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩))).symm
  have hmul : 4 ≤ 24*N * Q := hQ.trans (Nat.le_mul_of_pos_left _ (by omega))
  have he := error_bound (X:=24*N) (Q:=Q) (n:=N) (s:=255/256)
    (by omega) hQX (by omega) (by norm_num) (by norm_num)
    (tripleBad a b) (restP Q 4)
    (fun p hp => triple_valid Q a b p (mem_sdiff.mp hp).1)
    4 3 (by decide) hmul (by decide) cop
  have hlo := (abs_le.mp he).1
  have hb : budget (24*N) Q (255/256:ℝ) (restP Q 4) 4 ≤
      3 * (Q : ℝ) * ((24*N : ℕ) : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
    unfold budget cost
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · gcongr
      exact div_le_self (by positivity) (by norm_num)
    · exact prod_le_prod_of_subset_of_one_le₀ sdiff_subset
        (fun i _ => by positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))
  rw [triple_raw] at hlo
  exact (triple_model Q N a b hQ).trans (by linarith only [hlo,hb])

lemma three_mass {N Q : ℕ} (h4 : 4 ≤ Q) (h : Room (24*N) Q) (a b : ℕ) :
    (N:ℝ) / (Real.log (↑(24*N:ℕ) : ℝ))^12 ≤
      ∑ k ∈ range N, mask (weight Q) k * mask (weight Q) (k+12*a) * mask (weight Q) (k+12*(a+b)) := by
  let L := Real.log (↑(24*N:ℕ) : ℝ)
  have hl : 100000 ≤ L := h.large
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := h.hl
  have ht := triple_sieve_24 h4 h.qx a b
  have hn : 0 ≤ (N:ℝ) := by positivity
  have hc := cost_pos (ps Q)
  have he : 3*(Q:ℝ)*((24*N:ℕ):ℝ)^(255/256:ℝ)*cost (ps Q) ≤ (N:ℝ)/L^12 := by
    calc
      _ ≤ _ := le_trans (by
        apply mul_le_mul_of_nonneg_right _ hc.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (by norm_num)) h.error
      _ = 24*((N:ℝ)/L^300) := by change ((24*N:ℕ):ℝ)/L^300 = _; rw [Nat.cast_mul,Nat.cast_ofNat];ring
      _ ≤ _ := power_div hn h1 (k:=1) (by rw [pow_one]; linarith) (by decide)
  have hd : 1 ≤ rho (ps Q) * (2+L)^2 := rho_large (by have := h.eight; omega) h.sieve
  have hr := (rho_bound Q).1
  have ht' : 1 ≤ rho (ps Q)^5 * (2+L)^10 := by
    have ha := one_le_pow₀ hd (n:=5)
    rw [mul_pow,← pow_mul] at ha
    exact ha
  have h2 : 2*(2+L)^10 ≤ L^12 := by
    calc
      _ ≤ 2*(2*L)^10 := by gcongr;linarith
      _ = 2048*L^10 := by ring
      _ ≤ L^2*L^10 := by gcongr; nlinarith only [hl,sq_nonneg (L-100000)]
      _ = _ := by ring
  have h3 : 2*((N:ℝ)/L^12) ≤ (N:ℝ)*rho (ps Q)^5 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hj : 2 ≤ rho (ps Q)^5 * L^12 := by
      linarith only [ht',mul_le_mul_of_nonneg_left h2 (pow_nonneg hr.le 5)]
    linarith only [mul_le_mul_of_nonneg_left hj hn]
  change (N:ℝ)/L^12 ≤ _
  linarith only [ht,he,h3]

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring


private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_modulo {q : ℕ} (hq : 0 < q) (k a : ℕ) :
    phase ((k : ℝ) * ((a : ℝ) / q)) = phase (((k % q : ℕ) : ℝ) * ((a : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((k % q : ℕ) : ℝ) + q * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  have harg : (k : ℝ) * ((a : ℝ) / q) =
      ((k % q : ℕ) : ℝ) * ((a : ℝ) / q) + (((k / q * a : ℕ) : ℝ)) := by
    push_cast
    nth_rw 1 [hk]
    field_simp
  rw [harg, phase_add, phase_nat, mul_one]

private lemma quarter (k : ℕ) :
    let z := phase ((k:ℝ)*(1/4))
    1 + Complex.I*z - z*z - Complex.I*(z*z*z) =
      if k % 4 = 3 then (4:ℂ) else 0 := by
  have h := phase_modulo (by decide : 0 < (4:ℕ)) k 1
  push_cast at h
  have hi : phase (1/4) = Complex.I := by
    unfold phase
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have hzero : phase 0 = 1 := by simp [phase]
  have htwo : phase (2*(1/4)) = -1 := by
    rw [two_mul, phase_add, hi, Complex.I_mul_I]
  have hthree : phase (3*(1/4)) = -Complex.I := by
    rw [show (3:ℝ)*(1/4) = 2*(1/4)+1/4 by ring,phase_add,htwo,hi,neg_one_mul]
  norm_num at htwo hthree
  have hc : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  dsimp only
  rw [h]
  rcases hc with h0|h0|h0|h0 <;>
    norm_num [h0,hzero,hi,htwo,hthree,Complex.I_mul_I] <;> ring

lemma project (w : ℕ → ℝ) (X : ℕ) (D : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖circle w X t‖ ≤ D) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖circle (mask w) X t‖ ≤ D := by
  intro t ht
  have bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : ‖circle w X x‖ ≤ D := by
    by_cases h1 : x ≤ 1
    · exact h x ⟨hx,h1⟩
    have he : circle w X x = circle w X (x-1) := by
      unfold circle
      refine sum_congr rfl fun k hk => ?_
      rw [show (k:ℝ)*x = k*(x-1)+k by ring,phase_add,phase_nat,mul_one]
    rw [he]
    exact h _ ⟨by linarith,by linarith⟩
  let I := Complex.I
  have e : (4:ℂ) * circle (mask w) X t =
      circle w X t + I * circle w X (t+1/4) -
        circle w X (t+1/4+1/4) - I * circle w X (t+1/4+1/4+1/4) := by
    simp only [circle,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_add,phase_add]
    have hq := quarter k
    dsimp only at hq
    let z := phase ((k:ℝ)*(1/4))
    have eq : (4:ℂ) * (mask w k : ℂ) =
        (w k : ℂ) * (1 + I*z - z*z - I*(z*z*z)) := by
      dsimp only [I,z]
      rw [hq]
      unfold mask
      split <;> simp [*, mul_comm]
    rw [← mul_assoc,eq]
    dsimp only [z]
    ring
  have h₁ := h t ht
  obtain ⟨ht0,ht1⟩ := ht
  have h₂ := bound (t+1/4) (by linarith) (by linarith)
  have h₃ := bound (t+1/4+1/4) (by linarith) (by linarith)
  have h₄ := bound (t+1/4+1/4+1/4) (by linarith) (by linarith)
  have hb : ‖(4:ℂ) * circle (mask w) X t‖ ≤ D+D+D+D := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans (add_le_add ?_ h₃)
      refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
      rw [norm_mul,show ‖I‖ = 1 from Complex.norm_I,one_mul]
      exact h₂
    · rw [norm_mul,show ‖I‖ = 1 from Complex.norm_I,one_mul]
      exact h₄
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at hb
  linarith

lemma pay {A n L M : ℝ} (hn : 0 < n) (hM : 0 < M)
    (hm : M ≤ 129*n) (hl : 100000 ≤ L)
    (h : A*(n/L^12/M)^2 ≤ 9*(48*n/L^20/M)^2*(L^2)^2*M^2) :
    A ≤ n^2/L^4 := by
  have hl0 : 0 < L := by linarith
  have hb : 9*48^2*M^2 ≤ n^2*L^8 := by
    calc
      _ ≤ 9*48^2*(129*n)^2 := by gcongr
      _ = n^2 * 345067776 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact le_trans (by norm_num : (345067776:ℝ) ≤ 100000^8)
          (pow_le_pow_left₀ (by norm_num) hl 8)
  apply le_of_mul_le_mul_right _ (show 0 < (n/L^12/M)^2 by positivity)
  refine h.trans ?_
  calc
    _ = (9*48^2*M^2)*(n^2/(L^36*M^2)) := by field_simp
    _ ≤ (n^2*L^8)*(n^2/(L^36*M^2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem few_missing : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4 := by
  have ht : Tendsto (fun N : ℕ => 24*(2*N)) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually room_at,ht.eventually all_circle]
    with N hN h he
  let X := 24*(2*N)
  let Q := cutoff 64 X
  let L := Real.log X
  let f := fun k => rho (ps Q) * primeWeight k
  have hL : 1 ≤ L := h.hl
  have hl0 : 0 < L := h.pl
  have hn : (0:ℝ)<N := by positivity

  have h4 : 4 ≤ Q := by
    have hu : 6 ≤ Q := OddRepair.six_le_cutoff h.eight
    omega
  have f0 (k : ℕ) (hk : mask f k ≠ 0) : OddP k := by
    have hr : k % 4 = 3 := by by_contra hnk; exact hk (by simp [mask,hnk])
    refine ⟨Nat.prime_iff.mp ?_,hr⟩
    by_contra hnk
    exact hk (by simp [mask,f,primeWeight,hnk])
  have g0 (k : ℕ) : 0 ≤ weight Q k := by unfold weight; split <;> norm_num
  have f2 (k : ℕ) (hk : k ≤ 24*(2*N)) : (f k)^2 ≤ L^2 := by
    by_cases hp : k.Prime
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_le
      have hk0 : (0:ℝ) < k := by linarith
      have hlog := Real.log_nonneg hk1
      simp only [f,primeWeight,hp,ite_true]
      apply pow_le_pow_left₀ (mul_nonneg (rho_bound Q).1.le hlog)
      exact (mul_le_of_le_one_left hlog (rho_bound Q).2).trans
        (Real.log_le_log hk0 (by exact_mod_cast hk))
    · simpa [f,primeWeight,hp] using sq_nonneg L
  have g2 (k : ℕ) (_ : k ≤ 24*(2*N)) : (weight Q k)^2 ≤ L^2 := by
    exact pow_le_pow_left₀ (g0 k) (le_trans (by unfold weight; split <;> norm_num) hL) _

  have mf2 (k : ℕ) (hk : k ≤ 24*(2*N)) : (mask f k)^2 ≤ L^2 := by
    unfold mask
    split
    · exact f2 k hk
    · simpa using sq_nonneg L
  have mg2 (k : ℕ) (hk : k ≤ 24*(2*N)) : (mask (weight Q) k)^2 ≤ L^2 := by
    unfold mask
    split
    · exact g2 k hk
    · simpa using sq_nonneg L
  have mg0 (k : ℕ) : 0 ≤ mask (weight Q) k := by
    unfold mask
    split
    · exact g0 k
    · exact le_rfl
  have hfour : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖∑ k ∈ range (X+1), ((mask f k - mask (weight Q) k : ℝ) : ℂ) *
        phase ((k:ℝ)*t)‖ ≤ (X:ℝ)/L^20 := by
    intro t ht'
    have heq (k : ℕ) : mask f k - mask (weight Q) k = mask (err Q) k := by
      unfold mask
      split <;> simp [err,f]
    simp_rw [heq]
    exact project (err Q) X ((X:ℝ)/L^20) he t ht'
  have hm (a b : ℕ) : (N:ℝ)/L^12 ≤
      ∑ k ∈ range (2*N), mask (weight Q) k * mask (weight Q) (k+12*a) *
        mask (weight Q) (k+12*(a+b)) := by
    refine le_trans ?_ (three_mass (N:=2*N) h4 h a b)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show N ≤ 2*N by omega))
      (pow_nonneg hl0.le _)
  have hh := noTripleRow_bound N (mask f) (mask (weight Q)) ((X:ℝ)/L^20) ((N:ℝ)/L^12) L
    hfour f0 mg0 mf2 mg2 hm (by positivity)
  have hnlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hxlog : Real.log N ≤ L := Real.log_le_log hn
    (by exact_mod_cast (show N ≤ X by unfold X;omega))
  refine le_trans (b:=(N:ℝ)^2/L^4) ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hnlog.le hxlog _))
  apply pay hn (M:=((64*(2*N)+1:ℕ):ℝ)) (by positivity) _ h.large
  · have e : (X:ℝ) = 48*(N:ℝ) := by simp [X]; ring
    rw [e] at hh
    exact hh
  · exact_mod_cast (show 64*(2*N)+1 ≤ 129*N by omega)

end ThreeFourRigidity
end

theorem Conjectures.Goldbach.AgfGringThreeModFourTwoParamRigidity : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
    (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      p₁ % 4 = 3 → q₁ % 4 = 3 → p₂ % 4 = 3 → q₂ % 4 = 3 →
      p₁ + q₁ = p₂ + q₂ →
      g p₁ + g q₁ = g p₂ + g q₂) →
    ∀ p : ℕ, p.Prime → p % 4 = 3 →
      g p = g 3 + ((p - 3) / 4) • (g 7 - g 3)) := by
  intro H inst g hg p hp ho
  apply ThreeFourRigidity.interpolates
    (ThreeFourRigidity.supply_of_missing ThreeFourRigidity.few_missing) g _ p hp ho
  intro a b c d ha hb hc hd
  exact hg a b c d (Nat.prime_iff.mpr ha) (Nat.prime_iff.mpr hb)
    (Nat.prime_iff.mpr hc) (Nat.prime_iff.mpr hd)

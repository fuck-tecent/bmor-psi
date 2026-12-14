import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowSlab
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges2
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing

/- Adapted from wanyank's power of two and even modulus wheels and the
translated discrepancy calculation of Taskcb0cf2fd017d6e1359261f2b.
An initial mass at zero shifts the discrepancy without changing the
logarithmic sum above capB. -/
namespace QuadAP
open Finset Ap2PowResolvedCoarse Ap2PowLogShort Ap2PowLong Ap2PowWheelCertificate
open Ap2PowEndpointRank Ap2PowDensity Ap2PowWheelData
open scoped ArithmeticFunction.Moebius

def dValK (_k : ℕ) : ℕ := 84

namespace PowLong
open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Period

private theorem count_translate {q V a s : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (hqv : q.Coprime V) (hs : q*(s+1) ≡ a [MOD V]) (n : ℕ) :
    count q (q*V) a n + prefixCount V s = prefixCount V (s+rank0 q a n) := by
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e : a=0 := by omega
    subst a
    have : q=1 := by simpa using hc
    omega
  have rem (i : ℕ) : Nat.mod (q*i+a) q = a := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt ha)
  have cop (i : ℕ) : (q*i+a).Coprime (q*V) ↔ (s+i+1).Coprime V := by
    have he : q*i+a ≡ q*(s+i+1) [MOD V] := by
      rw [show q*(s+i+1) = q*i + q*(s+1) by ring]
      exact hs.symm.add_left _
    have hq' : (q*i+a).Coprime q := by
      change Nat.gcd (q*i+a) q = 1
      have red : Nat.gcd (q*i+a) q = Nat.gcd (Nat.mod (q*i+a) q) q :=
        (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      rw [red,rem]
      exact hc
    have hV : (q*i+a).Coprime V ↔ (q*(s+i+1)).Coprime V := by simp only [Nat.Coprime,he.gcd_eq]
    rw [Nat.coprime_mul_iff_right,and_iff_right hq',hV,Nat.coprime_mul_iff_left,and_iff_right hqv]
  let N := rank0 q a n
  let T := (range N).filter fun i => (s+i+1).Coprime V
  have card : T.card = count q (q*V) a n := by
    change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
    rw [Nat.floor_natCast]
    apply card_bij (fun i _ => q*i+a)
    · intro i hi
      obtain ⟨ri,ci⟩ := mem_filter.mp hi
      have h := mem_range.mp ri
      have le := (Nat.le_div_iff_mul_le hq0).mp (show i+1 ≤ (n+q-a)/q from h)
      rw [Nat.succ_mul,Nat.mul_comm i q] at le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(cop i).2 ci,rem i⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
    · intro m hm
      obtain ⟨⟨_,le⟩,cm,rm⟩ := (by simpa only [mem_filter,mem_Icc] using hm :
        (1 ≤ m ∧ m ≤ n) ∧ m.Coprime (q*V) ∧ m % q = a)
      have em : q*(m/q)+a=m := by
        have eqn : q*(m/q)+m % q=m := Nat.div_add_mod m q
        rwa [rm] at eqn
      have hc' : (q*(m/q)+a).Coprime (q*V) := by rw [em]; exact cm
      refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_,(cop _).1 hc'⟩,em⟩
      change m/q+1 ≤ (n+q-a)/q
      apply (Nat.le_div_iff_mul_le hq0).2
      rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
      omega
  rw [← card,Nat.add_comm]
  simp only [prefixCount,total,sum_range_add,T,card_filter,flag,N]


private def Shift (q w : ℕ) (ρ Z F : ℝ) (O : ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
    |Z * ((count q w a t:ℝ) - ρ*t) - (O a : ℝ)| ≤ F

private theorem scaled_bound {Q V p s N a C cs cu t A B : ℝ}
    (hQ : 0 < Q) (hV : 0 < V) (hp : 0 ≤ p) (hc : C+cs=cu)
    (hl : p*(s+N) ≤ V*cu+A) (hu : V*cu ≤ p*(s+N)+B)
    (ltime : Q*N-t ≤ Q-a) (utime : t-Q*N ≤ a) (eq : B=A+p) :
    |Q*V*(C-p/(Q*V)*t)-(Q*p*(s+1)-Q*V*cs-p*a)| ≤ Q*B := by
  rw [show Q*V*(C-p/(Q*V)*t)=Q*V*C-p*t by field_simp]
  have he := congrArg (fun x : ℝ => Q*V*x) hc
  rw [eq] at hu ⊢
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hQ.le,mul_le_mul_of_nonneg_left utime hp,he]
  · linarith only [mul_le_mul_of_nonneg_left hu hQ.le,mul_le_mul_of_nonneg_left ltime hp,he]

private theorem initial1 : RankCorrect 1 1 (fun _ n => n) := by
  intro a ha _ n
  obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
  change ((Icc 1 ⌊(n : ℝ)⌋₊).filter (fun k => k.Coprime 1 ∧ Nat.mod k 1 = 0)).card = n
  rw [Nat.floor_natCast]
  rw [Finset.filter_true_of_mem (fun k _ => ⟨Nat.coprime_one_right k, Nat.mod_one k⟩), Nat.card_Icc]
  omega

private theorem prefix_rank_one {V : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 1 V f) (n : ℕ) : prefixCount V n = f 0 n := by
  have hcnt := hf 0 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i + 1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T, card_filter, prefixCount, total, flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hi, cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, cp, Nat.mod_one _⟩
  · intro i _ j _ eqn; omega
  · intro a ha
    obtain ⟨⟨lo, up⟩, cp, _⟩ := (by simpa only [mem_filter, mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ a % 1 = 0)
    have eqn : a - 1 + 1 = a := by omega
    exact ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), eqn ▸ cp⟩, eqn⟩

private def countBase : ℕ → ℕ → ℕ :=
  (step 1 23 0 (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))))

private theorem countBase_correct : RankCorrect 1 111546435 countBase := by
  have h0 := initial1
  have h1 := extend (p:=3) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 := extend (p:=5) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 := extend (p:=7) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 := extend (p:=11) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := extend (p:=13) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 := extend (p:=17) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 := extend (p:=19) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have h8 := extend (p:=23) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) h7
  exact h8

private def phase (V z a : ℕ) := (a*z+V-1) % V

private def center (q V ph z : ℕ) (f : ℕ → ℕ → ℕ) (a : ℕ) : ℤ :=
  ((q*ph*(phase V z a+1) : ℕ) : ℤ) - ((q*V*f 0 (phase V z a) : ℕ) : ℤ) - (ph*a : ℕ)

private def originCheck (q V z : ℕ) : Bool :=
  (List.range q).all fun a => (q*(phase V z a+1)) % V == a % V

set_option maxHeartbeats 600000 in
private theorem base_of_bounds {q V ph A B z : ℕ} {f : ℕ → ℕ → ℕ}
    (hq : 1<q) (hv : 0<V) (hqv : q.Coprime V)
    (bounds : Bounds V ph A B) (hB : B=A+ph)
    (hf : RankCorrect 1 V f) (ok : originCheck q V z = true) :
    Shift q (q*V) ((ph : ℝ)/((q : ℝ)*V)) ((q:ℝ)*V) ((q:ℝ)*B) (center q V ph z f) := by
  intro a ha hc t ht
  let s := phase V z a
  have comp : q*(s+1) ≡ a [MOD V] := eq_of_beq (List.all_eq_true.mp ok a (List.mem_range.mpr ha))
  rw [center, ← prefix_rank_one hf]
  push_cast
  let n := ⌊t⌋₊
  let N := rank0 q a n
  have qpos : 0<q := by omega
  have nlow : (n : ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n+q-a) q < q := Nat.mod_lt _ qpos
  have eqn : q*N + Nat.mod (n+q-a) q = n+q-a := Nat.div_add_mod _ _
  have lN : q*N+a ≤ n+q := by omega
  have uN : n+1 ≤ q*N+a := by omega
  have same : count q (q*V) a t = count q (q*V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc hqv comp n
  rw [← same] at card
  have cardR : (count q (q*V) a t : ℝ) + prefixCount V s = prefixCount V (s+N) := by exact_mod_cast card
  have lNr : (q : ℝ)*N+a ≤ (n : ℝ)+q := by exact_mod_cast lN
  have uNr : (n : ℝ)+1 ≤ (q : ℝ)*N+a := by exact_mod_cast uN
  have vR : (0 : ℝ)<V := by exact_mod_cast hv
  apply scaled_bound (s:=(s:ℝ)) (N:=(N:ℝ)) (a:=(a:ℝ)) (A:=(A:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast qpos) vR (Nat.cast_nonneg _) cardR
  · exact_mod_cast bounds.lower (s+N)
  · exact_mod_cast bounds.upper (s+N)
  · linarith only [lNr,nlow]
  · linarith only [uNr,nhigh]
  · exact_mod_cast hB


private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  tauto

private theorem split_count {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p * b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w * p) a t + count q w b (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w * p) a t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points q w a t ↔ m ∈ points q w b (t / p) := by
    have e : (p * m) % q = a ↔ m % q = b := by
      have h : (p * m ≡ p * b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p * m) % q = (p * b) % q ↔ m % q = b % q at h
      simpa only [hab, Nat.mod_eq_of_lt hb] using h
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ), e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t / p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hh, rfl⟩
  unfold count
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

private theorem lift_step {q w p z : ℕ} {ρ Z F : ℝ} {O : ℕ → ℤ} (hp : p.Prime)
    (hw : p.Coprime w) (hq : p.Coprime q) (hz : UnitInv q p z) (prev : Shift q w ρ Z F O) :
    Shift q (w*p) (ρ*(1-1/(p:ℝ))) Z (2*F) (fun a => O a - O (Nat.mod (a*z) q)) := by
  intro a ha hc t ht
  obtain ⟨hb,hab⟩ := hz ⟨a,ha⟩ hc
  let b := Nat.mod (a*z) q
  have bq : b < q := Nat.mod_lt _ (by omega)
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b bq hb (t/p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t:ℝ) = (count q (w*p) a t:ℝ) + (count q w b (t/p):ℝ) := by
    exact_mod_cast split_count hp hw hq bq hab ht
  rw [eq] at lhs
  rw [show ρ*(1-1/(p:ℝ))*t = ρ*t-ρ*(t/p) by ring, Int.cast_sub]
  exact abs_le.mpr ⟨by linarith only [lhs.1,rhs.2], by linarith only [lhs.2,rhs.1]⟩


private theorem wheel_eq_pow2_mul (q : ℕ) (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64) (n : ℕ) :
    n.Coprime (q * wheelRest) ↔ n.Coprime wheel := by
  have hw : wheel = 2 * wheelRest := by norm_num [wheel, wheelRest]
  have hc2 : n.Coprime q ↔ n.Coprime 2 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact show n.Coprime (2 ^ 2) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 3) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 4) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 5) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 6) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
  rw [hw, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, hc2]


private def off (q z i j : ℕ) (a : ℕ) : ℤ :=
  let C := center q 111546435 36495360 z countBase
  let G := fun b => C b - C ((b*i) % q)
  G a - G ((a*j) % q)

private def EP (q z i j : ℕ) (rank : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    let W := ((q*wheelRest:ℕ):ℤ)
    let Z := ((q*111546435:ℕ):ℤ)
    decide (|(Z*(rank a capB : ℤ) - off q z i j a)*W - (phiWheel : ℤ)*capB*Z| ≤ 10*W*Z)

private def Estimate (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ C : ℕ → ℝ, ∀ a < q, a.Coprime q →
    (∀ t : ℝ, 0 ≤ t → |(count q wheel a t : ℝ) - C a - ρ*t| ≤ 58) ∧
    |(count q wheel a capB : ℝ) - C a - ρ*capB| ≤ 10

private theorem check_ep {W Z f : ℕ} {O : ℤ} (w : 0<W) (z : 0<Z)
    (ok : |((Z:ℤ)*f - O)*W - (phiWheel:ℤ)*capB*Z| ≤ 10*W*Z) :
    |(f:ℝ) - (O:ℝ)/Z - ((phiWheel:ℝ)/W)*capB| ≤ 10 := by
  have hw : (0:ℝ)<W := by exact_mod_cast w
  have hz : (0:ℝ)<Z := by exact_mod_cast z
  have h := (Int.cast_le (R:=ℝ)).mpr ok
  push_cast at h ⊢
  rw [abs_le] at h ⊢
  constructor <;> field_simp <;> linarith only [h.1,h.2]

private theorem check_all {q z i j : ℕ} {rank : ℕ → ℕ → ℕ}
    (prof : Bounds 111546435 36495360 1571783400 1608278760)
    (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (hφ : 2*q.totient=q) (hz : originCheck q 111546435 z = true)
    (hi : UnitInv q 29 i) (hj : UnitInv q 31 j) (hr : RankCorrect q wheel rank)
    (hep : EP q z i j rank = true) :
    Estimate q ((phiWheel:ℝ) / ((wheel:ℝ) * q.totient)) := by
  have q1 : 1<q := by omega
  have q0 : 0<q := by omega
  have h₁ := base_of_bounds q1 (by decide) (by rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide)
    prof (by decide) countBase_correct hz
  have h₂ := lift_step (by decide) (by rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide) hi h₁
  have h₃ := lift_step (by decide) (by rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide) hj h₂
  have eq : q*111546435*29*31 = q*wheelRest := by unfold wheelRest; ring
  rw [eq] at h₃
  have hw : (wheel:ℝ) * q.totient = ((q*wheelRest:ℕ):ℝ) := by
    have he : (2:ℝ) * q.totient = q := by exact_mod_cast hφ
    rw [Nat.cast_mul, ← he]
    unfold wheel wheelRest
    push_cast
    ring
  rw [hw]
  have hρ : (36495360:ℝ)/((q:ℝ)*111546435)*(1-1/29)*(1-1/31) =
      (phiWheel:ℝ) / ((q*wheelRest:ℕ):ℝ) := by
    unfold phiWheel wheelRest
    push_cast
    ring
  let Z := q*111546435
  have zpos : 0 < Z := by unfold Z; omega
  have zr : (0:ℝ) < Z := by exact_mod_cast zpos
  refine ⟨fun a => (off q z i j a:ℝ) / Z, ?_⟩
  intro a ha hc
  constructor
  · intro t ht
    have points_eq : points q wheel a t = points q (q*wheelRest) a t := by
      ext m; simp only [points, mem_filter, wheel_eq_pow2_mul q hq m]
    rw [count,points_eq]
    have h := h₃ a ha hc t ht
    change |(q:ℝ)*((111546435:ℕ):ℝ)*((count q (q*wheelRest) a t:ℝ) -
      ((36495360:ℕ):ℝ) / ((q:ℝ)*((111546435:ℕ):ℝ))*(1-1/((29:ℕ):ℝ))*(1-1/((31:ℕ):ℝ))*t)
      - (off q z i j a:ℝ)| ≤ 2*(2*((q:ℝ)*((1608278760:ℕ):ℝ))) at h
    push_cast at h
    rw [hρ,abs_le] at h
    have zq : (Z:ℝ)=(q:ℝ)*111546435 := by unfold Z; push_cast; rfl
    have qq : (0:ℝ)<q := by exact_mod_cast q0
    apply (mul_le_mul_iff_right₀ zr).mp
    rw [← abs_of_pos zr,← abs_mul, abs_of_pos zr, mul_sub,mul_sub,mul_div_cancel₀ _ zr.ne', zq,abs_le]
    unfold count at h
    constructor <;> linarith only [h.1,h.2,qq]
  · have test := List.all_eq_true.mp hep a (List.mem_range.mpr ha)
    change (!decide (a.Coprime q) || decide _) = true at test
    have test := of_decide_eq_true ((Bool.or_eq_true_iff.mp test).resolve_left (by simp [hc]))
    rw [hr a ha hc capB]
    exact check_ep (Nat.mul_pos q0 (show 0<wheelRest by decide)) zpos test


private theorem cases_q {k : ℕ} (hk : k ≤ 4) :
    4*2^k = 4 ∨ 4*2^k = 8 ∨ 4*2^k = 16 ∨ 4*2^k = 32 ∨ 4*2^k = 64 := by
  interval_cases k <;> decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep4 : EP 4 27886609 1 3 rank4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep8 : EP 8 69716522 5 7 rank8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep16 : EP 16 34858261 5 15 rank16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep32 : EP 32 73202348 21 31 rank32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep64 : EP 64 36601174 53 31 rank64 = true := by decide +kernel

private theorem centered {k : ℕ} (hk : k ≤ 4)
    (prof : Bounds 111546435 36495360 1571783400 1608278760) :
    Estimate (4 * 2^k) ((phiWheel:ℝ) / ((wheel:ℝ) * (4 * 2^k).totient)) := by
  interval_cases k
  · exact check_all (q:=4) (z:=27886609) (i:=1) (j:=3) prof (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) correct4 ep4
  · exact check_all (q:=8) (z:=69716522) (i:=5) (j:=7) prof (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) correct8 ep8
  · exact check_all (q:=16) (z:=34858261) (i:=5) (j:=15) prof (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) correct16 ep16
  · exact check_all (q:=32) (z:=73202348) (i:=21) (j:=31) prof (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) correct32 ep32
  · exact check_all (q:=64) (z:=36601174) (i:=53) (j:=31) prof (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) correct64 ep64


private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Ap2PowLogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Ap2PowLogAbel.count indicator count points
  rw [Finset.sum_boole, sets]

private def shifted (q w a : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  indicator q w a m - (if m=0 then c else 0)

private theorem count_shifted {q w a : ℕ} (hw : 1 < w) (c t : ℝ) :
    Ap2PowLogAbel.count (shifted q w a c) t = (count q w a t : ℝ) - c := by
  rw [← count_indicator hw]
  simp [Ap2PowLogAbel.count,shifted,sum_sub_distrib]

private theorem weight {q a : ℕ} {ρ c u L : ℝ}
    (den : ∀ t : ℝ, 0 ≤ t → |(count q wheel a t : ℝ) - c - ρ*t| ≤ 58)
    (ep : |(count q wheel a capB : ℝ) - c - ρ*capB| ≤ 10)
    (hb : 0 < (capB : ℝ)) (hu : (capB : ℝ) ≤ u) (hL : 0 ≤ L + Real.log capB)
    (ratio : 25 * Real.log (u / capB) ≤ 7 * (L + Real.log u)) :
    |(∑ k ∈ Finset.Ioc ⌊(capB:ℝ)⌋₊ ⌊u⌋₊, (L + Real.log k) * shifted q wheel a c k) -
        ρ * (u * (L + Real.log u - 1) - capB * (L + Real.log capB - 1))| ≤
      82 * (L + Real.log u) := by
  have hw : 1 < wheel := by decide
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := Ap2PowLogAbel.weighted (shifted q wheel a c) hb hu lu (ρ := ρ) (E := 58)
    (fun t ht => by rw [count_shifted hw]; exact den t (hb.le.trans ht.1))
  rw [count_shifted hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp ep
  have budget : 58 * (L + Real.log u + Real.log (u / capB)) +
      10 * (L + Real.log capB) ≤ 82 * (L + Real.log u) := by
    rw [Real.log_div (hb.trans_le hu).ne' hb.ne'] at ratio ⊢
    linarith only [ratio,lu]
  apply abs_le.mpr
  constructor
  · linear_combination el + mul_le_mul_of_nonneg_left br hL + budget
  · linear_combination er + mul_le_mul_of_nonneg_left bl hL + budget

private theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x ^ 18 ≤ B ^ 25) :
    25 * Real.log (((x : ℝ) / d) / B) ≤ 7 * (Real.log d + Real.log ((x : ℝ) / d)) := by
  have hpow : (x : ℝ) ^ 18 ≤ (B : ℝ) ^ 25 := by exact_mod_cast power
  have xr := (Nat.cast_pos.mpr xp : (0 : ℝ) < x)
  have dr := (Nat.cast_pos.mpr dp : (0 : ℝ) < d)
  have br := (Nat.cast_pos.mpr bp : (0 : ℝ) < B)
  have logPow := Real.log_le_log (pow_pos xr 18) hpow
  have ld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow, Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne', Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld, logPow]

private theorem row {q x d a : ℕ} {ρ : ℝ} (hq : 0 < q)
    (hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : Estimate q ρ) (hB : 0 < capB)
    (xp : 0 < x) (power : x ^ 18 ≤ capB ^ 25) (hd : d ∈ divs capB x) :
    |(∑ m ∈ mults q capB x d a, Real.log (d * m : ℕ)) - ρ * mainTerm capB x d| ≤ 82 * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < capB := by exact_mod_cast hB
  have bound : (capB : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : capB * d ≤ x)
  have dc := hqc d hcW
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : (d * m) % q = a ↔ m % q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change (d * m) % q = (d * r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod, Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (capB : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  obtain ⟨C, hC⟩ := den
  have h := weight (hC r r.isLt hr).1 (hC r r.isLt hr).2 bp bound
    (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm capB x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [shifted, indicator, congruence m, hgood, hmp.ne']

private theorem subtotal {q x a : ℕ} {ρ : ℝ} (hq : 0 < q)
    (hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : Estimate q ρ) (hB : 0 < capB)
    (hx : 1 ≤ x) (power : x ^ 18 ≤ capB ^ 25) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long capB n) -
      ρ * ∑ d ∈ divs capB x, (μ d : ℝ) * mainTerm capB x d| ≤
      ((nonzeroDivs capB x).card : ℝ) * (82 * Real.log x) := by
  rw [sum_eq q capB a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ 82 * Real.log x := mul_nonneg (by norm_num)
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs capB x, |(μ d : ℝ) * (∑ m ∈ mults q capB x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm capB x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs capB x, (if μ d ≠ 0 then (82 * Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row hq hqc ha hc den hB hx power hd
        rw [ite_eq_left hz, show (μ d : ℝ) * (∑ m ∈ mults q capB x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm capB x d) = (μ d : ℝ) * ((∑ m ∈ mults q capB x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm capB x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl


theorem total {k x a : ℕ} (hk : k ≤ 4)
    (ha : a < 4 * 2^k) (hc : a.Coprime (4 * 2^k))
    (xl : 90000000000 ≤ x) (xh : x ≤ 1100000000000) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => n % (4 * 2^k) = a), long capB n) -
      ((phiWheel : ℝ) / ((wheel : ℝ) * (4 * 2^k).totient)) *
        ∑ d ∈ divs capB x, (μ d : ℝ) * mainTerm capB x d| ≤
      ((nonzeroDivs capB x).card : ℝ) * (((dValK k : ℝ) - 2) * Real.log x) := by
  have hpow : x ^ 18 ≤ capB ^ 25 :=
    (Nat.pow_le_pow_left xh 18).trans (by decide +kernel)
  have h := subtotal (q:=4*2^k) (x:=x) (by positivity)
    (fun _ hn => coprime_pow2_of_wheel (cases_q hk) hn) ha hc
    (centered hk Slab.profile) (by decide) (by omega) hpow
  rw [show (dValK k:ℝ) - 2 = 82 by norm_num [dValK]]
  exact h

end PowLong
end QuadAP

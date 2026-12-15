import Conjectures.Goldbach.PcSphericalMobiusParity.First

open Finset Real PCDist Pc4 Filter
noncomputable section
namespace SpherePC

variable {b h X : ℕ} {A c C : ℝ}

def Shifted (b h : ℕ) (C : ℝ) : Prop :=
  ∀ (t : Fin h → Finset ℕ) (hp : 0 < h) (N : ℤ) (Y : (Fin h → ℕ) → ℕ),
    Regular b t → N ≠ 0 → Even N → N.natAbs ≤ 2*b^h →
    (∃ u ∈ t ⟨0,hp⟩, u.Coprime b ∧ Int.gcd (N + (u:ℤ)) (b:ℤ) = 1) →
    (∀ x ∈ grid t, (Y x:ℤ) = N + (value b x:ℤ) ∧ Y x < b^h) →
    (∑ x ∈ grid t, primeW (value b x) * primeW (Y x)) ≤ C * sing N.natAbs * (grid t).card

def Upper (b X : ℕ) (A c C : ℝ) : Prop :=
  ∀ (N D R : ℕ) (ρ : ℝ), 0 < N → Even N →
    let B := N*b
    let L := Real.log X
    let M := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) * (D : ℝ)
    let E := 100 * ((b:ℝ) + L)^3
    let Z := zed X
    N ≤ 2*X → 1 / (b:ℝ) ≤ ρ → ρ ≤ 1 →
    (X:ℝ)^(99/100:ℝ) ≤ (D:ℝ) → D ≤ X →
    ∀ (I : Finset ℕ) (a : ℕ → ℝ),
      (∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ L) →
      totErr X B I a M ≤ A * (D:ℝ) * Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E →
      (R:ℝ) ≤ 2 * Z + E + smass I a B Z 1 / Real.log Z →
      (R:ℝ) ≤ C * sing N * (D:ℝ) / L^2

theorem upper_exists (hb : 100 ≤ b) (ha : 0 < A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Upper b X A c C := by
  obtain ⟨_,C,_,hC,ht⟩ := main_result screen b A c hb ha hc
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with X hX
  intro N D R ρ hn he B L M E Z hu hr hr' hd hd' I a hi htot hR
  have h0 : 0 ≤ E := by unfold E; positivity
  exact (hX N D (p4 X I).card R ρ (∑ n ∈ I.filter Squarefree, a n) hn he hu hr hr' hd hd'
    I a hi htot (by rw [sub_self,abs_zero]; exact h0) le_rfl hR).2.1

theorem count_weight {α : Type} (q : Finset α) (v Y : α → ℕ) (N : ℤ)
    (hv : ∀ x ∈ q, v x < X) (hy : ∀ x ∈ q, (Y x:ℤ) = N + (v x:ℤ) ∧ Y x < X) :
    let r := q.filter (fun x => (v x).Prime ∧ 2 ≤ N + 1 * (v x:ℤ) ∧
      (N + 1 * (v x:ℤ)).natAbs.Prime)
    (∑ x ∈ q, primeW (v x) * primeW (Y x)) ≤ (r.card:ℝ) * log X ^ 2 := by
  intro r
  rw [← nsmul_eq_mul,← sum_const]
  unfold r
  rw [sum_filter]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨e,ht⟩ := hy x hx
  rw [one_mul,← e,Int.natAbs_natCast]
  split
  · rw [sq]
    exact mul_le_mul (prime_ub (hv x hx)) (prime_ub ht) (prime_nn _)
      ((prime_nn _).trans (prime_ub (hv x hx)))
  · next h =>
    have he : ¬ (v x).Prime ∨ ¬ (Y x).Prime := or_iff_not_imp_left.mpr fun hn hy =>
      h ⟨not_not.mp hn,by exact_mod_cast hy.two_le,hy⟩
    rcases he with hn|hn <;> simp [primeW,hn]

set_option maxHeartbeats 800000 in
theorem paired (hb : 100 ≤ b) (ha : 0 < A) (hap : AP b h A c)
    (hup : Upper b (b^h) A c C) : Shifted b h C := by
  intro t hp N Y ht hn he hu hu0 hy
  let X := b^h
  let D := (grid t).card
  let j : Fin h := ⟨0,hp⟩
  let U := (t j).filter (fun u : ℕ => u.Coprime b ∧ Int.gcd (N + 1 * u) (b:ℤ) = 1)
  let ρ : ℝ := U.card / ((t j).card:ℝ)
  have hx : 1 < X := one_lt_pow₀ (by omega : 1 < b) hp.ne'
  have hm : 0 < ((t j).card:ℝ) := Nat.cast_pos.mpr (by have := (ht j).2.2; omega)
  have hg : 0 < U.card := by
    obtain ⟨u,h1,h2,h3⟩ := hu0
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨h1,h2,by simpa using h3⟩⟩
  have hr : 1 / (b:ℝ) ≤ ρ := div_le_div₀ (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr hg) hm (Nat.cast_le.mpr (ht.le j))
  have hr' : ρ ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr (card_filter_le ..))
  have hv (x) (hx : x ∈ grid t) : value b x < X := value_lt b x (ht.lt hx)
  have hi : Set.InjOn (value b) (grid t : Set (Fin h → ℕ)) :=
    fun _ hx _ hy he => val_inj (by omega) (ht.lt hx) (ht.lt hy) he
  have hR (x) (hx : x ∈ grid t) :
      value b x < X ∧ 0 ≤ N + 1 * (value b x:ℤ) ∧ N + 1 * (value b x:ℤ) < X := by
    rw [one_mul,← (hy x hx).1]
    exact ⟨hv x hx,by omega,by exact_mod_cast (hy x hx).2⟩
  have heps : (1:ℤ) = -1 ∨ (1:ℤ) = 1 := Or.inr rfl
  have hs := ap_split (b:=b) (X:=X) (N:=N) (c:=c) t j (value b) heps ha
    (div_pos (Nat.cast_pos.mpr hg) hm) (fun x hx => val_mod hp x (ht.lt hx))
    (fun u hu a => hap t hp u a ht (mem_filter.mp hu).1 (mem_filter.mp hu).2.1)
  obtain ⟨I,w,hw,htot,_,_,hc⟩ := ap_trim (N:=N)
    (M:=ρ * ((b:ℝ)/b.totient) * D) (R:=A * (D:ℝ) * exp (-c * sqrt (log X)))
    hi hb hx heps hn hu hR hs
  obtain ⟨hd,hd'⟩ := ht.size hb
  have hmain := hup N.natAbs D _ ρ (Int.natAbs_pos.mpr hn) he.natAbs hu hr hr' hd hd'
    I w hw htot hc
  have hl : 0 < log X := log_pos (by exact_mod_cast hx)
  refine (count_weight (grid t) _ Y N hv hy).trans ?_
  exact (le_div_iff₀ (pow_pos hl 2)).mp hmain

theorem sieve (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∃ C : ℝ, ∃ H : ℕ, 1 ≤ C ∧ ∀ h ≥ H, Single b h C ∧ Shifted b h C := by
  obtain ⟨A,c,H,ha,hc,hH,hap⟩ := distribution grh hb
  obtain ⟨C,hC,h⟩ := upper_exists hb ha hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨max 1 (max (b+A) C),max T H,le_max_left _ _,?_⟩
  intro n hn
  have hhn : H ≤ n := by omega
  have ht : T ≤ b^n := (show T ≤ n by omega).trans
    (n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  constructor
  · intro t hr
    refine (first_bound hb (by omega : 0 < n) ha hc (hap n hhn) t hr).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  · intro t hp N Y hr h0 he hu hv hy
    refine (paired hb ha (hap n hhn) (hT _ ht) t hp N Y hr h0 he hu hv hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (zero_le_one.trans (sing_one _))) (by positivity)

end SpherePC

import Conjectures.Goldbach.Ogp07LocalLaw.Part2Inversion
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2Fourier

namespace OgpLaw
open Conjectures.Goldbach.Ogp07.Common Conjectures.Goldbach.Ogp07.L2
open Filter
open scoped Classical
noncomputable section

variable {k : ℕ}

structure Family (P : Fin (k+1) → Polynomial ℤ) : Prop where
  hk : 1 ≤ k
  zero : P 0 = 0
  inj : Function.Injective P
  eval : ∀ i, (P i).eval 0 = 0

def FullDegree (P : Fin (k+1) → Polynomial ℤ) : Prop :=
  ∀ i j, i ≠ j → (P i - P j).natDegree = PolyDeg P

def L (N : ℕ) := Real.log (Real.log N)
def window (k : ℕ) (l : ℝ) := l ^ (1 / (48 * ((k : ℝ) + 4)))
def smallErr (l : ℝ) := 1 / l ^ (5/12 : ℝ)
def farErr (k : ℕ) (l : ℝ) := 1 / l ^ (k+2)
def radius (l : ℝ) := Real.pi * Real.sqrt l

theorem L_grows : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

def counts (P : Fin (k+1) → Polynomial ℤ) (b : Fin (k+1) → Bool)
    (z : ℕ × ℕ) (i : Fin (k+1)) : ℤ := arithCount (b i) (polyVal P z i).toNat

def order (N : ℕ) := ⌊L N ^ (1 / 8 : ℝ)⌋₊
def primes (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) :=
  (Finset.Icc 2 ⌊(N : ℝ) ^ (1 / (10 * (PolyDeg P : ℝ) * (order N : ℝ)))⌋₊).filter Nat.Prime

/-- One pair mod the primorial. Its two projections mod p are shared by every slot. -/
def model (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) :=
  let q := ∏ p ∈ primes P N, p
  Finset.range q ×ˢ Finset.range q

def block (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (p : ℕ) (z : ℕ × ℕ) : ℝ :=
  (∑ i, t i * ((if (p : ℤ) ∣ polyVal P z i then (1 : ℝ) else 0) - 1 / p)) / Real.sqrt (L N)

def truncSum (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (z : ℕ × ℕ) : ℝ := ∑ p ∈ primes P N, block P N t p z

abbrev Sample := Finset (ℕ × ℕ)
def wt (V : Sample) (_ : Fin V.card) : ℝ := (V.card : ℝ)⁻¹
def obs (V : Sample) (S : ℕ × ℕ → ℝ) (i : Fin V.card) : ℝ :=
  S ((V.equivFin.symm i).val)

def moment (V : Sample) (S : ℕ × ℕ → ℝ) (a : ℕ) :=
  ∑ i, wt V i * (obs V S i)^a

def cf (V : Sample) (S : ℕ × ℕ → ℝ) :=
  ∑ i, (wt V i : ℂ) * cis (obs V S i)

theorem wt_sum {V : Sample} (h : V.Nonempty) : ∑ i, wt V i = 1 := by
  have hn : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp [wt, hn]

theorem model_nonempty (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) :
    (model P N).Nonempty := by
  have h : 0 < ∏ p ∈ primes P N, p :=
    Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  exact ⟨(0,0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr h, Finset.mem_range.mpr h⟩⟩

theorem valid_density {P : Fin (k+1) → Polynomial ℤ} (h : Family P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (polyBox P N).card ≤ ((polyValid P N).card : ℝ) ∧ (polyValid P N).Nonempty := by
  obtain ⟨c,hc,N₀,hcN⟩ := polyValid_card_lower (polyDeg_pos h.hk h.zero h.inj h.eval)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hN h1
  refine ⟨hcN N hN, Finset.card_pos.mp ?_⟩
  have hb : (polyBox P N).Nonempty := by
    refine ⟨(1,1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h1⟩,
      Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩⟩⟩
    simpa using Real.one_le_rpow (by exact_mod_cast h1 : (1 : ℝ) ≤ N)
      (by positivity : (0 : ℝ) ≤ 1 / (PolyDeg P : ℝ))
  have hb' : (0 : ℝ) < (polyBox P N).card := by exact_mod_cast Finset.card_pos.mpr hb
  exact_mod_cast (mul_pos hc hb').trans_le (hcN N hN)

end
end OgpLaw

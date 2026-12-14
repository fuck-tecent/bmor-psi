import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book014Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book015Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book016Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book017Valuation

-- ValuedFieldTheory.Valuation.Henselian.Factorization.InfiniteApproximation
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

structure HenselFactorizationFinitePrefixState
    {R : Type*} [CommRing R] [IsLocalRing R] (π : R)
    (f g0 h0 : R[X]) (m d N : ℕ) where

  pCorr : ℕ → R[X]

  qCorr : ℕ → R[X]

  fErr : R[X]

  prefixFactor :
    ∀ r : ℕ, r ≤ N →
      ∃ fr : R[X],
        f - henselFactorization_henselIterate π g0 pCorr r *
            henselFactorization_henselIterate π h0 qCorr r =
          Polynomial.C (π ^ (r + 1)) * fr

  pCorrDeg : ∀ r : ℕ, (pCorr r).natDegree ≤ m

  qCorrDeg : ∀ r : ℕ, (qCorr r).natDegree ≤ d - m

  factor :
    f - henselFactorization_henselIterate π g0 pCorr N *
        henselFactorization_henselIterate π h0 qCorr N =
      Polynomial.C (π ^ (N + 1)) * fErr

  gDeg : (henselFactorization_henselIterate π g0 pCorr N).natDegree ≤ m

  hDeg : (henselFactorization_henselIterate π h0 qCorr N).natDegree ≤ d - m

  gRed :
    ∀ i : ℕ,
      (henselFactorization_henselIterate π g0 pCorr N - g0).coeff i ∈
        IsLocalRing.maximalIdeal R

  hRed :
    ∀ i : ℕ,
      (henselFactorization_henselIterate π h0 qCorr N - h0).coeff i ∈
        IsLocalRing.maximalIdeal R

def henselFactorization_initialPrefixState_of_factor
    {R : Type*} [CommRing R] [IsLocalRing R]
    {π : R} {f g0 h0 f1 : R[X]} {m d : ℕ}
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hg0nat : g0.natDegree = m)
    (hh0deg : h0.natDegree ≤ d - m) :
    HenselFactorizationFinitePrefixState π f g0 h0 m d 0 := by
  refine
    { pCorr := fun _ => 0
      qCorr := fun _ => 0
      fErr := f1
      prefixFactor := ?_
      pCorrDeg := ?_
      qCorrDeg := ?_
      factor := ?_
      gDeg := ?_
      hDeg := ?_
      gRed := ?_
      hRed := ?_ }
  · intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    exact ⟨f1, by simpa using hfactor0⟩
  · intro r
    simp
  · intro r
    simp
  · simpa using hfactor0
  · simp [hg0nat]
  · simpa using hh0deg
  · intro i
    simp
  · intro i
    simp

def henselFactorization_chosenNextPrefixState_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N) :
    HenselFactorizationFinitePrefixState π f g0 h0 m d (N + 1) := by
  classical
  let hstep := henselFactorization_extend_finite_prefix_one_step_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
      (gbar := gbar) (m := m) (d := d) (n := N)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd
      s.pCorr s.qCorr s.prefixFactor s.factor s.gDeg s.hDeg
  let p := Classical.choose hstep
  have hpstep := Classical.choose_spec hstep
  let q := Classical.choose hpstep
  have hqstep := Classical.choose_spec hpstep
  let fnNext := Classical.choose hqstep
  have hspec := Classical.choose_spec hqstep
  have hpdeg : p.natDegree ≤ m := hspec.1
  have hqdeg : q.natDegree ≤ d - m := hspec.2.1
  have hprefixOld :
      ∀ r : ℕ, r ≤ N →
        ∃ fr : R[X],
          f - henselFactorization_henselIterate π g0
                (Function.update s.pCorr (N + 1) p) r *
              henselFactorization_henselIterate π h0
                (Function.update s.qCorr (N + 1) q) r =
            Polynomial.C (π ^ (r + 1)) * fr := hspec.2.2.1
  have hfactorNext :
      f - henselFactorization_henselIterate π g0
            (Function.update s.pCorr (N + 1) p) (N + 1) *
          henselFactorization_henselIterate π h0
            (Function.update s.qCorr (N + 1) q) (N + 1) =
        Polynomial.C (π ^ (N + 2)) * fnNext := hspec.2.2.2.1
  have hgNextDeg :
      (henselFactorization_henselIterate π g0
        (Function.update s.pCorr (N + 1) p) (N + 1)).natDegree ≤ m :=
    hspec.2.2.2.2.1
  have hhNextDeg :
      (henselFactorization_henselIterate π h0
        (Function.update s.qCorr (N + 1) q) (N + 1)).natDegree ≤ d - m :=
    hspec.2.2.2.2.2.1
  have hgNextRed :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π g0
            (Function.update s.pCorr (N + 1) p) (N + 1) - g0).coeff i ∈
          IsLocalRing.maximalIdeal R :=
    hspec.2.2.2.2.2.2.1
  have hhNextRed :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π h0
            (Function.update s.qCorr (N + 1) q) (N + 1) - h0).coeff i ∈
          IsLocalRing.maximalIdeal R :=
    hspec.2.2.2.2.2.2.2
  refine
    { pCorr := Function.update s.pCorr (N + 1) p
      qCorr := Function.update s.qCorr (N + 1) q
      fErr := fnNext
      prefixFactor := ?_
      pCorrDeg := ?_
      qCorrDeg := ?_
      factor := ?_
      gDeg := hgNextDeg
      hDeg := hhNextDeg
      gRed := hgNextRed
      hRed := hhNextRed }
  · intro r hr
    by_cases htop : r = N + 1
    · subst r
      exact ⟨fnNext, by simpa [Nat.add_assoc] using hfactorNext⟩
    · have hrn : r ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hr htop)
      exact hprefixOld r hrn
  · exact henselFactorization_update_corr_natDegree_le s.pCorrDeg hpdeg
  · exact henselFactorization_update_corr_natDegree_le s.qCorrDeg hqdeg
  · simpa [Nat.add_assoc] using hfactorNext

theorem henselFactorization_chosenNextPrefixState_pCorr_of_ne_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N r : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N)
    (hr : r ≠ N + 1) :
    (henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd s).pCorr r =
      s.pCorr r := by
  unfold henselFactorization_chosenNextPrefixState_of_mem_span
  simp [Function.update_of_ne hr]

theorem henselFactorization_chosenNextPrefixState_qCorr_of_ne_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N r : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N)
    (hr : r ≠ N + 1) :
    (henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd s).qCorr r =
      s.qCorr r := by
  unfold henselFactorization_chosenNextPrefixState_of_mem_span
  simp [Function.update_of_ne hr]

def henselFactorization_prefixStateSeq_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    (N : ℕ) → HenselFactorizationFinitePrefixState π f g0 h0 m d N
  | 0 =>
      henselFactorization_initialPrefixState_of_factor
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (f1 := f1) (m := m) (d := d)
        hfactor0 hg0nat hh0deg
  | N + 1 =>
      henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N)

theorem henselFactorization_prefixStateSeq_pCorr_eq_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).pCorr M =
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd M).pCorr M := by
  intro M N hMN
  induction N generalizing M with
  | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
      subst M
      rfl
  | succ N ih =>
      by_cases htop : M = N + 1
      · subst M
        rfl
      · have hMN' : M ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hMN htop)
        calc
          (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd (N + 1)).pCorr M =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd N).pCorr M := by
              simpa [henselFactorization_prefixStateSeq_of_mem_span] using
                henselFactorization_chosenNextPrefixState_pCorr_of_ne_of_mem_span
                  (π := π) hπne hπmem
                  (f := f) (g0 := g0) (h0 := h0)
                  (a := a) (b := b) (e := e)
                  (gbar := gbar) (m := m) (d := d) (N := N) (r := M)
                  hf hg0map hg0nat hgbar_nat hglead hh0deg
                  hbezFactor hmd
                  (henselFactorization_prefixStateSeq_of_mem_span
                    (π := π) (f := f) (g0 := g0) (h0 := h0)
                    (a := a) (b := b) (f1 := f1) (e := e)
                    (gbar := gbar) (m := m) (d := d)
                    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
                    hfactor0 hbezFactor hmd N)
                  htop
          _ =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd M).pCorr M := ih hMN'

theorem henselFactorization_prefixStateSeq_qCorr_eq_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).qCorr M =
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd M).qCorr M := by
  intro M N hMN
  induction N generalizing M with
  | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
      subst M
      rfl
  | succ N ih =>
      by_cases htop : M = N + 1
      · subst M
        rfl
      · have hMN' : M ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hMN htop)
        calc
          (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd (N + 1)).qCorr M =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd N).qCorr M := by
              simpa [henselFactorization_prefixStateSeq_of_mem_span] using
                henselFactorization_chosenNextPrefixState_qCorr_of_ne_of_mem_span
                  (π := π) hπne hπmem
                  (f := f) (g0 := g0) (h0 := h0)
                  (a := a) (b := b) (e := e)
                  (gbar := gbar) (m := m) (d := d) (N := N) (r := M)
                  hf hg0map hg0nat hgbar_nat hglead hh0deg
                  hbezFactor hmd
                  (henselFactorization_prefixStateSeq_of_mem_span
                    (π := π) (f := f) (g0 := g0) (h0 := h0)
                    (a := a) (b := b) (f1 := f1) (e := e)
                    (gbar := gbar) (m := m) (d := d)
                    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
                    hfactor0 hbezFactor hmd N)
                  htop
          _ =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd M).qCorr M := ih hMN'

def henselFactorization_infinitePCorr_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (n : ℕ) : R[X] :=
  (henselFactorization_prefixStateSeq_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd n).pCorr n

def henselFactorization_infiniteQCorr_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (n : ℕ) : R[X] :=
  (henselFactorization_prefixStateSeq_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd n).qCorr n

theorem henselFactorization_infinitePCorr_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ n : ℕ,
      (henselFactorization_infinitePCorr_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd n).natDegree ≤ m := by
  intro n
  unfold henselFactorization_infinitePCorr_of_mem_span
  exact
    (henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd n).pCorrDeg n

theorem henselFactorization_infiniteQCorr_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ n : ℕ,
      (henselFactorization_infiniteQCorr_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd n).natDegree ≤ d - m := by
  intro n
  unfold henselFactorization_infiniteQCorr_of_mem_span
  exact
    (henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd n).qCorrDeg n

theorem henselFactorization_prefixStateSeq_pCorr_eq_infinite_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {r N : ℕ}, r ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).pCorr r =
        henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd r := by
  intro r N hr
  unfold henselFactorization_infinitePCorr_of_mem_span
  exact henselFactorization_prefixStateSeq_pCorr_eq_of_le_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd hr

theorem henselFactorization_prefixStateSeq_qCorr_eq_infinite_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {r N : ℕ}, r ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).qCorr r =
        henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd r := by
  intro r N hr
  unfold henselFactorization_infiniteQCorr_of_mem_span
  exact henselFactorization_prefixStateSeq_qCorr_eq_of_le_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd hr

theorem henselFactorization_infiniteCorr_factor_prefix_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      ∃ fN : R[X],
        f - henselFactorization_henselIterate π g0
              (henselFactorization_infinitePCorr_of_mem_span
                (π := π) hπne hπmem
                (f := f) (g0 := g0) (h0 := h0)
                (a := a) (b := b) (f1 := f1) (e := e)
                (gbar := gbar) (m := m) (d := d)
                hf hg0map hg0nat hgbar_nat hglead hh0deg
                hfactor0 hbezFactor hmd) N *
            henselFactorization_henselIterate π h0
              (henselFactorization_infiniteQCorr_of_mem_span
                (π := π) hπne hπmem
                (f := f) (g0 := g0) (h0 := h0)
                (a := a) (b := b) (f1 := f1) (e := e)
                (gbar := gbar) (m := m) (d := d)
                hf hg0map hg0nat hgbar_nat hglead hh0deg
                hfactor0 hbezFactor hmd) N =
          Polynomial.C (π ^ (N + 1)) * fN := by
  intro N
  let S :=
    henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N
  have hp :
      henselFactorization_henselIterate π g0 S.pCorr N =
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N := by
    apply henselFactorization_henselIterate_eq_of_corr_eq_le
    intro k hk
    simpa [S] using
      henselFactorization_prefixStateSeq_pCorr_eq_infinite_of_le_of_mem_span
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd (r := k) (N := N) hk
  have hq :
      henselFactorization_henselIterate π h0 S.qCorr N =
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N := by
    apply henselFactorization_henselIterate_eq_of_corr_eq_le
    intro k hk
    simpa [S] using
      henselFactorization_prefixStateSeq_qCorr_eq_infinite_of_le_of_mem_span
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd (r := k) (N := N) hk
  exact ⟨S.fErr, by simpa [S, hp, hq] using S.factor⟩

theorem henselFactorization_infiniteCorr_error_coeff_mem_maximalIdeal_pow_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (f - henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N *
          henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (N + 1) := by
  intro N i
  rcases henselFactorization_infiniteCorr_factor_prefix_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N with
    ⟨fN, hfactor⟩
  exact henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    (π := π) (n := N + 1) hπmem hfactor i

theorem henselFactorization_infiniteGIter_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      (henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N).natDegree ≤ m := by
  exact henselFactorization_henselIterate_natDegree_le
    (π := π) (F0 := g0)
    (corr := henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)
    (M := m)
    (by simp [hg0nat])
    (henselFactorization_infinitePCorr_natDegree_le_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      (henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N).natDegree ≤ d - m := by
  exact henselFactorization_henselIterate_natDegree_le
    (π := π) (F0 := h0)
    (corr := henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)
    (M := d - m)
    hh0deg
    (henselFactorization_infiniteQCorr_natDegree_le_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteGIter_reduction_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N - g0).coeff i ∈
        IsLocalRing.maximalIdeal R :=
  henselFactorization_henselIterate_reduction_of_mem
    (π := π) hπmem g0
    (henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_reduction_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N - h0).coeff i ∈
        IsLocalRing.maximalIdeal R :=
  henselFactorization_henselIterate_reduction_of_mem
    (π := π) hπmem h0
    (henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteGIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
      (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N -
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          M).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (M + 1) :=
  henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    (π := π) hπmem g0
    (henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
      (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N -
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          M).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (M + 1) :=
  henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    (π := π) hπmem h0
    (henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.PrincipalLimits
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_infiniteG_coeff_spanAdicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (Ideal.span ({π} : Set R))
      (fun N : ℕ =>
        (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (Ideal.span ({π} : Set R))
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
        (π := π) g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        hMN i)
    i

theorem henselFactorization_exists_infiniteG_spanLimitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G : R[X], G.natDegree ≤ m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - G).coeff i ∈
          Ideal.span ({π} : Set R) ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (Ideal.span ({π} : Set R))
      (N := m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteGIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteG_coeff_spanAdicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteH_coeff_spanAdicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (Ideal.span ({π} : Set R))
      (fun N : ℕ =>
        (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (Ideal.span ({π} : Set R))
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
        (π := π) h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        hMN i)
    i

theorem henselFactorization_exists_infiniteH_spanLimitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ H : R[X], H.natDegree ≤ d - m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - H).coeff i ∈
          Ideal.span ({π} : Set R) ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (Ideal.span ({π} : Set R))
      (N := d - m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteHIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteH_coeff_spanAdicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteCorr_error_coeff_mem_span_pow_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (f - henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N *
          henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N).coeff i ∈
        Ideal.span ({π} : Set R) ^ (N + 1) := by
  intro N i
  rcases henselFactorization_infiniteCorr_factor_prefix_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N with
    ⟨fN, hfactor⟩
  exact henselFactorization_coeff_mem_span_pow_of_factor
    (π := π) (n := N + 1) hfactor i

theorem henselFactorization_exists_limit_factorization_of_mem_span_principal
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    [IsHausdorff (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_infiniteG_spanLimitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd with
    ⟨G, hGdeg, hGlim⟩
  rcases henselFactorization_exists_infiniteH_spanLimitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd with
    ⟨H, hHdeg, hHlim⟩
  let I : Ideal R := Ideal.span ({π} : Set R)
  have hfactor : f = G * H := by
    apply henselFactorization_limit_factor_eq_of_approximants
      (I := I)
      (Gseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (Hseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
    · intro n i
      exact (Ideal.pow_le_pow_right (Nat.le_succ n))
        (by
          simpa [I] using
            henselFactorization_infiniteCorr_error_coeff_mem_span_pow_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd n i)
    · simpa [I] using hGlim
    · simpa [I] using hHlim
  have hGredSpan : ∀ i : ℕ, (G - g0).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := Ideal.span ({π} : Set R))
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (P := G) (P0 := g0) hGlim
      (henselFactorization_henselIterate_span_singleton g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd))
  have hHredSpan : ∀ i : ℕ, (H - h0).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := Ideal.span ({π} : Set R))
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (P := H) (P0 := h0) hHlim
      (henselFactorization_henselIterate_span_singleton h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd))
  have hspan_le :
      Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπmem
  have hGred : ∀ i : ℕ, (G - g0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    fun i => hspan_le (hGredSpan i)
  have hHred : ∀ i : ℕ, (H - h0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    fun i => hspan_le (hHredSpan i)
  have hGmap0 :
      G.map (IsLocalRing.residue R) =
        g0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hGred
  have hHmap0 :
      H.map (IsLocalRing.residue R) =
        h0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hHred
  refine ⟨G, H, hGdeg, hHdeg, hfactor, ?_, ?_⟩
  · rw [hGmap0, hg0map]
  · rw [hHmap0, hh0map]

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.WeakLimits
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_infiniteG_coeff_adicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (IsLocalRing.maximalIdeal R)
      (fun N : ℕ =>
        (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (IsLocalRing.maximalIdeal R)
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_infiniteGIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd hMN i)
    i

theorem henselFactorization_exists_infiniteG_limitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G : R[X], G.natDegree ≤ m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - G).coeff i ∈
          IsLocalRing.maximalIdeal R ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (IsLocalRing.maximalIdeal R)
      (N := m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteGIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteG_coeff_adicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteH_coeff_adicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (IsLocalRing.maximalIdeal R)
      (fun N : ℕ =>
        (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (IsLocalRing.maximalIdeal R)
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_infiniteHIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd hMN i)
    i

theorem henselFactorization_exists_infiniteH_limitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ H : R[X], H.natDegree ≤ d - m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - H).coeff i ∈
          IsLocalRing.maximalIdeal R ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (IsLocalRing.maximalIdeal R)
      (N := d - m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteHIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteH_coeff_adicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_exists_limit_factorization_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_infiniteG_limitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd with
    ⟨G, hGdeg, hGlim⟩
  rcases henselFactorization_exists_infiniteH_limitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd with
    ⟨H, hHdeg, hHlim⟩
  have hfactor : f = G * H := by
    apply henselFactorization_limit_factor_eq_of_approximants
      (I := IsLocalRing.maximalIdeal R)
      (Gseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (Hseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
    · intro n i
      exact (Ideal.pow_le_pow_right (Nat.le_succ n))
        (henselFactorization_infiniteCorr_error_coeff_mem_maximalIdeal_pow_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd n i)
    · exact hGlim
    · exact hHlim
  have hGred : ∀ i : ℕ, (G - g0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := IsLocalRing.maximalIdeal R)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (P := G) (P0 := g0) hGlim
      (henselFactorization_infiniteGIter_reduction_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
  have hHred : ∀ i : ℕ, (H - h0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := IsLocalRing.maximalIdeal R)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (P := H) (P0 := h0) hHlim
      (henselFactorization_infiniteHIter_reduction_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
  have hGmap0 :
      G.map (IsLocalRing.residue R) =
        g0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hGred
  have hHmap0 :
      H.map (IsLocalRing.residue R) =
        h0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hHred
  refine ⟨G, H, hGdeg, hHdeg, hfactor, ?_, ?_⟩
  · rw [hGmap0, hg0map]
  · rw [hHmap0, hh0map]

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.Assembly
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    exact henselFactorization_exists_limit_factorization_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    let : IsPrecomplete (Ideal.span ({π} : Set R)) R :=
      hpre π hπne hπmem
    let : IsHausdorff (Ideal.span ({π} : Set R)) R :=
      hhaus π hπne hπmem
    exact henselFactorization_exists_limit_factorization_of_mem_span_principal
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

theorem henselFactorization_exists_degreeControlledLifts_of_residual_factorization
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f : R[X]} {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar) :
    ∃ g0 h0 : R[X],
      g0.map (IsLocalRing.residue R) = gbar ∧
        h0.map (IsLocalRing.residue R) = hbar ∧
          g0.natDegree = gbar.natDegree ∧
            h0.natDegree ≤ f.natDegree - gbar.natDegree ∧
              gbar.natDegree ≤ f.natDegree ∧
                gbar.leadingCoeff ≠ 0 := by
  have hfmap :
      (f.map (IsLocalRing.residue R)).natDegree ≤ f.natDegree :=
    henselFactorization_map_natDegree_le_of_natDegree_le
      (IsLocalRing.residue R) le_rfl
  have hgbar_ne : gbar ≠ 0 := by
    intro hgbar
    apply hprim
    rw [hfbar, hgbar, zero_mul]
  have hhbar_ne : hbar ≠ 0 := by
    intro hhbar
    apply hprim
    rw [hfbar, hhbar, mul_zero]
  have hglead : gbar.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hgbar_ne
  have hprod_degree :
      (gbar * hbar).natDegree ≤ f.natDegree := by
    simpa [hfbar] using hfmap
  have hsum :
      gbar.natDegree + hbar.natDegree ≤ f.natDegree := by
    simpa [Polynomial.natDegree_mul hgbar_ne hhbar_ne] using hprod_degree
  have hmd : gbar.natDegree ≤ f.natDegree :=
    (Nat.le_add_right gbar.natDegree hbar.natDegree).trans hsum
  have hhbar_deg :
      hbar.natDegree ≤ f.natDegree - gbar.natDegree :=
    henselFactorization_residual_right_natDegree_le
      (fbar := f.map (IsLocalRing.residue R))
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hfmap rfl hglead
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective gbar with
    ⟨g0, hg0map, hg0nat⟩
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective hbar with
    ⟨h0, hh0map, hh0nat⟩
  refine ⟨g0, h0, hg0map, hh0map, hg0nat, ?_, hmd, hglead⟩
  simpa [hh0nat] using hhbar_deg

theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
      (f := f) (g0 := g0) (h0 := h0)
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases
      henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
        (R := R) hpre hhaus
        (f := f) (g0 := g0) (h0 := h0)
        (gbar := gbar) (hbar := hbar)
        (m := gbar.natDegree) (d := f.natDegree)
        hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.SpectralExtension
section
noncomputable section

namespace AbsoluteValue

private abbrev spectral_withAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨WithAbs.toAbs v x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

private instance withAbsAlgebra_isAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : AbsoluteValue K ℝ) :
    Algebra.IsAlgebraic (WithAbs v) L := by
  exact Algebra.IsAlgebraic.tower_top
    (K := K) (L := WithAbs v) (A := L)

private theorem withAbs_isUltrametricDist
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : IsNonarchimedean (v : K → ℝ)) :
    IsUltrametricDist (WithAbs v) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
  intro x y
  simpa [WithAbs.norm_eq_apply_ofAbs] using
    hnonarch (WithAbs.equiv v x) (WithAbs.equiv v y)

private theorem spectral_spectralNorm_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : K) :
    spectralNorm (WithAbs v) L (algebraMap K L x) = v x := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  simpa [WithAbs.algebraMap_left_apply, WithAbs.norm_eq_apply_ofAbs] using
    (spectralNorm_extends
      (K := WithAbs v) (L := L) ((WithAbs.equiv v).symm x))

private theorem spectral_spectralNorm_strong_triangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hnonarch : IsNonarchimedean (v : K → ℝ)) (x y : L) :
    spectralNorm (WithAbs v) L (x + y) ≤
      max (spectralNorm (WithAbs v) L x)
        (spectralNorm (WithAbs v) L y) := by
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  exact isNonarchimedean_spectralNorm
    (K := WithAbs v) (L := L) x y

theorem spectral_spectralNorm_eq_zero_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    spectralNorm (WithAbs v) L x = 0 ↔ x = 0 := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  constructor
  · intro hx
    exact eq_zero_of_map_spectralNorm_eq_zero
      (K := WithAbs v) (L := L) hx
      (Algebra.IsAlgebraic.isAlgebraic x)
  · intro hx
    rw [hx]
    exact spectralNorm_zero (K := WithAbs v) (L := L)

theorem spectral_spectralNorm_mul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) (x y : L) :
    spectralNorm (WithAbs v) L (x * y) =
      spectralNorm (WithAbs v) L x *
        spectralNorm (WithAbs v) L y := by
  let : NontriviallyNormedField (WithAbs v) :=
    spectral_withAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  simpa [spectralAlgNorm_def] using
    (spectralAlgNorm_mul (K := WithAbs v) (L := L) x y)

noncomputable def spectralExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ := by
  refine
    { toFun :=
        spectralNorm (WithAbs v) L
      map_mul' := ?proofMapmul, nonneg' := ?proofNonneg, eq_zero' := ?proofEqzero, add_le' := ?proofAddle }
  case proofMapmul =>
    intro x y
    exact 
      spectral_spectralNorm_mul (K := K) (L := L)
        v hcomplete hnonarch hv x y
  case proofNonneg =>
    intro x
    exact spectralNorm_nonneg (K := WithAbs v) (L := L) x
  case proofEqzero =>
    intro x
    exact spectral_spectralNorm_eq_zero_iff (K := K) (L := L) v x
  case proofAddle =>
    intro x y
    have hstrong :=
      spectral_spectralNorm_strong_triangle v hnonarch x y
    have hx_nonneg :
        0 ≤ spectralNorm (WithAbs v) L x :=
      spectralNorm_nonneg (K := WithAbs v) (L := L) x
    have hy_nonneg :
        0 ≤ spectralNorm (WithAbs v) L y :=
      spectralNorm_nonneg (K := WithAbs v) (L := L) y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

theorem spectralExtension_isNonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    IsNonarchimedean
      (spectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv : L → ℝ) := by
  intro x y
  simpa [spectralExtension] using
    spectral_spectralNorm_strong_triangle v hnonarch x y

theorem spectralExtension_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    Extends v (spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv) :=
  spectral_spectralNorm_extends_base v

private theorem spectral_unique_spectralNorm
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : Extends v w)
    (x : L) :
    w x = spectralNorm (WithAbs v) L x := by
  let : NontriviallyNormedField (WithAbs v) :=
    spectral_withAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  refine spectralNorm_unique_field_norm_ext
    (K := WithAbs v) (L := L) (f := w) ?_ x
  intro a
  rw [WithAbs.algebraMap_left_apply, hw_ext]
  exact (WithAbs.norm_eq_apply_ofAbs v a).symm

theorem eq_spectralExtension_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : Extends v w) :
    w = spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv := by
  ext x
  exact spectral_unique_spectralNorm
    v hcomplete hnonarch hv w hw_ext x

end AbsoluteValue

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Filtration
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

def higherPrincipalUnitGroup
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) (n : ℕ) :
    Subgroup F.valuationSubringˣ where
  carrier := {u | (u : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n}
  one_mem' := by
    simp
  mul_mem' := by
    intro x y hx hy
    have hxy :
        ((x * y : F.valuationSubringˣ) : F.valuationSubring) - 1 =
          (x : F.valuationSubring) * ((y : F.valuationSubring) - 1) +
            ((x : F.valuationSubring) - 1) := by
      simp
      ring
    change ((x * y : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n
    rw [hxy]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) hx
  inv_mem' := by
    intro x hx
    have hxinv :
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 =
            -(((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
              ((x : F.valuationSubring) - 1)) := by
      calc
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 =
            ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) -
              ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
                (x : F.valuationSubring) := by
          simp
        _ = -(((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
              ((x : F.valuationSubring) - 1)) := by
          ring
    change ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n
    rw [hxinv]
    exact (F.maximalIdeal ^ n).neg_mem
      (Ideal.mul_mem_left (F.maximalIdeal ^ n)
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) hx)

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

@[simp] theorem mem_iff (n : ℕ) (u : F.valuationSubringˣ) :
    u ∈ higherPrincipalUnitGroup F n ↔
      (u : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n :=
  Iff.rfl

theorem antitone {m n : ℕ} (h : m ≤ n) :
    higherPrincipalUnitGroup F n ≤ higherPrincipalUnitGroup F m := by
  intro u hu
  exact (Ideal.pow_le_pow_right h) hu

theorem one_add_pow_prime_sub_one_mem_pow_succ
    {R : Type*} [CommRing R] (I : Ideal R)
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hp_mem : (p : R) ∈ I) {a : R} (ha : a ∈ I ^ n) :
    (1 + a) ^ p - 1 ∈ I ^ (n + 1) := by
  rcases exists_add_pow_prime_eq hp (1 : R) a with ⟨r, hr⟩
  have hnp : n + 1 ≤ n * p := by
    exact (Nat.add_le_add_left hn n).trans
      (by simpa [Nat.mul_two] using Nat.mul_le_mul_left n hp.two_le)
  have ha_pow_np : a ^ p ∈ I ^ (n * p) := by
    simpa [pow_mul] using (Ideal.pow_mem_pow ha p)
  have ha_pow_succ : a ^ p ∈ I ^ (n + 1) :=
    Ideal.pow_le_pow_right hnp ha_pow_np
  have ha_p_succ : a * (p : R) ∈ I ^ (n + 1) := by
    simpa [pow_succ] using (Ideal.mul_mem_mul ha hp_mem)
  have hp_a_succ : (p : R) * a ∈ I ^ (n + 1) := by
    simpa [mul_comm] using ha_p_succ
  have hp_a_r_succ : (p : R) * a * r ∈ I ^ (n + 1) :=
    (I ^ (n + 1)).mul_mem_right r hp_a_succ
  have hbinom : (1 + a) ^ p - 1 = a ^ p + (p : R) * a * r := by
    rw [hr]
    ring
  rw [hbinom]
  exact Ideal.add_mem _ ha_pow_succ hp_a_r_succ

theorem natCast_mem_maximalIdeal_of_residue_ringChar_eq
    {p : ℕ} (hchar : ringChar F.residueField = p) :
    (p : F.valuationSubring) ∈ F.maximalIdeal := by
  have : CharP F.residueField p := (ringChar.eq_iff (R := F.residueField)).1 hchar
  rw [← F.residue_eq_zero_iff]
  rw [map_natCast]
  exact CharP.cast_eq_zero F.residueField p

theorem pow_mem_succ_of_natCast_mem_maximalIdeal
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hp_mem : (p : F.valuationSubring) ∈ F.maximalIdeal)
    {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup F n) :
    u ^ p ∈ higherPrincipalUnitGroup F (n + 1) := by
  rw [higherPrincipalUnitGroup.mem_iff] at hu ⊢
  let a : F.valuationSubring := (u : F.valuationSubring) - 1
  have hu_eq : (u : F.valuationSubring) = 1 + a := by
    simp [a]
  have hpow :
      ((u ^ p : F.valuationSubringˣ) : F.valuationSubring) =
        (u : F.valuationSubring) ^ p := by
    simp
  rw [hpow, hu_eq]
  exact
    higherPrincipalUnitGroup.one_add_pow_prime_sub_one_mem_pow_succ
      F.maximalIdeal hp hn hp_mem hu

theorem pow_mem_succ_of_residue_ringChar_eq
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hchar : ringChar F.residueField = p)
    {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup F n) :
    u ^ p ∈ higherPrincipalUnitGroup F (n + 1) :=
  higherPrincipalUnitGroup.pow_mem_succ_of_natCast_mem_maximalIdeal
    F hp hn
    (higherPrincipalUnitGroup.natCast_mem_maximalIdeal_of_residue_ringChar_eq
      F hchar)
    hu

@[simp] theorem zero_eq_top :
    higherPrincipalUnitGroup F 0 = ⊤ := by
  ext u
  simp [higherPrincipalUnitGroup]

def residueUnitHom :
    F.valuationSubringˣ →* F.residueFieldˣ :=
  Units.map F.residueMap.toMonoidHom

@[simp] theorem residueUnitHom_apply (u : F.valuationSubringˣ) :
    ((higherPrincipalUnitGroup.residueUnitHom F u : F.residueFieldˣ) :
        F.residueField) =
      F.residueMap (u : F.valuationSubring) :=
  rfl

theorem mem_one_iff_residue_eq_one (u : F.valuationSubringˣ) :
    u ∈ higherPrincipalUnitGroup F 1 ↔
      F.residueMap (u : F.valuationSubring) = 1 := by
  rw [higherPrincipalUnitGroup.mem_iff, pow_one]
  constructor
  · intro hu
    have hres :
        F.residueMap (u : F.valuationSubring) = F.residueMap 1 := by
      exact
        (residue_eq_residue_iff_sub_mem_maximalIdeal
          (R := F.valuationSubring) (u : F.valuationSubring) 1).2 hu
    simpa using hres
  · intro hu
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := F.valuationSubring) (u : F.valuationSubring) 1).1
        (by simpa using hu)

theorem residueUnitHom_eq_one_iff (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F u = 1 ↔
      u ∈ higherPrincipalUnitGroup F 1 := by
  constructor
  · intro hu
    apply (higherPrincipalUnitGroup.mem_one_iff_residue_eq_one F u).2
    have hval :=
      congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) hu
    simpa using hval
  · intro hu
    apply Units.ext
    simpa using (higherPrincipalUnitGroup.mem_one_iff_residue_eq_one F u).1 hu

theorem residueUnitHom_eq_iff_residue_eq
    (u v : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F u =
        higherPrincipalUnitGroup.residueUnitHom F v ↔
      F.residueMap (u : F.valuationSubring) =
        F.residueMap (v : F.valuationSubring) := by
  constructor
  · intro h
    exact congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) h
  · intro h
    apply Units.ext
    simpa using h
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.AutomorphismTransport
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

def valuationSubringRingEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.valuationSubring ≃+* F.valuationSubring :=
  RingEquiv.restrict e F.valuation.valuationSubring
    F.valuation.valuationSubring hmem

theorem valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (x : F.valuationSubring) :
    valuationSubringRingEquivOfPreserves F e hmem x ∈ F.maximalIdeal ^ n ↔
      x ∈ F.maximalIdeal ^ n := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  have hmax :
      F.maximalIdeal.map
          (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal :=
    IsLocalRing.map_ringEquiv_maximalIdeal r
  have hmap :
      (F.maximalIdeal ^ n).map (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal ^ n := by
    rw [Ideal.map_pow, hmax]
  constructor
  · intro hx
    rw [← hmap] at hx
    rw [Ideal.mem_map_iff_of_surjective
      (r : F.valuationSubring →+* F.valuationSubring) r.surjective] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hy_eq : y = x := r.injective hyx
    simpa [hy_eq] using hy
  · intro hx
    rw [← hmap]
    exact Ideal.mem_map_of_mem (r : F.valuationSubring →+* F.valuationSubring) hx

noncomputable def valuationSubringResidueFieldEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.residueField ≃+* F.residueField := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  letI : IsLocalHom (r : F.valuationSubring →+* F.valuationSubring) :=
    IsLocalHom.of_surjective (r : F.valuationSubring →+* F.valuationSubring)
      r.surjective
  exact IsLocalRing.ResidueField.mapEquiv r

@[simp] theorem valuationSubringResidueFieldEquivOfPreserves_apply_residue
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (x : F.valuationSubring) :
    valuationSubringResidueFieldEquivOfPreserves F e hmem (F.residueMap x) =
      F.residueMap (valuationSubringRingEquivOfPreserves F e hmem x) := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  let : IsLocalHom (r : F.valuationSubring →+* F.valuationSubring) :=
    IsLocalHom.of_surjective (r : F.valuationSubring →+* F.valuationSubring)
      r.surjective
  rfl

def valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.valuationSubringˣ ≃* F.valuationSubringˣ :=
  Units.mapEquiv
    (valuationSubringRingEquivOfPreserves F e hmem).toMulEquiv

@[simp] theorem valuationSubringUnitEquivOfPreserves_apply
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (u : F.valuationSubringˣ) :
    ((valuationSubringUnitEquivOfPreserves F e hmem u :
        F.valuationSubringˣ) : F.valuationSubring) =
      valuationSubringRingEquivOfPreserves F e hmem
        (u : F.valuationSubring) :=
  rfl

theorem residueUnitHom_valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      Units.map
        (valuationSubringResidueFieldEquivOfPreserves F e hmem).toMonoidHom
        (higherPrincipalUnitGroup.residueUnitHom F u) := by
  apply Units.ext
  simp [higherPrincipalUnitGroup.residueUnitHom,
    valuationSubringUnitEquivOfPreserves_apply]

theorem valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u ∈
        higherPrincipalUnitGroup F n ↔
      u ∈ higherPrincipalUnitGroup F n := by
  rw [higherPrincipalUnitGroup.mem_iff, higherPrincipalUnitGroup.mem_iff]
  have hsub :
      ((valuationSubringUnitEquivOfPreserves F e hmem u :
          F.valuationSubringˣ) : F.valuationSubring) - 1 =
        valuationSubringRingEquivOfPreserves F e hmem
          ((u : F.valuationSubring) - 1) := by
    simp [valuationSubringUnitEquivOfPreserves_apply]
  rw [hsub]
  exact valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff F e hmem
    n ((u : F.valuationSubring) - 1)

theorem higherPrincipalUnitGroup_map_valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) :
    (higherPrincipalUnitGroup F n).map
        (valuationSubringUnitEquivOfPreserves F e hmem :
          F.valuationSubringˣ →* F.valuationSubringˣ) =
      higherPrincipalUnitGroup F n := by
  let ueq := valuationSubringUnitEquivOfPreserves F e hmem
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
      F e hmem n v).2 hv
  · intro hu
    refine ⟨ueq.symm u, ?_, by simp [ueq]⟩
    exact (valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
      F e hmem n (ueq.symm u)).1 (by simpa [ueq] using hu)

noncomputable def unitsModPrincipalUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n ≃*
      F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n :=
  QuotientGroup.congr (higherPrincipalUnitGroup F n)
    (higherPrincipalUnitGroup F n)
    (valuationSubringUnitEquivOfPreserves F e hmem)
    (higherPrincipalUnitGroup_map_valuationSubringUnitEquivOfPreserves F e hmem n)

@[simp] theorem unitsModPrincipalUnitEquivOfPreserves_mk
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (u : F.valuationSubringˣ) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem n
        (QuotientGroup.mk' (higherPrincipalUnitGroup F n) u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F n)
        (valuationSubringUnitEquivOfPreserves F e hmem u) :=
  rfl

theorem unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.residueUnitHom F
            (valuationSubringUnitEquivOfPreserves F e hmem u) =
          higherPrincipalUnitGroup.residueUnitHom F u)
    (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u / u ∈
      higherPrincipalUnitGroup F 1 := by
  rw [← higherPrincipalUnitGroup.residueUnitHom_eq_one_iff]
  rw [map_div, hres u]
  simp

theorem unitEquiv_mod_principalUnit_one_eq_of_residueUnitHom_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.residueUnitHom F
            (valuationSubringUnitEquivOfPreserves F e hmem u) =
          higherPrincipalUnitGroup.residueUnitHom F u)
    (u : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1)
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u := by
  exact
    (QuotientGroup.eq_iff_div_mem
      (N := higherPrincipalUnitGroup F 1)
      (x := valuationSubringUnitEquivOfPreserves F e hmem u)
      (y := u)).2
      (unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
        F e hmem hres u)

theorem unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u / u ∈
      higherPrincipalUnitGroup F 1 :=
  unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
    F e hmem
    (by
      intro v
      rw [residueUnitHom_valuationSubringUnitEquivOfPreserves]
      apply Units.ext
      exact hres
        ((higherPrincipalUnitGroup.residueUnitHom F v : F.residueFieldˣ) :
          F.residueField))
    u

theorem unitEquiv_mod_principalUnit_one_eq_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (u : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1)
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u := by
  exact
    (QuotientGroup.eq_iff_div_mem
      (N := higherPrincipalUnitGroup F 1)
      (x := valuationSubringUnitEquivOfPreserves F e hmem u)
      (y := u)).2
      (unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed
        F e hmem hres u)

theorem unitsModPrincipalUnitEquivOfPreserves_one_apply_eq_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem 1 q = q := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F 1) q
  rw [unitsModPrincipalUnitEquivOfPreserves_mk]
  exact unitEquiv_mod_principalUnit_one_eq_of_residueFieldEquiv_fixed
    F e hmem hres u

theorem unitsModPrincipalUnitEquivOfPreserves_one_eq_refl_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem 1 =
      MulEquiv.refl (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) := by
  ext q
  exact
    unitsModPrincipalUnitEquivOfPreserves_one_apply_eq_of_residueFieldEquiv_fixed
      F e hmem hres q
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueQuotient
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

theorem residueUnitHom_ker_eq :
    (higherPrincipalUnitGroup.residueUnitHom F).ker =
      higherPrincipalUnitGroup F 1 := by
  ext u
  rw [MonoidHom.mem_ker, higherPrincipalUnitGroup.residueUnitHom_eq_one_iff]

noncomputable def unitsModOneEquivResidueFieldUnits :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1 ≃* F.residueFieldˣ :=
  QuotientGroup.liftEquiv
    (higherPrincipalUnitGroup F 1)
    (by
      simpa [higherPrincipalUnitGroup.residueUnitHom] using
        (IsLocalRing.surjective_units_map_of_local_ringHom
          F.residueMap F.residue_surjective
          (inferInstanceAs (IsLocalHom F.residueMap))))
    (higherPrincipalUnitGroup.residueUnitHom_ker_eq F).symm

@[simp] theorem unitsModOneEquivResidueFieldUnits_mk
    (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F
        (QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u) =
      higherPrincipalUnitGroup.residueUnitHom F u := by
  rfl

theorem unitsModOneEquivResidueFieldUnits_unitsModPrincipalUnitEquivOfPreserves_one
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) :
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F
        (higherPrincipalUnitGroup.unitsModPrincipalUnitEquivOfPreserves
          F e hmem 1 q) =
      Units.map
        (valuationSubringResidueFieldEquivOfPreserves F e hmem).toMonoidHom
        (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F q) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F 1) q
  rw [higherPrincipalUnitGroup.unitsModPrincipalUnitEquivOfPreserves_mk,
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
    residueUnitHom_valuationSubringUnitEquivOfPreserves]
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- GaloisCohomology.Cyclic.TateH0.NormImage
section
namespace CyclicCohomology

open LocalFieldTheory
open CategoryTheory

noncomputable section

universe u

def unitsNormLinearMap (K L : Type) [Field K] [Field L] [Algebra K L]
    [Fintype Gal(L/K)] : Additive Lˣ →ₗ[ℤ] Additive Lˣ :=
  (Rep.ofAlgebraAutOnUnits K L).norm.asHom.hom.toLinearMap

lemma unitsNorm_mem_invariants (K L : Type) [Field K] [Field L] [Algebra K L]
    [Fintype Gal(L/K)] (x : Additive Lˣ) :
    unitsNormLinearMap K L x ∈ unitsInvariantSubmodule K L := by
  intro σ
  exact Representation.self_norm_apply (Rep.ofAlgebraAutOnUnits K L).ρ σ x

def unitsNormToInvariantsLinearMap (K L : Type) [Field K] [Field L] [Algebra K L]
    [Fintype Gal(L/K)] : Additive Lˣ →ₗ[ℤ] unitsInvariantSubmodule K L :=
  (unitsNormLinearMap K L).codRestrict (unitsInvariantSubmodule K L)
    (unitsNorm_mem_invariants K L)

def unitsTateH0NormSubmodule (K L : Type) [Field K] [Field L] [Algebra K L]
    [Fintype Gal(L/K)] : Submodule ℤ (unitsInvariantSubmodule K L) :=
  LinearMap.range (unitsNormToInvariantsLinearMap K L)

def tateUnitsH0IsoInvariantsQuotient (K L : Type)
    [Field K] [Field L] [Algebra K L] [Fintype Gal(L/K)] :
    tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0 ≅
      ModuleCat.of ℤ
        (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) := by
  let A := Rep.ofAlgebraAutOnUnits K L
  let S : ShortComplex (ModuleCat ℤ) :=
    .mk A.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ A)
      (Rep.norm_comp_d_eq_zero A)
  have hker :
      LinearMap.ker S.g.hom = unitsInvariantSubmodule K L := by
    exact groupCohomology.d₀₁_ker_eq_invariants A
  let eK : LinearMap.ker S.g.hom ≃ₗ[ℤ] unitsInvariantSubmodule K L :=
    LinearEquiv.ofEq _ _ hker
  have hboundary :
      (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
        unitsTateH0NormSubmodule K L := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      rfl
    · rintro ⟨z, rfl⟩
      refine ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
      apply Subtype.ext
      rfl
  let eQ :
      S.moduleCatLeftHomologyData.H ≅
        ModuleCat.of ℤ
          (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) :=
    (Submodule.Quotient.equiv _ _ eK hboundary).toModuleIso
  exact TateCohomology.isoZeroBoundary A ≪≫
    S.moduleCatHomologyIso ≪≫ eQ

theorem unitsNormLinearMap_apply_val (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (x : Lˣ) :
    (letI := AlgEquiv.fintype K L
     (Additive.toMul (unitsNormLinearMap K L (Additive.ofMul x)) : Lˣ).1) =
      algebraMap K L (Algebra.norm K (x : L)) := by
  let := AlgEquiv.fintype K L
  dsimp only [unitsNormLinearMap]
  change ((Additive.toMul
    ((Rep.ofAlgebraAutOnUnits K L).norm.asHom.hom (Additive.ofMul x)) : Lˣ).1) =
      algebraMap K L (Algebra.norm K (x : L))
  rw [← groupCohomology.norm_ofAlgebraAutOnUnits_eq (K := K) (L := L) x]
  rfl

@[simp]
lemma additive_toMul_finset_sum_units {ι : Type*} (L : Type*) [Field L]
    (s : Finset ι) (f : ι → Additive Lˣ) :
    Additive.toMul (Finset.sum s f) =
      Finset.prod s (fun i => Additive.toMul (f i)) := by
  classical
  refine Finset.induction_on s ?h0 ?hstep
  · simp
  · intro a s ha hs
    simp [Finset.sum_insert, Finset.prod_insert, ha, hs]

def additiveNormSubgroup (K L : Type u) [Field K] [Field L] [Algebra K L] :
    AddSubgroup (Additive Kˣ) :=
  (localNormSubgroup K L).toAddSubgroup

lemma additiveNormSubgroup_eq_ker_quotient_map (K L : Type u)
    [Field K] [Field L] [Algebra K L] :
    additiveNormSubgroup K L =
      (MonoidHom.toAdditive (normClass K L)).ker := by
  ext x
  change Additive.toMul x ∈ localNormSubgroup K L ↔
    Additive.ofMul (normClass K L (Additive.toMul x)) = 0
  constructor
  · intro hx
    exact congrArg Additive.ofMul
      ((normClass_eq_one_iff K L (Additive.toMul x)).mpr
        (MonoidHom.mem_range.mp hx))
  · intro hx
    exact MonoidHom.mem_range.mpr
      ((normClass_eq_one_iff K L (Additive.toMul x)).mp
        (Additive.ofMul.injective hx))

lemma invariantsUnitsAddEquivBaseUnits_unitsNorm_apply (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (x : Lˣ) :
    (letI := AlgEquiv.fintype K L
     invariantsUnitsAddEquivBaseUnits K L
        (unitsNormToInvariantsLinearMap K L (Additive.ofMul x))) =
      Additive.ofMul (normUnits K L x) := by
  let := AlgEquiv.fintype K L
  apply Additive.toMul.injective
  ext
  apply FaithfulSMul.algebraMap_injective K L
  rw [invariantsUnitsAddEquivBaseUnits_spec]
  exact (unitsNormLinearMap_apply_val K L x).trans (by rfl)

lemma invariantsUnitsAddEquivBaseUnits_map_tateNormSubgroup (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (letI := AlgEquiv.fintype K L
     (unitsTateH0NormSubmodule K L).toAddSubgroup.map
        (invariantsUnitsAddEquivBaseUnits K L).toAddMonoidHom) =
      additiveNormSubgroup K L := by
  let := AlgEquiv.fintype K L
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨z, rfl⟩
    change Additive.toMul
        (invariantsUnitsAddEquivBaseUnits K L
          (unitsNormToInvariantsLinearMap K L z)) ∈ localNormSubgroup K L
    let a : Lˣ := Additive.toMul z
    rw [show z = Additive.ofMul a by cases z; rfl]
    have hmap :=
      congrArg Additive.toMul
        (invariantsUnitsAddEquivBaseUnits_unitsNorm_apply K L a)
    rw [hmap]
    exact ⟨a, rfl⟩
  · intro hy
    change Additive.toMul y ∈ localNormSubgroup K L at hy
    rcases hy with ⟨x, hx⟩
    refine ⟨unitsNormToInvariantsLinearMap K L (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩, ?_⟩
    change
      invariantsUnitsAddEquivBaseUnits K L
          (unitsNormToInvariantsLinearMap K L (Additive.ofMul x)) = y
    calc
      invariantsUnitsAddEquivBaseUnits K L
          (unitsNormToInvariantsLinearMap K L (Additive.ofMul x))
          = Additive.ofMul (normUnits K L x) :=
            invariantsUnitsAddEquivBaseUnits_unitsNorm_apply K L x
      _ = Additive.ofMul (Additive.toMul y) := congrArg Additive.ofMul hx
      _ = y := by cases y; rfl

lemma invariantsUnitsEquivBaseUnits_map_tateNormSubmodule (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (letI := AlgEquiv.fintype K L
     (unitsTateH0NormSubmodule K L).map
        (invariantsUnitsEquivBaseUnits K L : unitsInvariantSubmodule K L →ₗ[ℤ] Additive Kˣ)) =
      (additiveNormSubgroup K L).toIntSubmodule := by
  let := AlgEquiv.fintype K L
  apply Submodule.toAddSubgroup_injective
  rw [Submodule.map_toAddSubgroup]
  exact invariantsUnitsAddEquivBaseUnits_map_tateNormSubgroup K L

end
end CyclicCohomology
end


-- ValuedFieldTheory.Valuation.Completion.PolynomialCRT
section
noncomputable section

namespace ValuationTheory
namespace Completion

universe u v

open scoped Polynomial
open Function

noncomputable def quotientInfAlgEquivPiQuotient
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [Finite ι]
    (I : ι → Ideal A) (hI : Pairwise (IsCoprime on I)) :
    (A ⧸ ⨅ i, I i) ≃ₐ[R] ∀ i, A ⧸ I i where
  __ := Ideal.quotientInfRingEquivPiQuotient I hI
  commutes' r := by
    ext i
    rfl

noncomputable def adjoinRootProdEquivPi
    {F : Type u} [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X])
    (hf : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    AdjoinRoot (∏ i, f i) ≃ₐ[F] ∀ i, AdjoinRoot (f i) := by
  let I : ι → Ideal F[X] := fun i => Ideal.span ({f i} : Set F[X])
  have hI : Pairwise (IsCoprime on I) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff (f i) (f j)).2
      (hf i j hij)
  have hInf : Ideal.span ({∏ i, f i} : Set F[X]) = ⨅ i, I i := by
    symm
    exact Ideal.iInf_span_singleton hf
  exact
    (Ideal.quotientEquivAlgOfEq F hInf).trans
      (quotientInfAlgEquivPiQuotient I hI)

@[simp]
theorem adjoinRootProdEquivPi_mk
    {F : Type u} [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X])
    (hf : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (g : F[X]) (i : ι) :
    adjoinRootProdEquivPi f hf (AdjoinRoot.mk (∏ i, f i) g) i =
      AdjoinRoot.mk (f i) g := by
  change Ideal.Quotient.mk (Ideal.span ({f i} : Set F[X])) g =
    Ideal.Quotient.mk (Ideal.span ({f i} : Set F[X])) g
  rfl

end Completion
end ValuationTheory

end
end


-- ValuedFieldTheory.Valuation.Completion.TensorProductProductFormulas
section
noncomputable section

namespace ValuationTheory
namespace Completion

universe u v w

open scoped TensorProduct

theorem baseChange_pi_finrank_eq_sum
    {K : Type u} {A : Type v} {L : Type w}
    [Field K] [Field A] [Field L] [Algebra K A] [Algebra K L]
    [FiniteDimensional K L]
    {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Field (B i)] [∀ i, Algebra A (B i)]
    [∀ i, Module.Finite A (B i)]
    (e : A ⊗[K] L ≃ₐ[A] ∀ i, B i) :
    Module.finrank K L = ∑ i, Module.finrank A (B i) := by
  calc
    Module.finrank K L = Module.finrank A (A ⊗[K] L) :=
      Module.finrank_baseChange.symm
    _ = Module.finrank A (∀ i, B i) := e.toLinearEquiv.finrank_eq
    _ = ∑ i, Module.finrank A (B i) := Module.finrank_pi_fintype A

theorem baseChange_pi_norm_eq_prod
    {K : Type u} {A : Type v} {L : Type w}
    [Field K] [Field A] [Field L] [Algebra K A] [Algebra K L]
    [FiniteDimensional K L]
    {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Field (B i)] [∀ i, Algebra A (B i)]
    [∀ i, Module.Finite A (B i)]
    (e : A ⊗[K] L ≃ₐ[A] ∀ i, B i) (x : L) :
    algebraMap K A (Algebra.norm K x) =
      ∏ i, Algebra.norm A (e (1 ⊗ₜ[K] x) i) := by
  calc
    algebraMap K A (Algebra.norm K x) =
        Algebra.norm A (1 ⊗ₜ[K] x) :=
      (algebra_norm_baseChange_tmul (A := A) x).symm
    _ = Algebra.norm A (e (1 ⊗ₜ[K] x)) :=
      (Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[K] x)).symm
    _ = ∏ i, Algebra.norm A (e (1 ⊗ₜ[K] x) i) :=
      algebra_norm_pi_apply B _

theorem baseChange_pi_trace_eq_sum
    {K : Type u} {A : Type v} {L : Type w}
    [Field K] [Field A] [Field L] [Algebra K A] [Algebra K L]
    [FiniteDimensional K L]
    {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Field (B i)] [∀ i, Algebra A (B i)]
    [∀ i, Module.Finite A (B i)]
    (e : A ⊗[K] L ≃ₐ[A] ∀ i, B i) (x : L) :
    algebraMap K A (Algebra.trace K L x) =
      ∑ i, Algebra.trace A (B i) (e (1 ⊗ₜ[K] x) i) := by
  calc
    algebraMap K A (Algebra.trace K L x) =
        Algebra.trace A (A ⊗[K] L) (1 ⊗ₜ[K] x) :=
      (algebra_trace_baseChange_tmul (A := A) x).symm
    _ = Algebra.trace A (∀ i, B i) (e (1 ⊗ₜ[K] x)) :=
      (Algebra.trace_eq_of_algEquiv e (1 ⊗ₜ[K] x)).symm
    _ = ∑ i, Algebra.trace A (B i) (e (1 ⊗ₜ[K] x) i) :=
      algebra_trace_pi_apply B _

end Completion
end ValuationTheory

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.RamificationGroup
section
namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

theorem decompositionGroup_mapEquiv_mem_principalUnitGroup
    (A : ValuationSubring L) (τ : decompositionGroup K A)
    {u : Lˣ} (hu : u ∈ A.principalUnitGroup) :
    Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u ∈ A.principalUnitGroup := by
  let uA : A.unitGroup := ⟨u, A.principal_units_le_units hu⟩
  let eA : A ≃+* A := MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
  let uA' : A.unitGroup :=
    A.unitGroupMulEquiv.symm
      (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA))
  have huKer :
      A.unitGroupMulEquiv uA ∈
        (Units.map (IsLocalRing.residue A).toMonoidHom).ker :=
    (A.coe_mem_principalUnitGroup_iff (x := uA)).mp hu
  have huRes :
      IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) = 1 := by
    have h :=
      congrArg
        (fun z : (IsLocalRing.ResidueField A)ˣ =>
          (z : IsLocalRing.ResidueField A))
        (MonoidHom.mem_ker.mp huKer)
    simpa using h
  have hresMapped :
      Units.map (IsLocalRing.residue A).toMonoidHom
          (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA)) = 1 := by
    ext
    change
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) = 1
    calc
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) =
          τ • IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) := by
        rw [← IsLocalRing.ResidueField.residue_smul]
        rfl
      _ = τ • (1 : IsLocalRing.ResidueField A) := by
        rw [huRes]
      _ = 1 := by
        simp
  have huA' :
      (uA' : Lˣ) ∈ A.principalUnitGroup := by
    rw [A.coe_mem_principalUnitGroup_iff (x := uA')]
    rw [MonoidHom.mem_ker]
    simpa [uA'] using hresMapped
  have huA'_coe :
      (uA' : Lˣ) =
        Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u := by
    ext
    rfl
  rw [← huA'_coe]
  exact huA'

instance ramificationGroup_normal (A : ValuationSubring L) :
    (ramificationGroup K A).Normal := by
  refine ⟨?_⟩
  intro σ hσ τ
  rw [mem_ramificationGroup_iff] at hσ ⊢
  intro x
  have hquot :
      automorphismUnitQuotient K A
          (((τ * σ * τ⁻¹ : inertiaGroup K A) : decompositionGroup K A)) x =
        Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv)
          (automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv
              ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
                L ≃ₐ[K] L).toMulEquiv) x)) := by
    ext
    simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]
  rw [hquot]
  exact decompositionGroup_mapEquiv_mem_principalUnitGroup (K := K) A
    (τ : decompositionGroup K A)
    (hσ (Units.mapEquiv
      ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
        L ≃ₐ[K] L).toMulEquiv) x))

def inertiaGroupEquivInAut
    (A : ValuationSubring L) :
    inertiaGroup K A ≃* inertiaGroupInAut K A :=
  (inertiaGroup K A).equivMapOfInjective
    (decompositionGroup K A).subtype
    Subtype.coe_injective

abbrev ramificationGroupInInertiaAut
    (A : ValuationSubring L) :
    Subgroup (inertiaGroupInAut K A) :=
  Subgroup.map (inertiaGroupEquivInAut (K := K) A).toMonoidHom
    (ramificationGroup K A)

@[simp] theorem mem_ramificationGroupInInertiaAut_iff
    (A : ValuationSubring L) (σ : inertiaGroupInAut K A) :
    σ ∈ ramificationGroupInInertiaAut K A ↔
      ∃ τ : ramificationGroup K A,
        inertiaGroupEquivInAut (K := K) A τ = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : inertiaGroup K A), τ.property, rfl⟩

instance ramificationGroupInInertiaAut_normal
    (A : ValuationSubring L) :
    (ramificationGroupInInertiaAut K A).Normal := by
  let e := inertiaGroupEquivInAut (K := K) A
  simpa [ramificationGroupInInertiaAut, e] using
    (Subgroup.Normal.map (ramificationGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

def inertiaGroupQuotientRamificationEquivInertiaAutQuotient
    (A : ValuationSubring L) :
    inertiaGroup K A ⧸ ramificationGroup K A ≃*
      inertiaGroupInAut K A ⧸ ramificationGroupInInertiaAut K A :=
  QuotientGroup.congr
    (ramificationGroup K A)
    (ramificationGroupInInertiaAut K A)
    (inertiaGroupEquivInAut (K := K) A)
    rfl

@[simp] theorem inertiaGroupQuotientRamificationEquivInertiaAutQuotient_mk
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupQuotientRamificationEquivInertiaAutQuotient
        (K := K) A (QuotientGroup.mk' (ramificationGroup K A) σ) =
      QuotientGroup.mk' (ramificationGroupInInertiaAut K A)
        (inertiaGroupEquivInAut (K := K) A σ) :=
  rfl

end ValuationSubring
end HilbertRamification

end
end RamificationTheory
end


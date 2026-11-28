import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1: 2D Ternary Interior Major/Minor Arc Split

This reduction splits the strictly interior 2D discrete ternary Fourier sum over
`(ξ₁, ξ₂) ∈ {1, …, N}²` in `R2.H2.R2.H2.R1.H2.R1.H1.R1.H2` using the diophantine threshold
`Q = ⌊N^(1/8)⌋ + 1` and the 1D major-arc predicate `isMajor` into:
- `H1`: **2D Ternary Major Arcs** (`isMajor ξ₁ ∧ isMajor ξ₂`), where both frequencies lie near
  low-denominator rationals `a / q` with `1 ≤ q ≤ Q`.
- `H2`: **2D Ternary Minor Arcs** (`¬ (isMajor ξ₁ ∧ isMajor ξ₂)`), where at least one of the two
  frequencies lies on the minor arcs.

Inside this file we prove unconditionally:
`main : H1 → H2 → R2.H2.R2.H2.R1.H2.R1.H1.R1.H2` via `Finset.sum_product'` and
`Finset.sum_filter_add_sum_filter_not` together with the triangle inequality (`ε / 2 + ε / 2 = ε`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology Classical

/-- 2D ternary major arcs (`isMajor ξ₁ ∧ isMajor ξ₂`) cancellation for the strictly interior
2D discrete ternary Fourier sum of balanced `W`-tricked von Mangoldt triple correlations. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => isMajor ξ.1 ∧ isMajor ξ.2),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2))‖ < ε

/-- 2D ternary minor arcs (`¬ (isMajor ξ₁ ∧ isMajor ξ₂)`) cancellation for the strictly interior
2D discrete ternary Fourier sum of balanced `W`-tricked von Mangoldt triple correlations. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => ¬ (isMajor ξ.1 ∧ isMajor ξ.2)),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2))‖ < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  set Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  set isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  have hsplit :
      ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) =
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => isMajor ξ.1 ∧ isMajor ξ.2),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2)) +
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => ¬ (isMajor ξ.1 ∧ isMajor ξ.2)),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2)) := by
    rw [← Finset.sum_product' (f := fun ξ₁ ξ₂ => E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)))]
    exact (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1)))
      (fun ξ => isMajor ξ.1 ∧ isMajor ξ.2)
      (fun ξ => E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2)))).symm
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
      E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε
  rw [hsplit, mul_add]
  calc
    ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => isMajor ξ.1 ∧ isMajor ξ.2),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2)) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
            (fun ξ => ¬ (isMajor ξ.1 ∧ isMajor ξ.2)),
          E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2))‖
      ≤ ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
              (fun ξ => isMajor ξ.1 ∧ isMajor ξ.2),
            E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2))‖ +
        ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ ∈ ((Finset.Ico 1 (N + 1)) ×ˢ (Finset.Ico 1 (N + 1))).filter
              (fun ξ => ¬ (isMajor ξ.1 ∧ isMajor ξ.2)),
            E i₁ ξ.1 * E i₂ ξ.2 * starRingEnd ℂ (E i₃ (ξ.1 + ξ.2))‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN1 hN2
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

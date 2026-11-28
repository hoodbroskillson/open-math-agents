import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R2: Direct Major/Minor Arc Split for Binary Nonzero Frequencies

This reduction directly partitions the nonzero frequency set `Finset.Ico 1 (N + 1)` of the
binary Circle Method Parseval correlation sum `R2.H2.R2.H2.R1.H1.R1.H2` into:
- `H1`: Direct binary major-arc frequencies `ξ ∈ Finset.Ico 1 (N + 1)` admitting a rational
  approximation `a / q` with `1 ≤ q ≤ Q`, `0 ≤ a ≤ q`, `Nat.Coprime a q`, and
  `|ξ / (N + 1) - a / q| ≤ Q / (N + 1)`, where `Q = ⌊N^(1/8)⌋ + 1`.
- `H2`: Direct binary minor-arc frequencies (the complement in `Finset.Ico 1 (N + 1)`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R2

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical

/-- Direct binary major-arc cancellation over nonzero frequencies `ξ ∈ Finset.Ico 1 (N + 1)`
lying within `Q / (N + 1)` of a reduced fraction `a / q` with `1 ≤ q ≤ Q`, where
`Q = Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Direct binary minor-arc cancellation over nonzero frequencies `ξ ∈ Finset.Ico 1 (N + 1)`
outside the major arcs of denominator bound `Q = Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  let isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  set f : ℕ → ℂ := fun ξ =>
    (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
    starRingEnd ℂ
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))
  have hsum :
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor, f ξ +
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), f ξ =
      ∑ ξ ∈ Finset.Ico 1 (N + 1), f ξ := by
    convert Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (N + 1)) isMajor f
  have h1' : ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor, f ξ‖ < ε / 2 := by
    convert h1N
  have h2' : ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), f ξ‖ < ε / 2 := by
    convert h2N
  rw [← hsum, mul_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R2

import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1: Type Ia Bombieri-Vinogradov / Singular-Series Tail Split

For each divisor `d <= U` coprime to `W`, on the arithmetic progression
`(n : ZMod W) = r` and `d ∣ (n + m i₁)` (modulus `W * d`), the PNT-in-AP expected value
of `(W.totient / W) * Λ (n + m i₂)` is `d / d.totient`.
Splitting `((W.totient / W) * Λ (n + m i₂) - 1)` as
`((W.totient / W) * Λ (n + m i₂) - d / d.totient) + (d / d.totient - 1)` decomposes
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2` into:
- `H1`: Pure deterministic Moebius-totient singular-series tail (no `Λ`).
- `H2`: Pure zero-mean Bombieri-Vinogradov Type Ia discrepancy.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure deterministic Moebius-totient singular-series tail for the Type Ia divisor sum. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ)| < ε

/-- Pure zero-mean Bombieri-Vinogradov Type Ia discrepancy over moduli `W * d` with
`d ≤ U = ⌊N^(1/4)⌋ + 1` and `Nat.Coprime d W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ) *
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  dsimp only at h1N h2N ⊢
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set A : ℝ := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
      ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
        Real.log ((n + m i₁) / d : ℕ)
  set B : ℝ := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ d ∈ D, (μ d : ℝ) *
      ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
        Real.log ((n + m i₁) / d : ℕ) *
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))
  have hrew :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
            Real.log ((n + m i₁) / d : ℕ) *
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1) = A + B := by
    dsimp only [A, B]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc (μ d : ℝ), ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hrew]
  calc
    |A + B| ≤ |A| + |B| := abs_add_le A B
    _ < ε / 2 + ε / 2 := add_lt_add h1N h2N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

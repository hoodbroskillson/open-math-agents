import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1: Type II Minor-Arc Bilinear Range Split

This reduction splits the divisor variable `a` inside the minor-arc Vaughan Type II bilinear
correlation sum `R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2` at `M = Nat.sqrt (N + m i₁)` into two
disjoint bilinear ranges:
- `H1`: Lower bilinear range (`U < a ≤ M`, `U < (n + m i₁) / a`).
- `H2`: Upper bilinear range (`max U M < a`, `U < (n + m i₁) / a`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Lower bilinear range (`U < a ≤ √(N + m i₁)`) minor-arc cancellation for the Vaughan Type II
correlation sum with cutoff `U = ⌊N^(1/4)⌋ + 1` and major-arc parameter `Q = ⌊N^(1/8)⌋ + 1`. -/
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
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let M := Nat.sqrt (N + m i₁)
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((-((W.totient : ℝ) / (W : ℝ)) *
              (if n + m i₁ ≤ U then 0 else
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ a ≤ M ∧ U < (n + m i₁) / a),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Upper bilinear range (`max U √(N + m i₁) < a`) minor-arc cancellation for the Vaughan Type II
correlation sum with cutoff `U = ⌊N^(1/4)⌋ + 1` and major-arc parameter `Q = ⌊N^(1/8)⌋ + 1`. -/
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
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let M := Nat.sqrt (N + m i₁)
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((-((W.totient : ℝ) / (W : ℝ)) *
              (if n + m i₁ ≤ U then 0 else
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => max U M < a ∧ U < (n + m i₁) / a),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  dsimp only at h1N h2N ⊢
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  set M := Nat.sqrt (N + m i₁)
  set isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
      Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hsplit :
      ∀ n : ℕ,
        (if n + m i₁ ≤ U then 0 else
          ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) =
        (if n + m i₁ ≤ U then 0 else
          ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ a ≤ M ∧ U < (n + m i₁) / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) +
        (if n + m i₁ ≤ U then 0 else
          ∑ a ∈ (n + m i₁).divisors.filter (fun a => max U M < a ∧ U < (n + m i₁) / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) := by
    intro n
    split_ifs with hle
    · simp
    · rw [← Finset.sum_filter_add_sum_filter_not
        ((n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a)) (fun a => a ≤ M)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        rw [Finset.filter_filter]
        refine Finset.filter_congr (fun a _ => ?_)
        tauto
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        rw [Finset.filter_filter]
        refine Finset.filter_congr (fun a _ => ?_)
        simp only [max_lt_iff, not_le]
        tauto
  simp_rw [hsplit, mul_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, add_mul,
    Finset.sum_add_distrib, mul_add]
  refine (norm_add_le _ _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · exact h1N
  · exact h2N

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

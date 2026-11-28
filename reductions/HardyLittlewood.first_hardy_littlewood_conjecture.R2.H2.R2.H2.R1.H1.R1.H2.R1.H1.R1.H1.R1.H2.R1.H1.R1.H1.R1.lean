import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1: Pure Moebius-Totient Singular-Series Tail Split

For every `d >= 1`, the logarithmic identity
`Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1 = (Real.log ((N : ℝ) + 2) - 1) - Real.log (d : ℝ)`
splits the deterministic Moebius-totient singular-series tail
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1` into:
- `H1`: The `log(N + 2) - 1` factored pure reciprocal Moebius-totient tail.
- `H2`: The pure logarithmic Moebius-totient tail.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Vanishing of the `(log(N + 2) - 1)`-factored reciprocal Moebius-totient tail. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / (W : ℝ)) * (Real.log ((N : ℝ) + 2) - 1) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) / (d : ℝ)| < ε

/-- Vanishing of the logarithmic Moebius-totient tail. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * Real.log (d : ℝ) / (d : ℝ)| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 ε hε
  have h1 := hH1 (ε / 2) (by positivity)
  have h2 := hH2 (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  dsimp only at hs1 hs2 ⊢
  set W := 2 * ∏ q ∈ s, (q : ℕ)
  filter_upwards [hs1, hs2] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set A : ℝ := ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((N : ℝ) + 2) - 1) *
    ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) / (d : ℝ)
  set B : ℝ := ((W.totient : ℝ) / (W : ℝ)) *
    ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * Real.log (d : ℝ) / (d : ℝ)
  have hrew :
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * (1 / (d : ℝ)) *
          (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1) = A - B := by
    dsimp only [A, B]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1))
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    rw [Real.log_div hN2 hd0]
    ring
  rw [hrew]
  calc
    |A - B| = |A + (-B)| := by ring_nf
    _ ≤ |A| + |-B| := abs_add_le A (-B)
    _ = |A| + |B| := by rw [abs_neg]
    _ < ε / 2 + ε / 2 := add_lt_add h1N h2N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

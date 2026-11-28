import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1: Type Ia Moebius-Totient Singular-Series Tail Reduction

For each divisor `d <= U` coprime to `W`, the inner logarithmic sum
`∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)), Real.log ((n + m i₁) / d : ℕ)`
has smooth Euler-Maclaurin / AP-count asymptotic
`(N / (W * d)) * (Real.log ((N + 2) / d) - 1)`.
Substituting this asymptotic decomposes `R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1` into:
- `H1`: Pure deterministic Moebius-totient singular-series tail (no `n`-sum).
- `H2`: Elementary Euler-Maclaurin / AP-count remainder.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure deterministic Moebius-totient singular-series tail (no `n`-sum). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * (1 / (d : ℝ)) *
            (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)| < ε

/-- Elementary Euler-Maclaurin / AP-count remainder for the Type Ia divisor sum. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ : Fin (k + 2)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
            ((∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ)) -
              ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
                (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ _ _ ε hε
  have h1 := hH1 (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1, hs2 r hr, eventually_gt_atTop 0] with N h1N h2N hNpos
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  dsimp only at h1N h2N ⊢
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set A : ℝ := ((W.totient : ℝ) / (W : ℝ)) *
    ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * (1 / (d : ℝ)) *
      (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)
  set B : ℝ := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
      ((∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
        Real.log ((n + m i₁) / d : ℕ)) -
        ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
          (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))
  have hrew :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
            Real.log ((n + m i₁) / d : ℕ) = A + B := by
    dsimp only [A, B]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hcoeff :
        ((W.totient : ℝ) / (N : ℝ)) * ((N : ℝ) / ((W * d : ℕ) : ℝ)) =
          ((W.totient : ℝ) / (W : ℝ)) * (1 / (d : ℝ)) := by
      rw [Nat.cast_mul, div_mul_div_cancel₀ hN, div_mul_div_comm, mul_one]
    have h1eq :
        ((W.totient : ℝ) / (W : ℝ)) *
          ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * (1 / (d : ℝ)) *
            (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)) =
        ((W.totient : ℝ) / (N : ℝ)) *
          ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
            (((N : ℝ) / ((W * d : ℕ) : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))) := by
      calc
        ((W.totient : ℝ) / (W : ℝ)) *
            ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) * (1 / (d : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))
          = (((W.totient : ℝ) / (W : ℝ)) * (1 / (d : ℝ))) *
              ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
                (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)) := by ring
        _ = (((W.totient : ℝ) / (N : ℝ)) * ((N : ℝ) / ((W * d : ℕ) : ℝ))) *
              ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
                (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)) := by rw [← hcoeff]
        _ = ((W.totient : ℝ) / (N : ℝ)) *
              ((μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
                (((N : ℝ) / ((W * d : ℕ) : ℝ)) *
                  (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))) := by ring
    rw [h1eq]
    ring
  rw [hrew]
  calc
    |A + B| ≤ |A| + |B| := abs_add_le A B
    _ < ε / 2 + ε / 2 := add_lt_add h1N h2N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

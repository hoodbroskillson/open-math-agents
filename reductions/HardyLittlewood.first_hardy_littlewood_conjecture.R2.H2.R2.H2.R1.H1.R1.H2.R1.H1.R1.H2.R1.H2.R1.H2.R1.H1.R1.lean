import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1: Type Ib Weighted BV Small vs. Large Moduli Split

Partitions the `(b, d)` sum in the Level-10 weighted Bombieri-Vinogradov AP-discrepancy hypothesis
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1` at the polylogarithmic cutoff
`Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2`:
- `H1`: Small moduli `b * d ≤ Q₀` (Siegel-Walfisz regime).
- `H2`: Large moduli `Q₀ < b * d` (Large Sieve / Bombieri-Vinogradov regime).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction

/-- Small-moduli (Siegel-Walfisz regime, `b * d ≤ Q₀`) weighted AP-discrepancy bound over moduli
`W * (b * d)` with `Q₀ = (⌊log(N + 2)⌋ + 1)^2` and `b, d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`. -/
def H1 : Prop :=
  ∀ (W c₂ : ℕ), 0 < W → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let U := Nat.sqrt (Nat.sqrt N) + 1
    let Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2
    ∀ (a_of : ℕ → ℕ → ℕ), (∀ b d, Nat.Coprime (a_of b d) (W * (b * d))) →
      (1 / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ b * d ≤ Q₀),
            Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + c₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + c₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| < ε

/-- Large-moduli (Large Sieve / Bombieri-Vinogradov regime, `Q₀ < b * d`) weighted AP-discrepancy
bound over moduli `W * (b * d)` with `Q₀ = (⌊log(N + 2)⌋ + 1)^2` and `b, d ≤ ⌊N^(1/4)⌋ + 1`
coprime to `W`. -/
def H2 : Prop :=
  ∀ (W c₂ : ℕ), 0 < W → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let U := Nat.sqrt (Nat.sqrt N) + 1
    let Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2
    ∀ (a_of : ℕ → ℕ → ℕ), (∀ b d, Nat.Coprime (a_of b d) (W * (b * d))) →
      (1 / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Q₀ < b * d),
            Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + c₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + c₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 W c₂ hW ε hε
  have h1 := hH1 W c₂ hW (ε / 2) (by linarith)
  have h2 := hH2 W c₂ hW (ε / 2) (by linarith)
  filter_upwards [h1, h2] with N h1N h2N
  dsimp only
  intro a_of ha_cop
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  let f : ℕ → ℕ → ℝ := fun b d =>
    Λ b *
      |(∑ k ∈ (Finset.Ioc 0 (N + c₂)).filter
          (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
        ((N + c₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|
  have hsplit : ∀ b : ℕ,
      ∑ d ∈ D, f b d =
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ b * d ≤ Q₀), f b d) +
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Q₀ < b * d), f b d) := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not D (fun d => b * d ≤ Q₀)]
    congr 1
    · congr 1
      ext d
      simp only [D, Finset.mem_filter]
      tauto
    · congr 1
      ext d
      simp only [D, Finset.mem_filter, not_le]
      tauto
  have hsum_eq :
      (1 / (N : ℝ)) * ∑ b ∈ D, ∑ d ∈ D, f b d =
        (1 / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ b * d ≤ Q₀), f b d +
        (1 / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Q₀ < b * d), f b d := by
    simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  have h1_bound := h1N a_of ha_cop
  have h2_bound := h2N a_of ha_cop
  change (1 / (N : ℝ)) * ∑ b ∈ D, ∑ d ∈ D, f b d < ε
  rw [hsum_eq]
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

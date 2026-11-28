import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1: Bombieri-Vinogradov Small vs. Large Moduli Split

Splits the canonical Bombieri-Vinogradov Theorem (`H1` of the parent reduction) at the
logarithmic threshold `Q₀ = (⌊log(N + 2)⌋ + 1)^(A + 2)` into:
- `H1`: Small moduli (Siegel-Walfisz regime), `1 ≤ q ≤ (⌊log(N + 2)⌋ + 1)^B₀`.
- `H2`: Medium and large moduli (Large Sieve / Vaughan regime),
  `(⌊log(N + 2)⌋ + 1)^(A + 2) < q ≤ √N / (⌊log(N + 2)⌋ + 1)^B`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- Small-moduli Bombieri-Vinogradov bound (Siegel-Walfisz regime): for every `A` and `B₀`,
there exists `C > 0` such that the sum of prime-counting discrepancies
`|ψ(x_q; q, a_q) - x_q / φ(q)|` over `1 ≤ q ≤ (⌊log(N + 2)⌋ + 1)^B₀` is at most
`C * N / (log(N + 2))^A` for all sufficiently large `N`. -/
def H1 : Prop :=
  ∀ A : ℕ, ∀ B₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (x_of a_of : ℕ → ℕ), (∀ q, x_of q ≤ N) → (∀ q, Nat.Coprime (a_of q) q) →
      ∑ q ∈ Finset.Icc 1 ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B₀),
        |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
            Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| ≤
        C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

/-- Medium- and large-moduli Bombieri-Vinogradov bound (Large Sieve / Vaughan regime): for every
`A`, there exist `B` and `C > 0` such that the sum of prime-counting discrepancies
`|ψ(x_q; q, a_q) - x_q / φ(q)|` over `(⌊log(N + 2)⌋ + 1)^(A + 2) < q ≤ √N / (⌊log(N + 2)⌋ + 1)^B`
is at most `C * N / (log(N + 2))^A` for all sufficiently large `N`. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (x_of a_of : ℕ → ℕ), (∀ q, x_of q ≤ N) → (∀ q, Nat.Coprime (a_of q) q) →
      ∑ q ∈ Finset.Icc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 2) + 1)
          (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),
        |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
            Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| ≤
        C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 A
  obtain ⟨C₁, hC₁pos, hSmall⟩ := hH1 A (A + 2)
  obtain ⟨B, C₂, hC₂pos, hLarge⟩ := hH2 A
  refine ⟨B, C₁ + C₂, add_pos hC₁pos hC₂pos, ?_⟩
  filter_upwards [hSmall, hLarge] with N hSmallN hLargeN
  intro x_of a_of hx ha
  set Q₀ : ℕ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 2)
  set Q : ℕ := Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B
  have hsub : Finset.Icc 1 Q ⊆ Finset.Icc 1 Q₀ ∪ Finset.Icc (Q₀ + 1) Q := by
    intro q hq
    simp only [Finset.mem_Icc, Finset.mem_union] at hq ⊢
    by_cases hle : q ≤ Q₀
    · exact Or.inl ⟨hq.1, hle⟩
    · exact Or.inr ⟨by omega, hq.2⟩
  have hdisj : Disjoint (Finset.Icc 1 Q₀) (Finset.Icc (Q₀ + 1) Q) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc] at hq1 hq2
    omega
  have hle_split :
      ∑ q ∈ Finset.Icc 1 Q,
          |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
              Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| ≤
        (∑ q ∈ Finset.Icc 1 Q₀,
            |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
                Λ k) - (x_of q : ℝ) / (q.totient : ℝ)|) +
        (∑ q ∈ Finset.Icc (Q₀ + 1) Q,
            |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
                Λ k) - (x_of q : ℝ) / (q.totient : ℝ)|) := by
    calc
      ∑ q ∈ Finset.Icc 1 Q,
            |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
                Λ k) - (x_of q : ℝ) / (q.totient : ℝ)|
          ≤ ∑ q ∈ Finset.Icc 1 Q₀ ∪ Finset.Icc (Q₀ + 1) Q,
              |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
                  Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ = _ := Finset.sum_union hdisj
  have h1 := hSmallN x_of a_of hx ha
  have h2 := hLargeN x_of a_of hx ha
  have hsum_eq :
      C₁ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A +
        C₂ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A =
      (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by
    ring
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

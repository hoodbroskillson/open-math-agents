import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1: Splitting Large Conductors at `(⌊log(N+2)⌋ + 1)^(A + 12)`

Splits the large-conductor primitive-character Bombieri-Vinogradov sum (`H2` of the parent
reduction) at `Q₁ = (⌊log(N+2)⌋ + 1)^(A + 12)` into:
- `H1`: Intermediate Siegel-Walfisz conductors `r ∈ Ioc ((⌊log(N+2)⌋ + 1)^(A + 2)) ((⌊log(N+2)⌋ + 1)^(A + 12))`.
- `H2`: Large-conductor Vaughan + Large Sieve regime `r ∈ Ioc ((⌊log(N+2)⌋ + 1)^(A + 12)) (⌊√N⌋ / (⌊log(N+2)⌋ + 1)^B)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

/-- Intermediate Siegel-Walfisz conductors `r ∈ Ioc ((⌊log(N+2)⌋ + 1)^(A + 2)) ((⌊log(N+2)⌋ + 1)^(A + 12))`. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∑ r ∈ Finset.Ioc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 2))
        ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 12)),
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) ≤
      C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

/-- Large-conductor Vaughan + Large Sieve regime `r ∈ Ioc ((⌊log(N+2)⌋ + 1)^(A + 12)) (⌊√N⌋ / (⌊log(N+2)⌋ + 1)^B)`. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∑ r ∈ Finset.Ioc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 12))
        (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) ≤
      C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A
  obtain ⟨C₁, hC₁, hev₁⟩ := h1 A
  obtain ⟨B, C₂, hC₂, hev₂⟩ := h2 A
  refine ⟨B, C₁ + C₂, by linarith, ?_⟩
  filter_upwards [hev₁, hev₂] with N hN₁ hN₂
  set a : ℕ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 2)
  set b : ℕ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 12)
  set c : ℕ := Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B
  have hsub : Finset.Ioc a c ⊆ Finset.Ioc a b ∪ Finset.Ioc b c := by
    intro r hr
    rw [Finset.mem_Ioc] at hr
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
    by_cases hrb : r ≤ b
    · exact Or.inl ⟨hr.1, hrb⟩
    · exact Or.inr ⟨by omega, hr.2⟩
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_Ioc] at hr₁ hr₂
    omega
  have hnn : ∀ r ∈ Finset.Ioc a b ∪ Finset.Ioc b c,
      0 ≤ (1 / (r.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) := by
    intro r _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ => ?_)
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) (by simp : (0 : ℕ) ∈ Finset.Icc 0 N))
  calc
    ∑ r ∈ Finset.Ioc a c,
        (1 / (r.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖)
        ≤ ∑ r ∈ Finset.Ioc a b ∪ Finset.Ioc b c,
            (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
                (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hnn r hr)
    _ = (∑ r ∈ Finset.Ioc a b,
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖)) +
        (∑ r ∈ Finset.Ioc b c,
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖)) :=
          Finset.sum_union hdisj
    _ ≤ C₁ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A +
          C₂ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := add_le_add hN₁ hN₂
    _ = (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

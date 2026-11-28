import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1: Primitive-Character Bombieri-Vinogradov Reduction

Reduces the large-moduli Bombieri-Vinogradov bound (`H2` of the parent reduction) to
primitive-character Chebyshev error bounds via Dirichlet character orthogonality,
primitive-conductor reduction, Euler totient supermultiplicativity, and the reciprocal
totient bound `∑_{k ≤ Q} 1 / φ(k) ≤ 3 * (log Q + 1)`:
- `H1`: Small-conductor primitive-character and PNT error bound (Siegel-Walfisz regime).
- `H2`: Large-conductor primitive-character error bound (Vaughan + Large Sieve regime).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

/-- Siegel-Walfisz small-conductor primitive-character and PNT error bound. -/
def H1 : Prop :=
  ∀ A B₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ((Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ k ∈ Finset.Ioc 0 x, Λ k) - (x : ℝ)|) +
      ∑ r ∈ Finset.Icc 1 ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B₀),
        (1 / (r.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
            (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖)) ≤
      C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

/-- Large-conductor primitive-character error bound (Vaughan + Large Sieve regime). -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∑ r ∈ Finset.Ioc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 2))
        (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) ≤
      C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

/- ### Part 1: Dirichlet Character Orthogonality and Prime-Power Discrepancy -/

lemma starRingEnd_apply_eq_apply_inv {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  have hnorm : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
  have hmul_conj : starRingEnd ℂ (χ a) * χ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_inv : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
  calc
    starRingEnd ℂ (χ a) = starRingEnd ℂ (χ a) * 1 := (mul_one _).symm
    _ = starRingEnd ℂ (χ a) * (χ a * χ a⁻¹) := by rw [hmul_inv]
    _ = (starRingEnd ℂ (χ a) * χ a) * χ a⁻¹ := (mul_assoc _ _ _).symm
    _ = 1 * χ a⁻¹ := by rw [hmul_conj]
    _ = χ a⁻¹ := one_mul _

lemma dirichlet_orthogonality_zmod {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} (ha : IsUnit a)
    (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
      if b = a then (q.totient : ℂ) else 0 := by
  have : NeZero q := ⟨by omega⟩
  have h :
      ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [starRingEnd_apply_eq_apply_inv χ ha]
  rw [h, DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha b]
  simp only [eq_comm]

lemma dirichlet_orthogonality_nat {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} (ha : IsUnit a) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ n =
      if (n : ZMod q) = a then (q.totient : ℂ) else 0 :=
  dirichlet_orthogonality_zmod hq ha (n : ZMod q)

lemma psi_ap_decomp {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} (ha : IsUnit a) (x : ℕ) :
    (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ)) =
      (1 / (q.totient : ℂ)) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
        (1 / (q.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
  have : NeZero q := ⟨by omega⟩
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have htot_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
  have hmul :
      (q.totient : ℂ) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ)) =
        ∑ χ : DirichletCharacter ℂ q,
          starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
    calc
      (q.totient : ℂ) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ))
          = ∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a),
              (Λ n : ℂ) * (q.totient : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => mul_comm _ _
      _ = ∑ n ∈ Finset.Ioc 0 x,
            if (n : ZMod q) = a then (Λ n : ℂ) * (q.totient : ℂ) else 0 := by
            rw [Finset.sum_filter]
      _ = ∑ n ∈ Finset.Ioc 0 x,
            (Λ n : ℂ) * (if (n : ZMod q) = a then (q.totient : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      _ = ∑ n ∈ Finset.Ioc 0 x,
            (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [dirichlet_orthogonality_nat hq ha n]
      _ = ∑ n ∈ Finset.Ioc 0 x,
            ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * ((Λ n : ℂ) * χ n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => by ring
      _ = ∑ χ : DirichletCharacter ℂ q,
            ∑ n ∈ Finset.Ioc 0 x, starRingEnd ℂ (χ a) * ((Λ n : ℂ) * χ n) :=
            Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ q,
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
            refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q,
          starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)) =
        starRingEnd ℂ ((1 : DirichletCharacter ℂ q) a) *
            (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
    have hfilt :
        Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) =
          Finset.univ.erase (1 : DirichletCharacter ℂ q) := by
      ext χ
      simp [Finset.mem_erase]
    rw [hfilt]
    exact (Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q =>
        starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n))
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm
  have hprinc :
      starRingEnd ℂ ((1 : DirichletCharacter ℂ q) a) *
          (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n) =
        ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ) := by
    rw [MulChar.one_apply ha, map_one, one_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcop : Nat.Coprime n q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      rw [if_pos hcop, MulChar.one_apply hu, mul_one]
    · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      rw [if_neg hcop, MulChar.map_nonunit _ hnu, mul_zero]
  have htot :
      (q.totient : ℂ) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ)) =
        (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
    rw [hmul, hsplit, hprinc]
  have hcalc :
      (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ)) =
        (1 / (q.totient : ℂ)) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
        (1 / (q.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
    calc
      (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ))
          = (1 / (q.totient : ℂ)) *
              ((q.totient : ℂ) *
                (∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), (Λ n : ℂ))) := by
            field_simp [htot_ne]
      _ = (1 / (q.totient : ℂ)) *
            ((∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
                starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)) := by
            rw [htot]
      _ = (1 / (q.totient : ℂ)) *
            (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
          (1 / (q.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
            rw [mul_add]
  rw [hcalc]
  congr 2
  exact Finset.sum_congr (by ext χ; simp) fun _ _ => rfl

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion :
        ∑ x ∈ t i ∪ s.biUnion t, f x ≤ (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

lemma psi_not_coprime_norm_le {q : ℕ} (hq : 1 ≤ q) (x : ℕ) :
    ‖(∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ))‖ ≤
      (q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2) := by
  have hcast :
      (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) =
        ((∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg)]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Finset.Ioc_eq_empty_of_le (le_refl 0), Finset.filter_empty, Finset.sum_empty,
      Nat.cast_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  let S := (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q ∧ Λ n ≠ 0)
  have hS_eq :
      (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n) =
        ∑ n ∈ S, Λ n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnS
      simp only [S, Finset.mem_filter, not_and, not_not] at hn hnS
      exact hnS hn.1 hn.2
  rw [hS_eq]
  have hsub :
      S ⊆ q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨⟨_, hnx⟩, hncop, hΛne⟩
    have hpp : IsPrimePow n := by
      by_contra hnot
      exact hΛne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
    have hp : Nat.Prime p := hp_prime.nat_prime
    have hp_dvd : p ∣ q := by
      by_contra hndvd
      have hcop_pq : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_pq.pow_left k)
    refine Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt hnx
  calc
    ∑ n ∈ S, Λ n
        ≤ ∑ n ∈ q.primeFactors.biUnion
            (fun p => (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k)), Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors,
          ∑ n ∈ (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k), Λ n :=
          sum_biUnion_le_of_nonneg _ _ _ fun _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, Real.log ((x : ℝ) + 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
          have hinj : Set.InjOn (fun k : ℕ => p ^ k) (Finset.Icc 1 (Nat.log p x)) :=
            fun k₁ _ k₂ _ h => Nat.pow_right_injective hp_prime.two_le h
          rw [Finset.sum_image hinj]
          have hterm :
              ∑ k ∈ Finset.Icc 1 (Nat.log p x), Λ (p ^ k) =
                (Nat.log p x : ℝ) * Real.log p := by
            calc
              ∑ k ∈ Finset.Icc 1 (Nat.log p x), Λ (p ^ k)
                  = ∑ _k ∈ Finset.Icc 1 (Nat.log p x), Real.log p := by
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hk0 : k ≠ 0 := by
                      have := (Finset.mem_Icc.mp hk).1
                      omega
                    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
                      ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
              _ = ((Finset.Icc 1 (Nat.log p x)).card : ℝ) * Real.log p := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = (Nat.log p x : ℝ) * Real.log p := by
                    rw [Nat.card_Icc]
                    simp
          rw [hterm, ← Real.log_pow]
          have hpow_le : (p : ℝ) ^ Nat.log p x ≤ (x : ℝ) + 2 := by
            have h1 : p ^ Nat.log p x ≤ x := Nat.pow_log_le_self p hx0
            have h2 : ((p ^ Nat.log p x : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h1
            push_cast at h2
            linarith
          have hpow_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p x :=
            pow_pos (Nat.cast_pos.mpr hp_prime.pos) _
          exact Real.log_le_log hpow_pos hpow_le
    _ = (q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma psi_ap_sub_div_totient_le {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} (ha : IsUnit a) (x : ℕ) :
    |(∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), Λ n) -
        (x : ℝ) / (q.totient : ℝ)| ≤
      (1 / (q.totient : ℝ)) * |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)| +
        ((q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2)) / (q.totient : ℝ) +
        (1 / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖ := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hcop_split :
      (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) =
        (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) -
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 x)
      (fun n => Nat.Coprime n q) (fun n => (Λ n : ℂ))
    exact eq_sub_of_add_eq h
  have hdecomp :
      (((∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), Λ n) -
          (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
        (1 / (q.totient : ℂ)) * ((∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ)) -
          (1 / (q.totient : ℂ)) *
            (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) +
          (1 / (q.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) := by
    push_cast
    rw [psi_ap_decomp hq ha x, hcop_split]
    ring
  have hnorm_lhs :
      |(∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), Λ n) -
          (x : ℝ) / (q.totient : ℝ)| =
        ‖(((∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod q) = a), Λ n) -
          (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hdecomp]
  have hinv_norm : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_natCast, one_div]
  have hterm1 :
      ‖(1 / (q.totient : ℂ)) * ((∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ))‖ =
        (1 / (q.totient : ℝ)) * |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)| := by
    rw [norm_mul, hinv_norm]
    congr 1
    have hcast :
        (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ) =
          (((∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hterm2 :
      ‖(1 / (q.totient : ℂ)) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ))‖ ≤
        ((q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2)) / (q.totient : ℝ) := by
    rw [norm_mul, hinv_norm, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (psi_not_coprime_norm_le hq x) htot_pos.le
  have hterm3 :
      ‖(1 / (q.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖ ≤
        (1 / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖ := by
    rw [norm_mul, hinv_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖
          ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖ :=
            norm_sum_le _ _
      _ = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖ := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [norm_mul, Complex.norm_conj, ← ha.unit_spec, χ.unit_norm_eq_one ha.unit, one_mul]
  calc
    ‖(1 / (q.totient : ℂ)) * ((∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ)) -
        (1 / (q.totient : ℂ)) *
          (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) +
        (1 / (q.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖
        ≤ ‖(1 / (q.totient : ℂ)) * ((∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ)) -
            (1 / (q.totient : ℂ)) *
              (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ))‖ +
          ‖(1 / (q.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖ :=
          norm_add_le _ _
    _ ≤ (‖(1 / (q.totient : ℂ)) * ((∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ)) - (x : ℂ))‖ +
          ‖(1 / (q.totient : ℂ)) *
            (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ))‖) +
          ‖(1 / (q.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              starRingEnd ℂ (χ a) * (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n)‖ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (1 / (q.totient : ℝ)) * |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)| +
          ((q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2)) / (q.totient : ℝ) +
          (1 / (q.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖ := by
          linarith

/- ### Part 2: Elementary Harmonic and Totient Reciprocal Bounds -/

lemma harmonic_sum_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ m ∈ Finset.Icc 1 Q, (1 / (m : ℝ)) ≤ Real.log (Q : ℝ) + 1 := by
  induction Q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [ne_of_gt hk1_pos]
          ring
        linarith
      linarith

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext p
  rw [Nat.mem_primeFactors]
  have hne : ∏ q ∈ S, q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact (hS q hq).ne_zero
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hqS, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hpq
    rwa [heq]
  · intro hpS
    exact ⟨hS p hpS, Finset.dvd_prod_of_mem _ hpS, hne⟩

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqs, hpq⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hqs)).mp hpq
      exact hp (heq ▸ hqs)
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime, ih hs_prime]

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqs, hpq⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hqs)).mp hpq
      exact hp (heq ▸ hqs)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

lemma inv_totient_le_sum_squarefree_divisors {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k.totient : ℝ)) ≤
      (1 / (k : ℝ)) * ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot_pos : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have htot_prod : (k.totient : ℝ) =
      (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors k
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    simpa [Rat.cast_prod] using hr
  have hratio : (k : ℝ) / (k.totient : ℝ) =
      ∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have hprod_eq : (∏ p ∈ k.primeFactors, (1 - ((p : ℝ))⁻¹)) *
        (∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro p hp
      have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
      ring
    rw [div_eq_iff (ne_of_gt htot_pos), htot_prod]
    calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ = (k : ℝ) * ((∏ p ∈ k.primeFactors, (1 - ((p : ℝ))⁻¹)) *
            (∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1)))) := by rw [hprod_eq]
      _ = (∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1))) *
            ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 - ((p : ℝ))⁻¹)) := by ring
  have hexpand : ∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1)) =
      ∑ S ∈ k.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
  have hle_div :
      ∑ S ∈ k.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) ≤
        ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) := by
    let φ : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
    have hφ_inj : Set.InjOn φ (k.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      dsimp only [φ] at heq
      have hS₁p : ∀ p ∈ S₁, Nat.Prime p := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hS₁ hp)).1
      have hS₂p : ∀ p ∈ S₂, Nat.Prime p := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hS₂ hp)).1
      rw [← primeFactors_prod_primes hS₁p, ← primeFactors_prod_primes hS₂p, heq]
    have hφ_sub : k.primeFactors.powerset.image φ ⊆ k.divisors.filter Squarefree := by
      intro d hd
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      have hSsub : S ⊆ k.primeFactors := Finset.mem_powerset.mp hS
      have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hSsub hp)).1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hk0⟩, squarefree_prod_primes hSp⟩
      exact (Finset.prod_dvd_prod_of_subset S k.primeFactors id hSsub).trans
        (Nat.prod_primeFactors_dvd k)
    have hterm : ∀ S ∈ k.primeFactors.powerset,
        ∏ p ∈ S, (1 / ((p : ℝ) - 1)) = 1 / ((φ S).totient : ℝ) := by
      intro S hS
      have hSsub : S ⊆ k.primeFactors := Finset.mem_powerset.mp hS
      have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hSsub hp)).1
      rw [show (φ S).totient = ∏ p ∈ S, (p - 1) from totient_prod_primes hSp]
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p hp
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one, one_div]
    calc ∑ S ∈ k.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1))
        = ∑ S ∈ k.primeFactors.powerset, (1 / ((φ S).totient : ℝ)) :=
          Finset.sum_congr rfl hterm
      _ = ∑ d ∈ k.primeFactors.powerset.image φ, (1 / (d.totient : ℝ)) :=
          (Finset.sum_image (f := fun d => 1 / (d.totient : ℝ))
            (fun S₁ hS₁ S₂ hS₂ heq => hφ_inj hS₁ hS₂ heq)).symm
      _ ≤ ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by positivity)
  have hle_ratio : (k : ℝ) / (k.totient : ℝ) ≤
      ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) := by
    rw [hratio, hexpand]
    exact hle_div
  have hid : (1 / (k.totient : ℝ)) = (1 / (k : ℝ)) * ((k : ℝ) / (k.totient : ℝ)) := by
    field_simp [ne_of_gt hk_pos]
  rw [hid]
  exact mul_le_mul_of_nonneg_left hle_ratio (by positivity)

lemma telescoping_inv_mul_sub_one_eq {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ n ∈ Finset.Icc 2 Q, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (Q : ℝ) := by
  induction Q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, hih]
      push_cast
      ring

lemma sum_inv_mul_totient_squarefree_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (1 / ((d : ℝ) * (d.totient : ℝ))) ≤ 3 := by
  let P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 1))
  have hinj : Set.InjOn Nat.primeFactors (((Finset.Icc 1 Q).filter Squarefree : Finset ℕ) : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hsq₁ : Squarefree d₁ := (Finset.mem_filter.mp hd₁).2
    have hsq₂ : Squarefree d₂ := (Finset.mem_filter.mp hd₂).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq₁, ← Nat.prod_primeFactors_of_squarefree hsq₂, heq]
  have hsub : ((Finset.Icc 1 Q).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := by
    intro S hS
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_powerset]
    intro p hp
    have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_le : p ≤ d := Nat.le_of_dvd (by omega) hp_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, le_trans hp_le hd.1.2⟩, hp_prime⟩
  have hterm : ∀ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      (1 / ((d : ℝ) * (d.totient : ℝ))) = ∏ p ∈ d.primeFactors, f p := by
    intro d hd
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hdp : ∀ p ∈ d.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    have htot_eq : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
      conv_lhs => rw [hd_eq]
      exact totient_prod_primes hdp
    rw [htot_eq]
    nth_rw 1 [hd_eq]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hp1 : 1 ≤ p := (hdp p hp).one_le
    simp only [f, one_div, Nat.cast_sub hp1, Nat.cast_one]
  have hP_sub : P ⊆ Finset.Icc 2 Q := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1.2⟩
  have hsum_f : ∑ p ∈ P, f p ≤ 1 := by
    have hrewrite : ∀ n ∈ Finset.Icc 2 Q, f n = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      simp only [f]
      field_simp [hn0, hn1]
      ring
    calc ∑ p ∈ P, f p
        ≤ ∑ n ∈ Finset.Icc 2 Q, f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun n hn _ => by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            simp only [f]; positivity)
      _ = ∑ n ∈ Finset.Icc 2 Q, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_congr rfl hrewrite
      _ = 1 - 1 / (Q : ℝ) := telescoping_inv_mul_sub_one_eq hQ
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
          linarith
  have hexp3 : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_one_lt_d9]
  calc ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (1 / ((d : ℝ) * (d.totient : ℝ)))
      = ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, f p :=
        Finset.sum_congr rfl hterm
    _ = ∑ S ∈ ((Finset.Icc 1 Q).filter Squarefree).image Nat.primeFactors, ∏ p ∈ S, f p :=
        (Finset.sum_image (f := fun S => ∏ p ∈ S, f p)
          (fun d₁ hd₁ d₂ hd₂ heq => hinj hd₁ hd₂ heq)).symm
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S hS _ => by
          apply Finset.prod_nonneg; intro p hp
          have hp_prime : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          simp only [f]; positivity)
    _ = ∏ p ∈ P, (1 + f p) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (f p) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          simp only [f]; positivity
        · intro p _
          rw [add_comm]
          exact Real.add_one_le_exp (f p)
    _ = Real.exp (∑ p ∈ P, f p) := (Real.exp_sum P f).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum_f
    _ ≤ 3 := hexp3

lemma sum_inv_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ k ∈ Finset.Icc 1 Q, (1 / (k.totient : ℝ)) ≤ 3 * (Real.log (Q : ℝ) + 1) := by
  have hswap :
      ∑ k ∈ Finset.Icc 1 Q,
          (1 / (k : ℝ)) * ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
          (1 / ((d : ℝ) * (d.totient : ℝ))) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 / (m : ℝ)) := by
    have hlhs :
        ∑ k ∈ Finset.Icc 1 Q,
            (1 / (k : ℝ)) * ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) =
          ∑ p ∈ (Finset.Icc 1 Q).sigma (fun k => k.divisors.filter Squarefree),
            (1 / (p.1 : ℝ)) * (1 / (p.2.totient : ℝ)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
    have hrhs :
        ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            (1 / ((d : ℝ) * (d.totient : ℝ))) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 / (m : ℝ)) =
          ∑ p ∈ ((Finset.Icc 1 Q).filter Squarefree).sigma (fun d => Finset.Icc 1 (Q / d)),
            (1 / ((p.1 : ℝ) * (p.1.totient : ℝ))) * (1 / (p.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkQ⟩, ⟨hdvd, hk0⟩, hsq⟩ := hp
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le_k : d ≤ k := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨⟨hd_pos, le_trans hd_le_k hkQ⟩, hsq⟩,
        ⟨Nat.div_pos hd_le_k hd_pos, Nat.div_le_div_right hkQ⟩⟩
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      have hd_eq : d₁ = d₂ := congrArg Sigma.fst heq
      have hm_eq : k₁ / d₁ = k₂ / d₂ := by
        simpa [hd_eq] using congrArg Sigma.snd heq
      have hk_eq : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hm_eq, hd_eq]
      subst hk_eq; subst hd_eq; rfl
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨⟨hd1, hdQ⟩, hsq⟩, ⟨hm1, hmQ⟩⟩ := hp
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · have hdm_le : d * m ≤ Q := le_trans (Nat.mul_le_mul_left d hmQ) (Nat.mul_div_le Q d)
        have hdm1 : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
        exact ⟨⟨hdm1, hdm_le⟩, ⟨dvd_mul_right d m, Nat.ne_of_gt hdm1⟩, hsq⟩
      · simp only [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      have hkd : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) := by
        have hnat : d * (k / d) = k := Nat.mul_div_cancel' hp.2.1.1
        have hreal : ((d * (k / d) : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hnat
        push_cast at hreal; exact hreal.symm
      rw [hkd]; ring
  have hlog_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
    linarith
  calc ∑ k ∈ Finset.Icc 1 Q, (1 / (k.totient : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 Q,
          (1 / (k : ℝ)) * ∑ d ∈ k.divisors.filter Squarefree, (1 / (d.totient : ℝ)) :=
        Finset.sum_le_sum fun k hk => inv_totient_le_sum_squarefree_divisors (Finset.mem_Icc.mp hk).1
    _ = ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
          (1 / ((d : ℝ) * (d.totient : ℝ))) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 / (m : ℝ)) := hswap
    _ ≤ ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
          (1 / ((d : ℝ) * (d.totient : ℝ))) * (Real.log (Q : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro d _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : Finset.Icc 1 (Q / d) ⊆ Finset.Icc 1 Q := by
          intro m hm
          simp only [Finset.mem_Icc] at hm ⊢
          exact ⟨hm.1, le_trans hm.2 (Nat.div_le_self Q d)⟩
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          (harmonic_sum_le hQ)
    _ = (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (1 / ((d : ℝ) * (d.totient : ℝ)))) *
          (Real.log (Q : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ 3 * (Real.log (Q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (sum_inv_mul_totient_squarefree_le hQ) hlog_nn

/- ### Part 3: Primitive-Conductor Reduction of `ψ(x, χ)` and Uniform-in-`x` BV Bound -/

lemma psi_sub_primitive_norm_le {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ‖(∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) -
      (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ.primitiveCharacter n)‖ ≤
      (q.primeFactors.card : ℝ) * Real.log ((x : ℝ) + 2) := by
  have hsub_eq :
      (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n) -
        (∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ.primitiveCharacter n) =
        ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q),
          (Λ n : ℂ) * (χ n - χ.primitiveCharacter n) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    by_cases hcop : Nat.Coprime n q
    · rw [if_neg (not_not.mpr hcop)]
      have hiscop : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hprim := χ.primitiveCharacter_apply_of_isCoprime hiscop
      have hcast : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
        simpa using hprim
      rw [hcast, sub_self]
    · rw [if_pos hcop, mul_sub]
  rw [hsub_eq]
  have hnorm_sum :
      ‖∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q),
          (Λ n : ℂ) * (χ n - χ.primitiveCharacter n)‖ ≤
        ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n := by
    calc ‖∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q),
            (Λ n : ℂ) * (χ n - χ.primitiveCharacter n)‖
        ≤ ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q),
            ‖(Λ n : ℂ) * (χ n - χ.primitiveCharacter n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n := by
          apply Finset.sum_le_sum; intro n hn
          have hncop : ¬ Nat.Coprime n q := (Finset.mem_filter.mp hn).2
          have hnu : ¬ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).not.mpr hncop
          have hχ0 : χ (n : ZMod q) = 0 := MulChar.map_nonunit χ hnu
          rw [hχ0, zero_sub, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hle1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 :=
            χ.primitiveCharacter.norm_le_one _
          calc Λ n * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖
              ≤ Λ n * 1 := mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ n := mul_one _
  have hcast_eq :
      ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n =
        ‖∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)‖ := by
    have hcast :
        (∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) =
          ((∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ Nat.Coprime n q), Λ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
  rw [hcast_eq] at hnorm_sum
  exact le_trans hnorm_sum (psi_not_coprime_norm_le hq x)

lemma card_dirichletCharacter_eq_totient {q : ℕ} (hq : 1 ≤ q) :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have horth := dirichlet_orthogonality_zmod hq isUnit_one (1 : ZMod q)
  simp only [↓reduceIte, map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at horth
  exact_mod_cast horth

lemma primeFactors_card_le_log2 {q : ℕ} (hq : 1 ≤ q) :
    q.primeFactors.card ≤ Nat.log 2 q := by
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  exact Nat.le_log_of_pow_le (by norm_num) hpow

lemma eq_of_sigma_primitiveCharacter_eq {q : ℕ} {χ₁ χ₂ : DirichletCharacter ℂ q}
    (h : (⟨χ₁.conductor, χ₁.primitiveCharacter⟩ : Σ r, DirichletCharacter ℂ r) =
         ⟨χ₂.conductor, χ₂.primitiveCharacter⟩) : χ₁ = χ₂ := by
  have hG : ∀ (p₁ p₂ : Σ r, DirichletCharacter ℂ r) (hp₁ : p₁.1 ∣ q) (hp₂ : p₂.1 ∣ q),
      p₁ = p₂ → DirichletCharacter.changeLevel hp₁ p₁.2 = DirichletCharacter.changeLevel hp₂ p₂.2 := by
    rintro p _ hp₁ hp₂ rfl; rfl
  rw [← χ₁.changeLevel_primitiveCharacter, ← χ₂.changeLevel_primitiveCharacter]
  exact hG _ _ _ _ h

lemma sigma_primitiveCharacter_changeLevel {q r : ℕ} [NeZero q] (hr : r ∣ q)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ.IsPrimitive) :
    (⟨(DirichletCharacter.changeLevel hr ψ).conductor,
      (DirichletCharacter.changeLevel hr ψ).primitiveCharacter⟩ :
      Σ d, DirichletCharacter ℂ d) = ⟨r, ψ⟩ := by
  set χ := DirichletCharacter.changeLevel hr ψ
  have hcond : χ.conductor = r := by
    rw [DirichletCharacter.conductor_changeLevel ψ hr, hψ]
  have hcl : ∀ (d : ℕ) (hd : d ∣ q) (φ : DirichletCharacter ℂ d) (heq : d = r),
      DirichletCharacter.changeLevel hd φ = χ →
        (⟨d, φ⟩ : Σ k, DirichletCharacter ℂ k) = ⟨r, ψ⟩ := by
    rintro _ hd φ rfl hcl_eq
    congr 1
    exact DirichletCharacter.changeLevel_injective hr hcl_eq
  exact hcl χ.conductor χ.conductor_dvd_level χ.primitiveCharacter hcond
    χ.changeLevel_primitiveCharacter

lemma sum_nonprincipal_primitive_eq {q : ℕ} (hq : 1 ≤ q)
    (F : ∀ r, DirichletCharacter ℂ r → ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        F χ.conductor χ.primitiveCharacter =
      ∑ r ∈ q.divisors,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          F r ψ := by
  have : NeZero q := ⟨by omega⟩
  rw [← Finset.sum_sigma (f := fun p : Σ r, DirichletCharacter ℂ r => F p.1 p.2)]
  refine Finset.sum_bij (fun χ _ => ⟨χ.conductor, χ.primitiveCharacter⟩) ?_ ?_ ?_ ?_
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hχne : χ ≠ 1 := hχ
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨χ.conductor_dvd_level, by omega⟩, χ.primitiveCharacter_isPrimitive, ?_⟩
    intro hprim1
    apply hχne
    rw [← χ.changeLevel_primitiveCharacter, hprim1, DirichletCharacter.changeLevel_one]
  · intro χ₁ _ χ₂ _ heq
    exact eq_of_sigma_primitiveCharacter_eq heq
  · rintro ⟨r, ψ⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hr_dvd, _⟩, hψ_prim, hψ_ne⟩ := hp
    refine ⟨DirichletCharacter.changeLevel hr_dvd ψ, ?_,
      sigma_primitiveCharacter_changeLevel hr_dvd hψ_prim⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [ne_eq, DirichletCharacter.changeLevel_eq_one_iff hr_dvd]
  · intro χ _; rfl

lemma totient_mul_ge (r k : ℕ) : r.totient * k.totient ≤ (r * k).totient := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hcast : ((r.totient * k.totient : ℕ) : ℝ) ≤ (((r * k).totient : ℕ) : ℝ) := by
    have hprod : ∀ n : ℕ, (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      intro n
      have hq := Nat.totient_eq_mul_prod_factors n
      have hr := congrArg (Rat.cast (K := ℝ)) hq
      simpa [Rat.cast_prod] using hr
    push_cast
    rw [hprod r, hprod k, hprod (r * k), Nat.cast_mul, Nat.primeFactors_mul hr0 hk0]
    have hunion := Finset.prod_union_inter (s₁ := r.primeFactors) (s₂ := k.primeFactors)
      (f := fun p : ℕ => (1 : ℝ) - ((p : ℝ))⁻¹)
    have hfactor : ∀ p ∈ r.primeFactors ∩ k.primeFactors,
        0 ≤ (1 : ℝ) - ((p : ℝ))⁻¹ ∧ (1 : ℝ) - ((p : ℝ))⁻¹ ≤ 1 := by
      intro p hp
      have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hinv_le : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      have hinv_nn : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := by positivity
      exact ⟨by linarith, by linarith⟩
    have hinter_le : ∏ p ∈ r.primeFactors ∩ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹) ≤ 1 :=
      Finset.prod_le_one (fun p hp => (hfactor p hp).1) (fun p hp => (hfactor p hp).2)
    have hunion_nn : 0 ≤ ∏ p ∈ r.primeFactors ∪ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹) := by
      apply Finset.prod_nonneg; intro p hp
      have hp_prime : Nat.Prime p := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact (Nat.mem_primeFactors.mp h1).1
        · exact (Nat.mem_primeFactors.mp h2).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      have hinv_le : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    calc (r : ℝ) * (∏ p ∈ r.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹)) *
            ((k : ℝ) * (∏ p ∈ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹)))
        = (r : ℝ) * (k : ℝ) *
            ((∏ p ∈ r.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹)) *
              (∏ p ∈ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹))) := by ring
      _ = (r : ℝ) * (k : ℝ) *
            ((∏ p ∈ r.primeFactors ∪ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹)) *
              (∏ p ∈ r.primeFactors ∩ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹))) := by
          rw [← hunion]
      _ ≤ (r : ℝ) * (k : ℝ) *
            ((∏ p ∈ r.primeFactors ∪ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹)) * 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinter_le hunion_nn
      _ = (r : ℝ) * (k : ℝ) * ∏ p ∈ r.primeFactors ∪ k.primeFactors, ((1 : ℝ) - ((p : ℝ))⁻¹) := by ring
  exact_mod_cast hcast

lemma bv_large_moduli_from_primitive_psi_sup {Q₀ Q R₀ N : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q) (hR₀ : 1 ≤ R₀)
    (x_of a_of : ℕ → ℕ) (hx : ∀ q, x_of q ≤ N)
    (ha : ∀ q ∈ Finset.Icc Q₀ Q, Nat.Coprime (a_of q) q) :
    ∑ q ∈ Finset.Icc Q₀ Q,
        |(∑ n ∈ (Finset.Ioc 0 (x_of q)).filter (fun n : ℕ => (n : ZMod q) = (a_of q : ZMod q)), Λ n) -
          (x_of q : ℝ) / (q.totient : ℝ)| ≤
      3 * (Real.log (Q : ℝ) + 1) *
        (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) +
      (Q : ℝ) * (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) +
      3 * (Real.log (Q : ℝ) + 1) *
        ((∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)) +
         (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖))) := by
  have hQ1 : 1 ≤ Q := le_trans hQ₀ hQ
  set E_pnt : ℝ := (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|)
  have hE_pnt_nn : 0 ≤ E_pnt := by
    have h0 : |(∑ n ∈ Finset.Ioc 0 0, Λ n) - ((0 : ℕ) : ℝ)| ≤ E_pnt :=
      Finset.le_sup' (f := fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) (by simp : 0 ∈ Finset.Icc 0 N)
    exact le_trans (abs_nonneg _) h0
  set ψ_sup : ∀ r, DirichletCharacter ℂ r → ℝ := fun r χ =>
    (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)
  have hψ_sup_nn : ∀ r χ, 0 ≤ ψ_sup r χ := fun r χ => by
    have h0 : ‖∑ n ∈ Finset.Ioc 0 0, (Λ n : ℂ) * χ n‖ ≤ ψ_sup r χ :=
      Finset.le_sup' (f := fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖) (by simp : 0 ∈ Finset.Icc 0 N)
    exact le_trans (norm_nonneg _) h0
  set S_prim : ℕ → ℝ := fun r =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
      ψ_sup r χ
  have hS_prim_nn : ∀ r, 0 ≤ S_prim r := fun r =>
    Finset.sum_nonneg fun χ _ => hψ_sup_nn r χ
  have hper_q : ∀ q ∈ Finset.Icc Q₀ Q,
      |(∑ n ∈ (Finset.Ioc 0 (x_of q)).filter (fun n : ℕ => (n : ZMod q) = (a_of q : ZMod q)), Λ n) -
          (x_of q : ℝ) / (q.totient : ℝ)| ≤
        (1 / (q.totient : ℝ)) * E_pnt +
          (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) +
          (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hQ₀ (Finset.mem_Icc.mp hq).1
    have hu : IsUnit (a_of q : ZMod q) := (ZMod.isUnit_iff_coprime (a_of q) q).mpr (ha q hq)
    have hbase := psi_ap_sub_div_totient_le hq1 hu (x_of q)
    have hxq_mem : x_of q ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx q⟩
    have hlog_le : Real.log ((x_of q : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (hx q) 2)
    have hpnt_le : |(∑ n ∈ Finset.Ioc 0 (x_of q), Λ n) - (x_of q : ℝ)| ≤ E_pnt :=
      Finset.le_sup' (f := fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) hxq_mem
    have hchar_bound :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ n‖ ≤
          (∑ r ∈ q.divisors, S_prim r) +
            ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
              ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
      calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ n‖
          ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              (ψ_sup χ.conductor χ.primitiveCharacter +
                (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
            apply Finset.sum_le_sum; intro χ _
            have hdiff := psi_sub_primitive_norm_le hq1 χ (x_of q)
            have htri :
                ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ n‖ ≤
                  ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ.primitiveCharacter n‖ +
                  ‖(∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ n) -
                    (∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ.primitiveCharacter n)‖ :=
              norm_le_norm_add_norm_sub' _ _
            have hsup : ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ.primitiveCharacter n‖ ≤
                ψ_sup χ.conductor χ.primitiveCharacter :=
              Finset.le_sup' (f := fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ.primitiveCharacter n‖)
                hxq_mem
            have hlog_mul : (q.primeFactors.card : ℝ) * Real.log ((x_of q : ℝ) + 2) ≤
                (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
            linarith
        _ = (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ψ_sup χ.conductor χ.primitiveCharacter) +
            ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
              ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ r ∈ q.divisors, S_prim r) +
            ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
              ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
            rw [sum_nonprincipal_primitive_eq hq1 ψ_sup]
    have hcard :
        1 + ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) =
          (q.totient : ℝ) := by
      have hfilt :
          Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) =
            Finset.univ.erase (1 : DirichletCharacter ℂ q) := by
        ext χ; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        card_dirichletCharacter_eq_totient hq1]
      have htot1 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
      rw [Nat.cast_sub htot1, Nat.cast_one]
      ring
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have htot_ne : (q.totient : ℝ) ≠ 0 := ne_of_gt htot_pos
    have hdisc_combine :
        ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) / (q.totient : ℝ) +
          (1 / (q.totient : ℝ)) *
            (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
              ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2))) =
          (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) := by
      have h1 :
          ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) / (q.totient : ℝ) +
            (1 / (q.totient : ℝ)) *
              (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
                ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2))) =
            ((1 + ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ)) /
              (q.totient : ℝ)) * ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
        field_simp [htot_ne]
      rw [h1, hcard, div_self htot_ne, one_mul]
    have hmul_pnt :
        (1 / (q.totient : ℝ)) * |(∑ n ∈ Finset.Ioc 0 (x_of q), Λ n) - (x_of q : ℝ)| ≤
          (1 / (q.totient : ℝ)) * E_pnt :=
      mul_le_mul_of_nonneg_left hpnt_le (by positivity)
    have hmul_disc :
        ((q.primeFactors.card : ℝ) * Real.log ((x_of q : ℝ) + 2)) / (q.totient : ℝ) ≤
          ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)) htot_pos.le
    have hmul_char :
        (1 / (q.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖∑ n ∈ Finset.Ioc 0 (x_of q), (Λ n : ℂ) * χ n‖ ≤
          (1 / (q.totient : ℝ)) * (∑ r ∈ q.divisors, S_prim r) +
            (1 / (q.totient : ℝ)) *
              (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
                ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2))) := by
      have h := mul_le_mul_of_nonneg_left hchar_bound (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
      rwa [mul_add] at h
    linarith
  have hsum_all :
      ∑ q ∈ Finset.Icc Q₀ Q,
          |(∑ n ∈ (Finset.Ioc 0 (x_of q)).filter (fun n : ℕ => (n : ZMod q) = (a_of q : ZMod q)), Λ n) -
            (x_of q : ℝ) / (q.totient : ℝ)| ≤
        (∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ))) * E_pnt +
        (∑ q ∈ Finset.Icc Q₀ Q, (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) +
        ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r := by
    calc ∑ q ∈ Finset.Icc Q₀ Q,
            |(∑ n ∈ (Finset.Ioc 0 (x_of q)).filter (fun n : ℕ => (n : ZMod q) = (a_of q : ZMod q)), Λ n) -
              (x_of q : ℝ) / (q.totient : ℝ)|
        ≤ ∑ q ∈ Finset.Icc Q₀ Q,
            ((1 / (q.totient : ℝ)) * E_pnt +
              (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) +
              (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r) :=
          Finset.sum_le_sum hper_q
      _ = (∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ))) * E_pnt +
          (∑ q ∈ Finset.Icc Q₀ Q, (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) +
          ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hsub_Q : Finset.Icc Q₀ Q ⊆ Finset.Icc 1 Q := by
    intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
  have hterm1 :
      (∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ))) * E_pnt ≤
        3 * (Real.log (Q : ℝ) + 1) * E_pnt := by
    apply mul_le_mul_of_nonneg_right _ hE_pnt_nn
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun _ _ _ => by positivity)
      (sum_inv_totient_le hQ1)
  have hterm2 :
      ∑ q ∈ Finset.Icc Q₀ Q, (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) ≤
        (Q : ℝ) * (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) := by
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    calc ∑ q ∈ Finset.Icc Q₀ Q, (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)
        ≤ ∑ _q ∈ Finset.Icc Q₀ Q, (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) := by
          apply Finset.sum_le_sum; intro q hq
          have hq_mem := Finset.mem_Icc.mp hq
          have hle : q.primeFactors.card ≤ Nat.log 2 Q :=
            le_trans (primeFactors_card_le_log2 (by omega)) (Nat.log_mono_right hq_mem.2)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlog_nn
      _ = ((Finset.Icc Q₀ Q).card : ℝ) * ((Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * ((Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2)) := by
          have hcard_le : (Finset.Icc Q₀ Q).card ≤ Q := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = (Q : ℝ) * (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) := by ring
  have hterm3 :
      ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r ≤
        3 * (Real.log (Q : ℝ) + 1) * ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) * S_prim r := by
    have hswap :
        ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r =
          ∑ r ∈ Finset.Icc 1 Q,
            (∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((r * k).totient : ℝ))) * S_prim r := by
      have hlhs :
          ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r =
            ∑ p ∈ (Finset.Icc 1 Q).sigma (fun q => q.divisors),
              (1 / (p.1.totient : ℝ)) * S_prim p.2 := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.mul_sum]
      have hrhs :
          ∑ r ∈ Finset.Icc 1 Q,
              (∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((r * k).totient : ℝ))) * S_prim r =
            ∑ p ∈ (Finset.Icc 1 Q).sigma (fun r => Finset.Icc 1 (Q / r)),
              (1 / ((p.1 * p.2).totient : ℝ)) * S_prim p.1 := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_mul]
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨q, r⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hq1, hqQ⟩, ⟨hr_dvd, _⟩⟩ := hp
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
        have hr_le_q : r ≤ q := Nat.le_of_dvd (by omega) hr_dvd
        exact ⟨⟨hr_pos, le_trans hr_le_q hqQ⟩,
          ⟨Nat.div_pos hr_le_q hr_pos, Nat.div_le_div_right hqQ⟩⟩
      · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
        have hr_eq : r₁ = r₂ := congrArg Sigma.fst heq
        have hk_eq : q₁ / r₁ = q₂ / r₂ := by
          simpa [hr_eq] using congrArg Sigma.snd heq
        have hq_eq : q₁ = q₂ := by
          rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hk_eq, hr_eq]
        subst hq_eq; subst hr_eq; rfl
      · rintro ⟨r, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hr1, hrQ⟩, ⟨hk1, hkQ⟩⟩ := hp
        refine ⟨⟨r * k, r⟩, ?_, ?_⟩
        · have hrk_le : r * k ≤ Q := le_trans (Nat.mul_le_mul_left r hkQ) (Nat.mul_div_le Q r)
          have hrk1 : 1 ≤ r * k := Nat.mul_pos (by omega) (by omega)
          exact ⟨⟨hrk1, hrk_le⟩, ⟨dvd_mul_right r k, Nat.ne_of_gt hrk1⟩⟩
        · simp only [Nat.mul_div_cancel_left k (by omega : 0 < r)]
      · rintro ⟨q, r⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        rw [Nat.mul_div_cancel' hp.2.1]
    calc ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r
        ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun q _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hS_prim_nn r)
      _ = ∑ r ∈ Finset.Icc 1 Q,
            (∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((r * k).totient : ℝ))) * S_prim r := hswap
      _ ≤ ∑ r ∈ Finset.Icc 1 Q,
            (3 * (Real.log (Q : ℝ) + 1) * (1 / (r.totient : ℝ))) * S_prim r := by
          apply Finset.sum_le_sum; intro r hr
          apply mul_le_mul_of_nonneg_right _ (hS_prim_nn r)
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrtot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
          have hsuper :
              ∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((r * k).totient : ℝ)) ≤
                (1 / (r.totient : ℝ)) * ∑ k ∈ Finset.Icc 1 (Q / r), (1 / (k.totient : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hktot_pos : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
            have hmul_le : ((r.totient : ℝ) * (k.totient : ℝ)) ≤ ((r * k).totient : ℝ) := by
              exact_mod_cast totient_mul_ge r k
            have hinv := one_div_le_one_div_of_le (mul_pos hrtot_pos hktot_pos) hmul_le
            simpa [one_div, mul_inv_rev, mul_comm] using hinv
          have hsub_k : Finset.Icc 1 (Q / r) ⊆ Finset.Icc 1 Q := by
            intro k hk; simp only [Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1, le_trans hk.2 (Nat.div_le_self Q r)⟩
          have hk_bound : ∑ k ∈ Finset.Icc 1 (Q / r), (1 / (k.totient : ℝ)) ≤ 3 * (Real.log (Q : ℝ) + 1) :=
            le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => by positivity)
              (sum_inv_totient_le hQ1)
          calc ∑ k ∈ Finset.Icc 1 (Q / r), (1 / ((r * k).totient : ℝ))
              ≤ (1 / (r.totient : ℝ)) * ∑ k ∈ Finset.Icc 1 (Q / r), (1 / (k.totient : ℝ)) := hsuper
            _ ≤ (1 / (r.totient : ℝ)) * (3 * (Real.log (Q : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hk_bound (by positivity)
            _ = 3 * (Real.log (Q : ℝ) + 1) * (1 / (r.totient : ℝ)) := by ring
      _ = 3 * (Real.log (Q : ℝ) + 1) * ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) * S_prim r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
  have hsplit_r :
      ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) * S_prim r ≤
        (∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) * S_prim r) +
        (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ψ_sup r χ) := by
    have hsub_r : Finset.Icc 1 Q ⊆ Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ Q := by
      intro r hr
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hr ⊢
      omega
    have hdisj_r : Disjoint (Finset.Icc 1 R₀) (Finset.Ioc R₀ Q) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hr1 hr2
      omega
    calc ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) * S_prim r
        ≤ ∑ r ∈ Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) * S_prim r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun r _ _ =>
            mul_nonneg (by positivity) (hS_prim_nn r)
      _ = (∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) * S_prim r) +
          (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) * S_prim r) :=
          Finset.sum_union hdisj_r
      _ = (∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) * S_prim r) +
          (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              ψ_sup r χ) := by
          congr 1
          apply Finset.sum_congr rfl; intro r hr
          have hr2 : 2 ≤ r := by
            have := (Finset.mem_Ioc.mp hr).1
            omega
          have : NeZero r := ⟨by omega⟩
          congr 1
          simp only [S_prim]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hprim hχ1
          have hcond1 : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hχ1
          have hcond_r : χ.conductor = r := hprim
          omega
  have hlogQ_nn : 0 ≤ 3 * (Real.log (Q : ℝ) + 1) := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
    linarith
  have hterm3' :
      ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, S_prim r ≤
        3 * (Real.log (Q : ℝ) + 1) *
          ((∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) * S_prim r) +
           (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
                ψ_sup r χ)) :=
    le_trans hterm3 (mul_le_mul_of_nonneg_left hsplit_r hlogQ_nn)
  linarith

/- ### Part 4: Elementary Polylogarithmic Domination by `√N` -/

lemma polylog_le_sqrt (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, 2 * (Real.log ((N : ℝ) + 2)) ^ k ≤ Real.sqrt (N : ℝ) := by
  set p : ℝ := (4 * k : ℝ)
  have hp_pos : 0 < p := by positivity
  set M : ℕ := max 2 (Nat.ceil (2 * (2 * p ^ k) ^ 4))
  filter_upwards [Filter.eventually_ge_atTop M] with N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : 2 * (2 * p ^ k) ^ 4 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hy_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  set y : ℝ := (N : ℝ) + 2
  set u : ℝ := y ^ (1 / p)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hy_pos _
  have hlog_u : Real.log u = (1 / p) * Real.log y := Real.log_rpow hy_pos (1 / p)
  have hlog_le_u : Real.log u ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_y_le : Real.log y ≤ p * u := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le_u hp_pos.le
    rw [hlog_u] at hmul
    have hpe : p * ((1 / p) * Real.log y) = Real.log y := by
      field_simp [ne_of_gt hp_pos]
    linarith
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hpow_le : 2 * (Real.log y) ^ k ≤ 2 * p ^ k * u ^ k := by
    have h1 : (Real.log y) ^ k ≤ (p * u) ^ k := pow_le_pow_left₀ hlog_y_nn hlog_y_le k
    rw [mul_pow] at h1
    linarith
  have hu4 : (u ^ k) ^ 4 = y := by
    rw [← pow_mul, ← Real.rpow_natCast u (k * 4), ← Real.rpow_mul hy_pos.le]
    have hexp : 1 / p * ((k * 4 : ℕ) : ℝ) = 1 := by
      simp only [p]
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
    rw [hexp, Real.rpow_one]
  have hsq4 : (2 * p ^ k * u ^ k) ^ 4 ≤ (Real.sqrt (N : ℝ)) ^ 4 := by
    have hlhs : (2 * p ^ k * u ^ k) ^ 4 = (2 * p ^ k) ^ 4 * y := by
      rw [mul_pow, hu4]
    have hrhs : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      have h2 : (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
      rw [h2, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [hlhs, hrhs]
    have hy_le : y ≤ 2 * (N : ℝ) := by
      have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      simp only [y]; linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc (2 * p ^ k) ^ 4 * y
        ≤ (2 * p ^ k) ^ 4 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ = (2 * (2 * p ^ k) ^ 4) * (N : ℝ) := by ring
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hNM hN_nn
      _ = (N : ℝ) ^ 2 := by ring
  have hle_sqrt : 2 * p ^ k * u ^ k ≤ Real.sqrt (N : ℝ) := by
    by_contra hlt
    have hlt' : Real.sqrt (N : ℝ) < 2 * p ^ k * u ^ k := lt_of_not_ge hlt
    have h4lt : (Real.sqrt (N : ℝ)) ^ 4 < (2 * p ^ k * u ^ k) ^ 4 :=
      pow_lt_pow_left₀ hlt' (Real.sqrt_nonneg _) (by norm_num)
    linarith
  linarith

/- ### Part 5: Main Reduction Theorem -/

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 A
  obtain ⟨C₁, hC₁pos, hSmall⟩ := hH1 (A + 2) (A + 4)
  obtain ⟨B, C₂, hC₂pos, hLarge⟩ := hH2 (A + 2)
  refine ⟨B, 6 * (C₁ + C₂) + 1, by positivity, ?_⟩
  filter_upwards [hSmall, hLarge, polylog_le_sqrt (A + 2) (by omega), Filter.eventually_ge_atTop 2]
    with N hSmallN hLargeN hPolyN hN2
  intro x_of a_of hx ha
  set L : ℕ := Nat.floor (Real.log ((N : ℝ) + 2)) + 1
  set Q₀ : ℕ := L ^ (A + 2) + 1
  set Q : ℕ := Nat.sqrt N / L ^ B
  set R₀ : ℕ := L ^ (A + 4)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hexp : Real.exp 1 ≤ (N : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlog
  have hlogN_pos : (0 : ℝ) < Real.log ((N : ℝ) + 2) := by linarith
  by_cases hQ_lt : Q < Q₀
  · rw [Finset.Icc_eq_empty (not_le.mpr hQ_lt), Finset.sum_empty]
    positivity
  · have hQ_ge : Q₀ ≤ Q := not_lt.mp hQ_lt
    have hQ₀1 : 1 ≤ Q₀ := by omega
    have hQ1 : 1 ≤ Q := le_trans hQ₀1 hQ_ge
    have hR₀1 : 1 ≤ R₀ := Nat.one_le_pow (A + 4) L (by omega)
    have hbv := bv_large_moduli_from_primitive_psi_sup hQ₀1 hQ_ge hR₀1 x_of a_of hx (fun q _ => ha q)
    -- Bound 3 * (log Q + 1) ≤ 6 * (log (N + 2)) ^ 2
    have hQ_le_sqrt : Q ≤ Nat.sqrt N := Nat.div_le_self _ _
    have hQ_le_N : Q ≤ N := le_trans hQ_le_sqrt (Nat.sqrt_le_self N)
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by
        have : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQ_le_N
        linarith)
    have h3logQ_le : 3 * (Real.log (Q : ℝ) + 1) ≤ 6 * (Real.log ((N : ℝ) + 2)) ^ 2 := by
      nlinarith
    have h3logQ_nn : 0 ≤ 3 * (Real.log (Q : ℝ) + 1) := by
      have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
      linarith
    -- Combine small and large primitive-character bounds from H1 and H2
    have hprim_sum :
        (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) +
          ((∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
                (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)) +
           (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
                (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖))) ≤
          (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ (A + 2) := by
      have hadd :
          C₁ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ (A + 2) +
            C₂ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ (A + 2) =
          (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ (A + 2) := by ring
      linarith
    have hprim_nn :
        0 ≤ (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) +
          ((∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
                (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)) +
           (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
                (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖))) := by
      have h0 : 0 ≤ (Finset.Icc 0 N).sup' ⟨0, by simp⟩
          (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) :=
        le_trans (abs_nonneg _)
          (Finset.le_sup' (f := fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|)
            (by simp : 0 ∈ Finset.Icc 0 N))
      have h1 : 0 ≤ ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
            (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun χ _ => le_trans (norm_nonneg _)
            (Finset.le_sup' (f := fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)
              (by simp : 0 ∈ Finset.Icc 0 N)))
      have h2 : 0 ≤ ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun χ _ => le_trans (norm_nonneg _)
            (Finset.le_sup' (f := fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)
              (by simp : 0 ∈ Finset.Icc 0 N)))
      linarith
    have hmain_bound :
        3 * (Real.log (Q : ℝ) + 1) *
          ((Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => |(∑ n ∈ Finset.Ioc 0 x, Λ n) - (x : ℝ)|) +
            ((∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
                  (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)) +
             (∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
                  (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ n ∈ Finset.Ioc 0 x, (Λ n : ℂ) * χ n‖)))) ≤
          6 * (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by
      calc 3 * (Real.log (Q : ℝ) + 1) * _
          ≤ (6 * (Real.log ((N : ℝ) + 2)) ^ 2) *
              ((C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ (A + 2)) :=
            mul_le_mul h3logQ_le hprim_sum hprim_nn (by positivity)
        _ = 6 * (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by
            have hne : Real.log ((N : ℝ) + 2) ≠ 0 := ne_of_gt hlogN_pos
            rw [pow_add]
            field_simp [hne]
    -- Bound the prime-factor discrepancy term Q * (Nat.log 2 Q) * log(N + 2) ≤ N / (log(N + 2))^A
    have hQ_real_sqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : Q ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left hQ_le_sqrt 2) (by
        rw [sq]; exact Nat.sqrt_le N)
      have h2 : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h1
      calc (Q : ℝ) = Real.sqrt ((Q : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg Q)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h2
    have hlog2Q_le : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hdisc_bound :
        (Q : ℝ) * (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) ≤
          (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by
      have hpow_pos : (0 : ℝ) < (Real.log ((N : ℝ) + 2)) ^ A := pow_pos hlogN_pos A
      rw [le_div_iff₀ hpow_pos]
      calc (Q : ℝ) * (Nat.log 2 Q : ℝ) * Real.log ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ A
          ≤ Real.sqrt (N : ℝ) * (2 * Real.log ((N : ℝ) + 2)) *
              Real.log ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ A := by
            have h1 : (Q : ℝ) * (Nat.log 2 Q : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log ((N : ℝ) + 2)) :=
              mul_le_mul hQ_real_sqrt hlog2Q_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
            have h2 := mul_le_mul_of_nonneg_right h1 hlogN_pos.le
            exact mul_le_mul_of_nonneg_right h2 hpow_pos.le
        _ = Real.sqrt (N : ℝ) * (2 * (Real.log ((N : ℝ) + 2)) ^ (A + 2)) := by
            rw [pow_add]; ring
        _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_left hPolyN (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hfinal_eq :
        6 * (C₁ + C₂) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A +
          (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A =
        (6 * (C₁ + C₂) + 1) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by ring
    linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

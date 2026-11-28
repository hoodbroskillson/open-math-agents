import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of H2: Exact Local Root Count for Squarefree Moduli Coprime to `W`

For distinct `m i₁, m i₂`, a wheel `W > 0` divisible by all primes up to `m i₁ + m i₂`, any
residue `r : ZMod W`, and any squarefree `q > 0` coprime to `W`, the number of `x < W * q`
satisfying `(x : ZMod W) = r` and `q ∣ (x + m i₁) * (x + m i₂)` equals `2 ^ q.primeFactors.card`.

The proof proceeds by:
1. Using the Chinese Remainder Theorem (`ZMod.chineseRemainder`) to identify the filtered set in
   `Finset.range (W * q)` with the roots of `(z + m i₁) * (z + m i₂) = 0` in `ZMod q`.
2. Showing the root count in `ZMod q` is multiplicative for coprime moduli via CRT.
3. Showing the root count is `2` for every prime `p > m i₁ + m i₂` (since `ZMod p` is a field
   and `m i₁, m i₂` are distinct modulo `p`).
4. Concluding by strong induction on squarefree `q`.
-/

namespace OMA.SelbergRootCountH2

open Finset

private def roots (q a b : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun z : ZMod q => (z + (a : ZMod q)) * (z + (b : ZMod q)) = 0)

private lemma card_range_eq_card_roots {W q a b : ℕ} (hW : 0 < W) (hq : 0 < q)
    (hcop : Nat.Coprime q W) (r : ZMod W) :
    letI : NeZero q := ⟨hq.ne'⟩
    ((Finset.range (W * q)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ q ∣ (x + a) * (x + b))).card = (roots q a b).card := by
  let : NeZero q := ⟨hq.ne'⟩
  have hWq : 0 < W * q := Nat.mul_pos hW hq
  let : NeZero (W * q) := ⟨hWq.ne'⟩
  let e : ZMod (W * q) ≃+* ZMod W × ZMod q := ZMod.chineseRemainder hcop.symm
  have he_nat : ∀ x : ℕ, e (x : ZMod (W * q)) = ((x : ZMod W), (x : ZMod q)) := by
    intro x
    rw [map_natCast]
    rfl
  refine Finset.card_bij (fun x _ => (x : ZMod q)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : (((x + a) * (x + b) : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff ((x + a) * (x + b)) q).mpr hx.2.2
    simpa [Nat.cast_mul, Nat.cast_add] using h0
  · intro x₁ hx₁ x₂ hx₂ hxeq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have heq_pair : e (x₁ : ZMod (W * q)) = e (x₂ : ZMod (W * q)) := by
      rw [he_nat, he_nat, hx₁.2.1, hx₂.2.1, hxeq]
    have hcast : (x₁ : ZMod (W * q)) = (x₂ : ZMod (W * q)) := e.injective heq_pair
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] at hval
  · intro z hz
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    let u : ZMod (W * q) := e.symm (r, z)
    refine ⟨u.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : u.val < W * q := ZMod.val_lt u
      have hu : e (u.val : ZMod (W * q)) = (r, z) := by
        rw [ZMod.natCast_zmod_val]
        exact e.apply_symm_apply (r, z)
      rw [he_nat] at hu
      have hW_eq : (u.val : ZMod W) = r := congrArg Prod.fst hu
      have hq_eq : (u.val : ZMod q) = z := congrArg Prod.snd hu
      have hdvd : q ∣ (u.val + a) * (u.val + b) := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_mul, Nat.cast_add, hq_eq] using hz
      exact ⟨hlt, hW_eq, hdvd⟩
    · have hu : e (u.val : ZMod (W * q)) = (r, z) := by
        rw [ZMod.natCast_zmod_val]
        exact e.apply_symm_apply (r, z)
      rw [he_nat] at hu
      exact congrArg Prod.snd hu

private lemma card_roots_mul {q₁ q₂ a b : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) :
    let : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    (roots (q₁ * q₂) a b).card = (roots q₁ a b).card * (roots q₂ a b).card := by
  let : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have h0 : e ((z + (a : ZMod (q₁ * q₂))) * (z + (b : ZMod (q₁ * q₂)))) = 0 := by
      rw [hz, map_zero]
    simp only [map_mul, map_add, map_natCast, Prod.ext_iff, Prod.fst_mul, Prod.fst_add,
      Prod.snd_mul, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h0
    simp only [roots, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h0
  · intro z₁ _ z₂ _ h
    exact e.injective h
  · intro p hp
    simp only [roots, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_zero, map_mul, map_add, map_add, map_natCast, map_natCast, e.apply_symm_apply]
    exact Prod.ext hp.1 hp.2

private lemma card_roots_prime {p a b : ℕ} (hp : p.Prime) (hab : a ≠ b) (hlt : a + b < p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (roots p a b).card = 2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hset : roots p a b = {-(a : ZMod p), -(b : ZMod p)} := by
    ext z
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset]
  apply Finset.card_pair
  intro heq
  have hcast : (a : ZMod p) = (b : ZMod p) := neg_inj.mp heq
  have hval := congrArg ZMod.val hcast
  have ha : a < p := by omega
  have hb : b < p := by omega
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

private lemma card_roots_squarefree {a b : ℕ} (hab : a ≠ b) :
    ∀ q : ℕ, 0 < q → Squarefree q → (∀ p, p.Prime → p ∣ q → a + b < p) →
      ∀ [NeZero q], (roots q a b).card = 2 ^ q.primeFactors.card := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq hsq hprime _
    by_cases hq1 : q = 1
    · subst hq1
      have hset : roots 1 a b = Finset.univ := by
        ext z
        simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, Subsingleton.elim _ (0 : ZMod 1)]
      rw [hset, Finset.card_univ, ZMod.card 1]
      simp
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpq : p ∣ q := Nat.minFac_dvd q
      set q' := q / p
      have hmul : p * q' = q := Nat.mul_div_cancel' hpq
      have hq'pos : 0 < q' := by
        rcases Nat.eq_zero_or_pos q' with h0 | hpos
        · rw [h0, mul_zero] at hmul
          omega
        · exact hpos
      have hq'lt : q' < q := Nat.div_lt_self hq hp.one_lt
      have hsq' : Squarefree q' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hmul]⟩
      have hcop : Nat.Coprime p q' := by
        refine hp.coprime_iff_not_dvd.mpr ?_
        intro hpq'
        have hpp : p * p ∣ q := by
          rw [← hmul]
          exact mul_dvd_mul_left p hpq'
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hprime' : ∀ r, r.Prime → r ∣ q' → a + b < r := by
        intro r hr hrq'
        exact hprime r hr (dvd_trans hrq' ⟨p, by rw [mul_comm, hmul]⟩)
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q' := ⟨hq'pos.ne'⟩
      have hcard_mul := card_roots_mul (a := a) (b := b) hcop
      have hcard_p : (roots p a b).card = 2 := card_roots_prime hp hab (hprime p hp hpq)
      have hcard_q' : (roots q' a b).card = 2 ^ q'.primeFactors.card :=
        ih q' hq'lt hq'pos hsq' hprime'
      have hpf : q.primeFactors.card = q'.primeFactors.card + 1 := by
        rw [← hmul, Nat.primeFactors_mul hp.ne_zero hq'pos.ne',
          Finset.card_union_of_disjoint hcop.disjoint_primeFactors, hp.primeFactors,
          Finset.card_singleton, add_comm]
      have hroots_eq : (roots q a b).card = (roots p a b).card * (roots q' a b).card := by
        have hsubst : ∀ (n : ℕ) (hn : n = p * q') [NeZero n],
            (roots n a b).card = (roots (p * q') a b).card := by
          rintro n rfl _
          rfl
        rw [hsubst q hmul.symm]
        exact hcard_mul
      rw [hroots_eq, hcard_p, hcard_q', hpf, pow_succ']

theorem H2_proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro k m hinj i₁ i₂ h12 W hW hWdiv r q hq hsq hcop
  have hab : m i₁ ≠ m i₂ := fun h => h12 (hinj h)
  have : NeZero q := ⟨hq.ne'⟩
  rw [card_range_eq_card_roots hW hq hcop r]
  refine card_roots_squarefree hab q hq hsq ?_
  intro p hp hpq
  by_contra hle
  have hle' : p ≤ m i₁ + m i₂ := Nat.le_of_not_lt hle
  have hpW : p ∣ W := hWdiv p hp hle'
  have hpdvd1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hpq hpW
  exact hp.not_dvd_one hpdvd1

end OMA.SelbergRootCountH2

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.SelbergRootCountH2.H2_proof

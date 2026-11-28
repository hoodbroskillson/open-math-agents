import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2
import Mathlib.Data.ZMod.QuotientRing

/-!
# Reduction R2.H2.R1: The W-trick for Hardy–Littlewood von Mangoldt correlations

This reduction applies the Green–Tao / Maynard `W`-trick to `R2.H2` (the Hardy–Littlewood
von Mangoldt `(k + 2)`-tuple correlation conjecture). For any finite set `s` of odd primes,
let `W = 2 * ∏ q ∈ s, q`.

Inside this file we prove unconditionally:
1. **Exact wheel totient**: `W.totient = ∏ q ∈ s, (q - 1)`.
2. **Exact CRT surviving-class count**: the number of `r : ZMod W` such that every `r + m i`
   is a unit mod `W` equals `∏ q ∈ s, (q - Nat.numResidues q m)`.
3. **Exact W-trick local factor identity**:
   `(Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) / (W * (W.totient / W) ^ (k + 2))
     = 2 ^ (k + 1) * ∏ q ∈ s, (1 - Nat.numResidues q m / q) / (1 - 1 / q) ^ (k + 2)`.
4. **Negligibility of non-coprime terms**: every `n ∈ Ioc 0 N` where some `n + m i` shares a
   prime factor `q ∣ W` contributes `0` unless `n + m i` is a power of `q`; there are at most
   `O(log N)` such powers, so the entire non-coprime sum is `O_{m, s}((log N)^(k+3)) = o(N)`.
5. **Convergence of the W-trick local factor** to the singular series `C_m` as `s → atTop`.

This reduces `R2.H2` to the pure `W`-tricked pseudorandomness bounds (with no infinite
product and no `numResidues`):
- `H1`: asymptotic lower bound `> 1 - ε` for the `W`-tricked surviving-class correlation.
- `H2`: asymptotic upper bound `< 1 + ε` for the `W`-tricked surviving-class correlation.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

/-- Asymptotic lower bound for the `W`-tricked von Mangoldt correlation over coprime
translates modulo `W = 2 * ∏ q ∈ s, q`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      1 - ε < (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i : Fin (k + 2),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i))

/-- Asymptotic upper bound for the `W`-tricked von Mangoldt correlation over coprime
translates modulo `W = 2 * ∏ q ∈ s, q`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i : Fin (k + 2),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i)) < 1 + ε

/- ### Part 1: Wheel totient and exact CRT surviving-class count -/

lemma coprime_two_prod_odd (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    Nat.Coprime 2 (∏ q ∈ s, (q : ℕ)) := by
  apply Nat.Coprime.prod_right
  intro q _
  have hne : (2 : ℕ) ≠ (q : ℕ) := by have := q.2.2; omega
  exact (Nat.coprime_primes Nat.prime_two q.2.1).mpr hne

lemma totient_prod_odd (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    (∏ q ∈ s, (q : ℕ)).totient = ∏ q ∈ s, ((q : ℕ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (a : ℕ) (∏ q ∈ s, (q : ℕ)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : (a : ℕ) ≠ (q : ℕ) := fun h => ha (Subtype.ext h ▸ hq)
      exact (Nat.coprime_primes a.2.1 q.2.1).mpr hne
    rw [Nat.totient_mul hcop, Nat.totient_prime a.2.1, ih]

lemma totient_wheel (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    (2 * ∏ q ∈ s, (q : ℕ)).totient = ∏ q ∈ s, ((q : ℕ) - 1) := by
  rw [Nat.totient_mul (coprime_two_prod_odd s), Nat.totient_two, one_mul]
  exact totient_prod_odd s

lemma wheel_pos (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    0 < 2 * ∏ q ∈ s, (q : ℕ) := by
  apply Nat.mul_pos (by omega)
  exact Finset.prod_pos fun q _ => q.2.1.pos

lemma local_surviving_prime {k : ℕ} (m : Fin k.succ → ℕ) (q : ℕ) (hq : q.Prime) :
    Nat.card {x : ZMod q // ∀ i, IsUnit (x + m i)} = q - Nat.numResidues q m := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let R := Set.range (fun i => (m i : ZMod q))
  let e : {x : ZMod q // ∀ i, IsUnit (x + m i)} ≃ ↥Rᶜ :=
    (Equiv.neg (ZMod q)).subtypeEquiv (by
      intro x
      change (∀ i, IsUnit (x + (m i : ZMod q))) ↔ ¬∃ i, (m i : ZMod q) = -x
      constructor
      · rintro h ⟨i, hi⟩
        have hu := h i
        rw [hi, add_neg_cancel] at hu
        exact not_isUnit_zero hu
      · intro h i
        rw [isUnit_iff_ne_zero]
        intro h0
        exact h ⟨i, eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h0)⟩)
  calc
    Nat.card {x : ZMod q // ∀ i, IsUnit (x + m i)} = Rᶜ.ncard := Nat.card_congr e
    _ = q - Nat.numResidues q m := by rw [Set.ncard_compl, Nat.card_zmod]; rfl

lemma local_surviving_two {k : ℕ} (m : Fin k.succ → ℕ)
    (hzero : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i)) :
    Nat.card {x : ZMod 2 // ∀ i, IsUnit (x + m i)} = 1 := by
  have hm2 : ∀ i, (m i : ZMod 2) = 0 := by
    intro i
    have hev : Even (m i) := by
      by_cases hi : i = 0
      · rw [hi, hzero]; exact Even.zero
      · exact heven i hi
    obtain ⟨r, hr⟩ := hev
    rw [hr, show r + r = 2 * r by omega, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [local_surviving_prime m 2 Nat.prime_two]
  have hnum : Nat.numResidues 2 m = 1 := by
    unfold Nat.numResidues
    have hrg : Set.range (fun i => (m i : ZMod 2)) = {0} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff, hm2]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    rw [hrg, Set.ncard_singleton]
  omega

lemma surviving_card_mul {k : ℕ} (m : Fin k.succ → ℕ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.card {r : ZMod (a * b) // ∀ i, IsUnit (r + (m i : ZMod (a * b)))} =
      Nat.card {x : ZMod a // ∀ i, IsUnit (x + (m i : ZMod a))} *
      Nat.card {y : ZMod b // ∀ i, IsUnit (y + (m i : ZMod b))} := by
  let e := ZMod.chineseRemainder hcop
  let e' : {r : ZMod (a * b) // ∀ i, IsUnit (r + (m i : ZMod (a * b)))} ≃
      {x : ZMod a // ∀ i, IsUnit (x + (m i : ZMod a))} ×
      {y : ZMod b // ∀ i, IsUnit (y + (m i : ZMod b))} :=
    (e.toEquiv.subtypeEquiv
      (q := fun p : ZMod a × ZMod b =>
        (∀ i, IsUnit (p.1 + (m i : ZMod a))) ∧ (∀ i, IsUnit (p.2 + (m i : ZMod b))))
      (by
        intro r
        constructor
        · intro hr
          constructor <;> intro i
          · have h := (hr i).map ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom)
            simpa [e] using h
          · have h := (hr i).map ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom)
            simpa [e] using h
        · rintro ⟨h1, h2⟩ i
          have hp : IsUnit (e (r + (m i : ZMod (a * b)))) := by
            rw [map_add, map_natCast, Prod.isUnit_iff]
            exact ⟨h1 i, h2 i⟩
          have := hp.map e.symm.toRingHom
          simpa using this)).trans
      (Equiv.subtypeProdEquivProd
        (p := fun x : ZMod a => ∀ i, IsUnit (x + (m i : ZMod a)))
        (q := fun y : ZMod b => ∀ i, IsUnit (y + (m i : ZMod b))))
  rw [Nat.card_congr e', Nat.card_prod]

lemma surviving_card_prod_odd {k : ℕ} (m : Fin k.succ → ℕ)
    (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    Nat.card {r : ZMod (∏ q ∈ s, (q : ℕ)) // ∀ i, IsUnit (r + m i)} =
      ∏ q ∈ s, ((q : ℕ) - Nat.numResidues q m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have huniq : Unique {r : ZMod 1 // ∀ i, IsUnit (r + (m i : ZMod 1))} :=
      ⟨⟨⟨0, fun _ => isUnit_of_subsingleton _⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact @Nat.card_unique _ ⟨huniq.default⟩ huniq.instSubsingleton
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (a : ℕ) (∏ q ∈ s, (q : ℕ)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : (a : ℕ) ≠ (q : ℕ) := fun h => ha (Subtype.ext h ▸ hq)
      exact (Nat.coprime_primes a.2.1 q.2.1).mpr hne
    rw [surviving_card_mul m hcop, local_surviving_prime m a a.2.1, ih]

lemma surviving_card_wheel {k : ℕ} (m : Fin k.succ → ℕ)
    (hzero : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i))
    (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    Nat.card {r : ZMod (2 * ∏ q ∈ s, (q : ℕ)) // ∀ i, IsUnit (r + m i)} =
      ∏ q ∈ s, ((q : ℕ) - Nat.numResidues q m) := by
  rw [surviving_card_mul m (coprime_two_prod_odd s), local_surviving_two m hzero heven, one_mul]
  exact surviving_card_prod_odd m s

lemma wheel_local_factor_eq {k : ℕ} (m : Fin (k + 2) → ℕ)
    (hzero : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i))
    (s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}) :
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) / (W : ℝ)) /
        ((W.totient : ℝ) / (W : ℝ)) ^ (k + 2) =
      2 ^ (k + 1) * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2) := by
  intro W
  have hW_eq : (W : ℝ) = 2 * ∏ q ∈ s, ((q : ℕ) : ℝ) := by
    dsimp [W]; push_cast; rfl
  have hS_eq : (Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) =
      ∏ q ∈ s, (((q : ℕ) : ℝ) - (Nat.numResidues q m : ℝ)) := by
    rw [surviving_card_wheel m hzero heven s, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q _
    have hle : Nat.numResidues q m ≤ q := by
      have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
      unfold Nat.numResidues
      calc
        _ ≤ (Set.univ : Set (ZMod (q : ℕ))).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = Nat.card (ZMod (q : ℕ)) := Set.ncard_univ _
        _ = (q : ℕ) := Nat.card_zmod _
    rw [Nat.cast_sub hle]
  have hT_eq : (W.totient : ℝ) = ∏ q ∈ s, (((q : ℕ) : ℝ) - 1) := by
    dsimp [W]
    rw [totient_wheel s, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q _
    rw [Nat.cast_sub q.2.1.one_le, Nat.cast_one]
  have hnum_eq : (Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) / (W : ℝ) =
      (1 / 2) * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) := by
    rw [hS_eq, hW_eq, div_mul_eq_div_div, div_right_comm, ← Finset.prod_div_distrib,
      div_eq_mul_inv, mul_comm, one_div]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.2.1.ne_zero
    rw [sub_div, div_self hq]
  have hden_eq : (W.totient : ℝ) / (W : ℝ) =
      (1 / 2) * ∏ q ∈ s, (1 - 1 / ((q : ℕ) : ℝ)) := by
    rw [hT_eq, hW_eq, div_mul_eq_div_div, div_right_comm, ← Finset.prod_div_distrib,
      div_eq_mul_inv, mul_comm, one_div]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.2.1.ne_zero
    rw [sub_div, div_self hq]
  have h2 : (1 / 2 : ℝ) / (1 / 2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) := by
    rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]
    ring
  rw [hnum_eq, hden_eq, mul_pow, ← Finset.prod_pow, mul_div_mul_comm, ← Finset.prod_div_distrib, h2]

/- ### Part 2: Negligibility of non-coprime terms -/

lemma card_prime_powers_div_le (q M : ℕ) (hq : q.Prime) :
    ((Finset.Icc 1 M).filter (fun x => q ∣ x ∧ IsPrimePow x)).card ≤ Nat.log 2 M + 1 := by
  have hsub : (Finset.Icc 1 M).filter (fun x => q ∣ x ∧ IsPrimePow x) ⊆
      (Finset.range (Nat.log 2 M + 1)).image (fun e => q ^ e) := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxM⟩, hqx, hpp⟩ := hx
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he, rfl⟩ := hpp
    have hpq : q = p := by
      have hqp := hq.dvd_of_dvd_pow hqx
      exact (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
    subst hpq
    refine mem_image.mpr ⟨e, mem_range.mpr ?_, rfl⟩
    have h2e : 2 ^ e ≤ M := le_trans (Nat.pow_le_pow_left hq.two_le e) hxM
    have hMpos : 0 < M := lt_of_lt_of_le (by omega) hxM
    have hle : e ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le (by omega) hMpos.ne').mpr h2e
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma non_coprime_sum_le {k : ℕ} (m : Fin (k + 2) → ℕ) (W H : ℕ)
    (hW : 0 < W) (hm : ∀ i, m i ≤ H) (N : ℕ) (hNH : 1 ≤ N + H) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
      ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤
      ((W.primeFactors.card : ℝ) * (k + 2 : ℝ) * ((Nat.log 2 (N + H) + 1 : ℕ) : ℝ)) *
        (Real.log (N + H : ℕ)) ^ (k + 2) := by
  classical
  let L := Real.log (N + H : ℕ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hNH)
  have hterm : ∀ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
      ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤
        if ∃ i : Fin (k + 2), ∃ q ∈ W.primeFactors, q ∣ n + m i ∧ IsPrimePow (n + m i)
        then L ^ (k + 2) else 0 := by
    intro n hn
    have hn_mem := (mem_filter.mp hn).1
    have hn_nc := (mem_filter.mp hn).2
    have h0 := (mem_Ioc.mp hn_mem).1
    have hN := (mem_Ioc.mp hn_mem).2
    split_ifs with hex
    · calc
        ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤ ∏ _i : Fin (k + 2), L := by
          apply Finset.prod_le_prod (fun _ _ => vonMangoldt_nonneg)
          intro i _
          have hmi := hm i
          exact vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < n + m i))
              (by exact_mod_cast (by omega : n + m i ≤ N + H)))
        _ = L ^ (k + 2) := by rw [Finset.prod_const, Finset.card_fin]
    · push Not at hn_nc
      obtain ⟨i, hi⟩ := hn_nc
      have hgcd : 1 < Nat.gcd (n + m i) W := by
        have hne : Nat.gcd (n + m i) W ≠ 1 := hi
        have hpos : 0 < Nat.gcd (n + m i) W := Nat.gcd_pos_of_pos_right _ hW
        omega
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (n + m i) W ≠ 1)
      have hqn : q ∣ n + m i := dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hqW : q ∣ W := dvd_trans hqd (Nat.gcd_dvd_right _ _)
      have hqmem : q ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqW, hW.ne'⟩
      have hnotpp : ¬ IsPrimePow (n + m i) := fun hpp => hex ⟨i, q, hqmem, hqn, hpp⟩
      have hzero : vonMangoldt (n + m i) = 0 := vonMangoldt_eq_zero_iff.mpr hnotpp
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
  let bad := (Finset.Ioc 0 N).filter
    (fun n => ∃ i : Fin (k + 2), ∃ q ∈ W.primeFactors, q ∣ n + m i ∧ IsPrimePow (n + m i))
  have hcard_bad : bad.card ≤ W.primeFactors.card * (k + 2) * (Nat.log 2 (N + H) + 1) := by
    have hsub : bad ⊆ (W.primeFactors ×ˢ (Finset.univ : Finset (Fin (k + 2)))).biUnion
        (fun qi => (Finset.Ioc 0 N).filter (fun n => qi.1 ∣ n + m qi.2 ∧ IsPrimePow (n + m qi.2))) := by
      intro n hn
      obtain ⟨hnI, i, q, hq, hqd, hpp⟩ := mem_filter.mp hn
      exact mem_biUnion.mpr ⟨(q, i), mem_product.mpr ⟨hq, mem_univ i⟩,
        mem_filter.mpr ⟨hnI, hqd, hpp⟩⟩
    calc
      bad.card ≤ ∑ qi ∈ W.primeFactors ×ˢ (Finset.univ : Finset (Fin (k + 2))),
          ((Finset.Ioc 0 N).filter (fun n => qi.1 ∣ n + m qi.2 ∧ IsPrimePow (n + m qi.2))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _qi ∈ W.primeFactors ×ˢ (Finset.univ : Finset (Fin (k + 2))),
          (Nat.log 2 (N + H) + 1) := by
        apply Finset.sum_le_sum
        intro qi hqi
        have hq : qi.1.Prime := (Nat.mem_primeFactors.mp (mem_product.mp hqi).1).1
        have hinj : Set.InjOn (fun n => n + m qi.2)
            ((Finset.Ioc 0 N).filter (fun n => qi.1 ∣ n + m qi.2 ∧ IsPrimePow (n + m qi.2))) :=
          fun _ _ _ _ h => Nat.add_right_cancel h
        rw [← Finset.card_image_of_injOn hinj]
        have himg : ((Finset.Ioc 0 N).filter (fun n => qi.1 ∣ n + m qi.2 ∧ IsPrimePow (n + m qi.2))).image
            (fun n => n + m qi.2) ⊆ (Finset.Icc 1 (N + H)).filter (fun x => qi.1 ∣ x ∧ IsPrimePow x) := by
          intro x hx
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
          obtain ⟨hnI, hqd, hpp⟩ := mem_filter.mp hn
          have h0 := (mem_Ioc.mp hnI).1
          have hN := (mem_Ioc.mp hnI).2
          have hmi := hm qi.2
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hqd, hpp⟩
        exact (Finset.card_le_card himg).trans (card_prime_powers_div_le qi.1 (N + H) hq)
      _ = W.primeFactors.card * (k + 2) * (Nat.log 2 (N + H) + 1) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_fin, smul_eq_mul]
  calc
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)
        ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
          if ∃ i : Fin (k + 2), ∃ q ∈ W.primeFactors, q ∣ n + m i ∧ IsPrimePow (n + m i)
          then L ^ (k + 2) else 0 := sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Ioc 0 N,
          if ∃ i : Fin (k + 2), ∃ q ∈ W.primeFactors, q ∣ n + m i ∧ IsPrimePow (n + m i)
          then L ^ (k + 2) else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro n _ _; split_ifs <;> positivity
    _ = (bad.card : ℝ) * L ^ (k + 2) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ((W.primeFactors.card : ℝ) * (k + 2 : ℝ) * ((Nat.log 2 (N + H) + 1 : ℕ) : ℝ)) * L ^ (k + 2) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL _)
      exact_mod_cast hcard_bad

lemma non_coprime_tendsto_zero {k : ℕ} (m : Fin (k + 2) → ℕ) (W : ℕ) (hW : 0 < W) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / (N : ℝ)) atTop (𝓝 0) := by
  let H := Finset.univ.sup m + 2
  have hm : ∀ i, m i ≤ H := fun i =>
    (Finset.le_sup (f := m) (Finset.mem_univ i)).trans (by omega)
  have hlog_pow : Tendsto (fun x : ℝ => Real.log x ^ (k + 3) / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((k + 3 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast, Real.rpow_one]
  have ht : Tendsto (fun N : ℕ => ((N + H : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat H)
  let C0 : ℝ := (W.primeFactors.card : ℝ) * (k + 2 : ℝ) * (2 / Real.log 2 + 2)
  have hsmall : Tendsto (fun N : ℕ =>
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / ((N + H : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ =>
        C0 * (Real.log ((N + H : ℕ) : ℝ) ^ (k + 3) / ((N + H : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := (hlog_pow.comp ht).const_mul C0
      rwa [mul_zero] at h
    apply squeeze_zero_norm' _ hbound
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hNH3 : 3 ≤ N + H := by omega
    have hpos : 0 < ((N + H : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + H)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog1 : 1 ≤ Real.log ((N + H : ℕ) : ℝ) :=
      (Real.le_log_iff_exp_le hpos).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast hNH3))
    have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i) :=
      sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsum_nn hpos.le)]
    have hnatlog : ((Nat.log 2 (N + H) + 1 : ℕ) : ℝ) ≤
        (2 / Real.log 2 + 2) * Real.log ((N + H : ℕ) : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 (N + H)) ≤ ((N + H : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + H ≠ 0)
      have hlog_le : (Nat.log 2 (N + H) : ℝ) * Real.log 2 ≤ Real.log ((N + H : ℕ) : ℝ) := by
        have := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at this
      have h1 : (Nat.log 2 (N + H) : ℝ) ≤ Real.log ((N + H : ℕ) : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr hlog_le
      rw [Nat.cast_add, Nat.cast_one]
      have h2 : Real.log ((N + H : ℕ) : ℝ) / Real.log 2 ≤
          (2 / Real.log 2) * Real.log ((N + H : ℕ) : ℝ) := by
        have : 0 ≤ Real.log ((N + H : ℕ) : ℝ) / Real.log 2 := by positivity
        ring_nf at this ⊢
        linarith
      nlinarith
    have hle := non_coprime_sum_le m W H hW hm N (by omega)
    calc
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
          ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / ((N + H : ℕ) : ℝ)
          ≤ (((W.primeFactors.card : ℝ) * (k + 2 : ℝ) * ((Nat.log 2 (N + H) + 1 : ℕ) : ℝ)) *
              (Real.log ((N + H : ℕ) : ℝ)) ^ (k + 2)) / ((N + H : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hle hpos.le
      _ ≤ (C0 * (Real.log ((N + H : ℕ) : ℝ)) ^ (k + 3)) / ((N + H : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        have hstep : ((W.primeFactors.card : ℝ) * (k + 2 : ℝ) * ((Nat.log 2 (N + H) + 1 : ℕ) : ℝ)) *
            (Real.log ((N + H : ℕ) : ℝ)) ^ (k + 2) ≤
            ((W.primeFactors.card : ℝ) * (k + 2 : ℝ) *
              ((2 / Real.log 2 + 2) * Real.log ((N + H : ℕ) : ℝ))) *
              (Real.log ((N + H : ℕ) : ℝ)) ^ (k + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
        refine hstep.trans_eq ?_
        dsimp [C0]
        rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
        ring
      _ = C0 * (Real.log ((N + H : ℕ) : ℝ) ^ (k + 3) / ((N + H : ℕ) : ℝ)) := by
        rw [mul_div_assoc]
  have hratio : Tendsto (fun N : ℕ => ((N + H : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (H : ℝ))
    rw [mul_zero, add_zero] at h
    apply Tendsto.congr' _ h
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Pi.inv_apply]
    push_cast
    field_simp
  have hmul := hsmall.mul hratio
  rw [zero_mul] at hmul
  apply Tendsto.congr' _ hmul
  filter_upwards with N
  have hNH : ((N + H : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + H ≠ 0)
  exact div_mul_div_cancel₀ hNH

/- ### Part 3: Convergence of the finite Euler product to the singular series -/

lemma singular_series_hasProd {k : ℕ} (m : Fin (k + 2) → ℕ)
    (hinj : Function.Injective m)
    (hlocal : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q},
      ¬ Function.Surjective (fun i => (m i : ZMod q))) :
    HasProd (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
      (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2))
      (∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2)) := by
  classical
  set f : {q : ℕ // q.Prime ∧ 3 ≤ q} → ℝ :=
    fun q => (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2) with hf
  let B := Finset.univ.sup m
  have hlt : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q := by
    intro q
    have : NeZero (q : ℕ) := ⟨q.property.1.ne_zero⟩
    unfold Nat.numResidues
    calc
      _ < Nat.card (ZMod (q : ℕ)) := Set.ncard_lt_card (fun h => hlocal q (Set.range_eq_univ.mp h))
      _ = (q : ℕ) := Nat.card_zmod _
  have heq : ∀ q : ℕ, B < q → Nat.numResidues q m = k + 2 := by
    intro q hq
    have hsmall (i) : m i < q := (Finset.le_sup (f := m) (Finset.mem_univ i)).trans_lt hq
    have hj : Function.Injective (fun i => (m i : ZMod q)) := by
      intro i j he
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
      rw [Nat.mod_eq_of_lt (hsmall i), Nat.mod_eq_of_lt (hsmall j)] at h
      exact hinj h
    unfold Nat.numResidues
    rw [Set.ncard_range_of_injective hj]
    simp
  have hpos : ∀ q, 0 < f q := by
    intro q
    have hq3 : (3 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.2
    have hl : (Nat.numResidues q m : ℝ) < (q : ℕ) := by exact_mod_cast hlt q
    apply div_pos
    · rw [sub_pos, div_lt_one (by linarith)]; exact hl
    · apply pow_pos
      rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hg : Summable fun q => f q - 1 := by
    have hs : Summable fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
        2 * ((k + 2 : ℕ) : ℝ) ^ 2 * (1 / ((q : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
        Subtype.val_injective).mul_left _
    refine hs.of_norm_bounded_eventually ?_
    rw [Filter.eventually_cofinite]
    refine ((Set.finite_Iic (B + 2 * (k + 2))).preimage Subtype.val_injective.injOn).subset ?_
    intro q hq
    simp only [Set.mem_preimage, Set.mem_Iic]
    by_contra hbig
    apply hq
    have hbig' : B + 2 * (k + 2) < (q : ℕ) := by omega
    have hq' : 2 * ((k + 2 : ℕ) : ℝ) ≤ ((q : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (k + 2) ≤ (q : ℕ))
    have hq1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (q : ℕ))
    rw [Real.norm_eq_abs, hf]
    dsimp only
    rw [heq _ (by omega)]
    exact OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.factor_sub_one_le'
      (k + 2) _ hq' hq1
  have hlog : Summable fun q => Real.log (f q) :=
    (Real.summable_log_one_add_of_summable hg).congr fun q => by rw [add_sub_cancel]
  exact (Real.multipliable_of_summable_log hpos hlog).hasProd

/- ### Part 4: Main W-trick reduction theorem -/

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal
  let C : ℝ := 2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
    (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2)
  have hCpos : 0 < C :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.singular_series_pos m hinj hlocal
  have hprod : Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} =>
      2 ^ (k + 1) * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2))
      atTop (𝓝 C) :=
    (singular_series_hasProd m hinj hlocal).const_mul (2 ^ (k + 1))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / (4 * (C + 1))) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδC : δ * (C + 1) ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (C + 1)) := min_le_left _ _
    have h2 : 0 < 4 * (C + 1) := by positivity
    linarith [(le_div_iff₀ h2).mp h1]
  have hδ_lt : ∃ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q},
      dist (2 ^ (k + 1) * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2)) C <
        min (ε / 4) 1 ∧
      (let W := 2 * ∏ q ∈ s, (q : ℕ)
       ∀ᶠ N : ℕ in atTop,
         1 - δ < (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
           ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
             ∏ i : Fin (k + 2), ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i))) ∧
      (let W := 2 * ∏ q ∈ s, (q : ℕ)
       ∀ᶠ N : ℕ in atTop,
         (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
           ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
             ∏ i : Fin (k + 2), ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i)) < 1 + δ) :=
    (((Metric.tendsto_nhds.mp hprod (min (ε / 4) 1) (lt_min (by positivity) one_pos)).and
      (hH1 m hzero heven hinj hlocal δ hδ0)).and
      (hH2 m hzero heven hinj hlocal δ hδ0)).exists.imp fun s ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  obtain ⟨s, hCs, hlow, hhigh⟩ := hδ_lt
  let W := 2 * ∏ q ∈ s, (q : ℕ)
  have hWpos : 0 < W := wheel_pos s
  let Cs : ℝ := 2 ^ (k + 1) * ∏ q ∈ s,
    (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ (k + 2)
  have hCs_pos : 0 < Cs := by
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro q _
    have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
    have hq3 : (3 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.2
    have hlt : Nat.numResidues q m < q := by
      unfold Nat.numResidues
      calc
        _ < Nat.card (ZMod (q : ℕ)) := Set.ncard_lt_card (fun h => hlocal q (Set.range_eq_univ.mp h))
        _ = (q : ℕ) := Nat.card_zmod _
    have hl : (Nat.numResidues q m : ℝ) < (q : ℕ) := by exact_mod_cast hlt
    apply div_pos
    · rw [sub_pos, div_lt_one (by linarith)]; exact hl
    · apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hCs_le : Cs ≤ C + 1 := by
    rw [Real.dist_eq] at hCs
    have := (abs_lt.mp hCs).2
    linarith [min_le_right (ε / 4) (1 : ℝ)]
  have hCs_dist : |Cs - C| < ε / 4 := by
    rw [Real.dist_eq] at hCs
    exact lt_of_lt_of_le hCs (min_le_left _ _)
  have hnc := Metric.tendsto_nhds.mp (non_coprime_tendsto_zero m W hWpos) (ε / 4) (by positivity)
  filter_upwards [eventually_gt_atTop 0, hlow, hhigh, hnc] with N hN0 hlo hhi hncN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast hWpos.ne'
  have hT_pos : (0 : ℝ) < (W.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hWpos)
  have hSurv_pos : (0 : ℝ) < (Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) := by
    rw [surviving_card_wheel m hzero heven s]
    exact_mod_cast Finset.prod_pos fun q _ => by
      have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
      have hlt : Nat.numResidues q m < q := by
        unfold Nat.numResidues
        calc
          _ < Nat.card (ZMod (q : ℕ)) := Set.ncard_lt_card (fun h => hlocal q (Set.range_eq_univ.mp h))
          _ = (q : ℕ) := Nat.card_zmod _
      omega
  have hcop_eq :
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / (N : ℝ) =
      Cs * ((W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i : Fin (k + 2), ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i))) := by
    have hfac : Cs = ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) / (W : ℝ)) /
        ((W.totient : ℝ) / (W : ℝ)) ^ (k + 2) :=
      (wheel_local_factor_eq m hzero heven s).symm
    have hpull : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i : Fin (k + 2), ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i)) =
        ((W.totient : ℝ) / (W : ℝ)) ^ (k + 2) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
            ∏ i : Fin (k + 2), vonMangoldt (n + m i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hfac, hpull]
    have hTW : ((W.totient : ℝ) / (W : ℝ)) ^ (k + 2) ≠ 0 :=
      pow_ne_zero _ (div_pos hT_pos (by exact_mod_cast hWpos)).ne'
    have hSp : (Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) ≠ 0 := hSurv_pos.ne'
    field_simp [hW_ne, hNpos.ne', hSp, hTW]
  have hsplit_sum :
      (∑ n ∈ Finset.Ioc 0 N, ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / (N : ℝ) =
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / (N : ℝ) +
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ ∀ i, Nat.Coprime (n + m i) W),
        ∏ i : Fin (k + 2), vonMangoldt (n + m i)) / (N : ℝ) := by
    rw [← add_div, Finset.sum_filter_add_sum_filter_not]
  rw [Real.dist_eq, hsplit_sum, hcop_eq]
  rw [Real.dist_eq, sub_zero] at hncN
  have hnc' := abs_lt.mp hncN
  have hCs' := abs_lt.mp hCs_dist
  set A := (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
      ∏ i : Fin (k + 2), ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i))
  have hA1 : Cs * (1 - δ) < Cs * A := mul_lt_mul_of_pos_left hlo hCs_pos
  have hA2 : Cs * A < Cs * (1 + δ) := mul_lt_mul_of_pos_left hhi hCs_pos
  have hδCs : Cs * δ ≤ ε / 4 := by nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of H2 for Level-10 Type Ia Singular-Series Tail Reduction

Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2`:
the elementary Euler-Maclaurin and arithmetic-progression remainder bound for the
Type Ia logarithmic divisor sum over `d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`.
-/

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

private lemma crt_residue {W d c : ℕ} (hcop : Nat.Coprime d W) (r : ZMod W) :
    ∃ a : ZMod (W * d),
      ∀ n : ℕ, ((n : ZMod W) = r ∧ d ∣ (n + c)) ↔ (n : ZMod (W * d)) = a := by
  let e : ZMod (W * d) ≃+* ZMod W × ZMod d := ZMod.chineseRemainder hcop.symm
  refine ⟨e.symm (r, -(c : ZMod d)), fun n => ?_⟩
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  have he_nat : e (n : ZMod (W * d)) = ((n : ZMod W), (n : ZMod d)) := by
    rw [map_natCast]
    rfl
  rw [he_nat, Prod.mk.injEq]
  constructor
  · rintro ⟨hnW, hnd⟩
    refine ⟨hnW, ?_⟩
    have h0 : ((n + c : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (n + c) d).mpr hnd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  · rintro ⟨hnW, hnd⟩
    refine ⟨hnW, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hnd, neg_add_cancel]

private lemma zmod_ap_helper {M : ℕ} (hM : 0 < M) (a : ZMod M) :
    let b : ℕ := if a.val = 0 then M else a.val
    1 ≤ b ∧ b ≤ M ∧ (b : ZMod M) = a ∧
      ∀ n : ℕ, 1 ≤ n → (n : ZMod M) = a → b ≤ n ∧ M ∣ (n - b) := by
  have : NeZero M := ⟨hM.ne'⟩
  dsimp only
  set b : ℕ := if a.val = 0 then M else a.val
  have hb1 : 1 ≤ b := by
    dsimp [b]
    split_ifs <;> omega
  have hbM : b ≤ M := by
    dsimp [b]
    split_ifs
    · exact le_rfl
    · exact le_of_lt a.val_lt
  have hba : (b : ZMod M) = a := by
    dsimp [b]
    split_ifs with h
    · rw [ZMod.natCast_self]
      have hcast : (a.val : ZMod M) = a := ZMod.natCast_zmod_val a
      rw [h, Nat.cast_zero] at hcast
      exact hcast
    · exact ZMod.natCast_zmod_val a
  refine ⟨hb1, hbM, hba, fun n hn1 hna => ?_⟩
  have hnb : (n : ZMod M) = (b : ZMod M) := hna.trans hba.symm
  have hrem : n % M = b % M := (ZMod.natCast_eq_natCast_iff' n b M).mp hnb
  have hble : b ≤ n := by
    by_contra hlt
    have hlt : n < b := Nat.lt_of_not_ge hlt
    have hnM : n < M := lt_of_lt_of_le hlt hbM
    have hn_mod : n % M = n := Nat.mod_eq_of_lt hnM
    dsimp [b] at hlt hrem
    split_ifs at hlt hrem with h0
    · rw [Nat.mod_self, hn_mod] at hrem
      omega
    · have hb_mod : a.val % M = a.val := Nat.mod_eq_of_lt a.val_lt
      rw [hb_mod, hn_mod] at hrem
      omega
  refine ⟨hble, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hble, hnb, sub_self]

private lemma card_Ioc_zmod_le {M : ℕ} (hM : 0 < M) (a : ZMod M) (x : ℕ) :
    ((Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)).card ≤ x / M + 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hb1, hbM, hba, hmod⟩ := zmod_ap_helper hM a
  set b : ℕ := if a.val = 0 then M else a.val
  by_cases hxb : x < b
  · have hempty : (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hna
      have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hnx : n ≤ x := (Finset.mem_Ioc.mp hn).2
      have hble : b ≤ n := (hmod n hn1 hna).1
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hbx : b ≤ x := Nat.le_of_not_lt hxb
    have hEq : (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a) =
        (Finset.range ((x - b) / M + 1)).image (fun k => b + k * M) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn0, hnx⟩, hna⟩
        obtain ⟨hble, ⟨k, hk⟩⟩ := hmod n hn0 hna
        rw [Nat.mul_comm] at hk
        refine ⟨k, ?_, ?_⟩
        · have hkm : k * M ≤ x - b := by omega
          have hkle : k ≤ (x - b) / M := (Nat.le_div_iff_mul_le hM).mpr hkm
          omega
        · omega
      · rintro ⟨k, hk, rfl⟩
        have hkm : k * M ≤ x - b := (Nat.le_div_iff_mul_le hM).mp (by omega)
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hba]
    have hinj : Function.Injective (fun k => b + k * M) := by
      intro k₁ k₂ h
      exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h)
    rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hle1 : (x - b) / M ≤ x / M := Nat.div_le_div_right (Nat.sub_le x b)
    omega

private lemma filter_Ioc_zmod_eq_image {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (a : ZMod M) :
    ∃ b K : ℕ, 1 ≤ b ∧ b ≤ M ∧ (b : ZMod M) = a ∧
      N / M ≤ K ∧ K ≤ N / M + 1 ∧
      (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod M) = a) =
        (Finset.range K).image (fun j => b + j * M) ∧
      Function.Injective (fun j => b + j * M) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hb1, hbM, hba, hmod⟩ := zmod_ap_helper hM a
  set b : ℕ := if a.val = 0 then M else a.val
  have hbN : b ≤ N := hbM.trans hMN
  refine ⟨b, (N - b) / M + 1, hb1, hbM, hba, ?_, ?_, ?_, ?_⟩
  · have hle2 : N / M ≤ (N - b) / M + 1 := by
      have hNle : N ≤ (N - b) + M := by omega
      calc
        N / M ≤ ((N - b) + M) / M := Nat.div_le_div_right hNle
        _ = (N - b) / M + 1 := Nat.add_div_right (N - b) hM
    exact hle2
  · have hle1 : (N - b) / M ≤ N / M := Nat.div_le_div_right (Nat.sub_le N b)
    omega
  · ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hna⟩
      obtain ⟨hble, ⟨k, hk⟩⟩ := hmod n hn0 hna
      rw [Nat.mul_comm] at hk
      refine ⟨k, ?_, ?_⟩
      · have hkm : k * M ≤ N - b := by omega
        have hkle : k ≤ (N - b) / M := (Nat.le_div_iff_mul_le hM).mpr hkm
        omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      have hkm : k * M ≤ N - b := (Nat.le_div_iff_mul_le hM).mp (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hba]
  · intro k₁ k₂ h
    exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h)

private lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos n))

private lemma sum_telescope_Ico (f : ℕ → ℝ) :
    ∀ n : ℕ, ∑ j ∈ Finset.Ico 1 (n + 1), (f (j + 1) - f j) = f (n + 1) - f 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]
    ring

private lemma sum_log_nat_approx {K : ℕ} (hK : 1 ≤ K) :
    |∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ))| ≤
      Real.log (K : ℝ) + 1 := by
  let f : ℕ → ℝ := fun j => (j : ℝ) * Real.log (j : ℝ) - (j : ℝ)
  have hf_lo : ∀ j : ℕ, 1 ≤ j → Real.log (j : ℝ) ≤ f (j + 1) - f j := by
    intro j hj
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hjR hj1R)
    rw [Real.log_div hjR.ne' hj1R.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hj1R.le
    have hcancel : ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1) = -1 := by
      have : ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) = (j : ℝ) :=
        mul_div_cancel₀ _ hj1R.ne'
      push_cast at this ⊢
      linarith
    rw [hcancel] at hmul
    dsimp [f]
    push_cast at hmul ⊢
    linarith
  have hf_hi : ∀ j : ℕ, 1 ≤ j → f (j + 1) - f j ≤ Real.log ((j + 1 : ℕ) : ℝ) := by
    intro j hj
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj1R hjR)
    rw [Real.log_div hj1R.ne' hjR.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hjR.le
    have hcancel : (j : ℝ) * (((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1) = 1 := by
      have : (j : ℝ) * (((j + 1 : ℕ) : ℝ) / (j : ℝ)) = ((j + 1 : ℕ) : ℝ) :=
        mul_div_cancel₀ _ hjR.ne'
      push_cast at this ⊢
      linarith
    rw [hcancel] at hmul
    dsimp [f]
    push_cast at hmul ⊢
    linarith
  have htele : ∑ j ∈ Finset.Ico 1 K, (f (j + 1) - f j) = f K - f 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    simpa [Nat.add_comm] using sum_telescope_Ico f m
  have hf1 : f 1 = -1 := by
    dsimp [f]
    simp
  have hlo_sum : ∑ j ∈ Finset.Ico 1 K, Real.log (j : ℝ) ≤ f K + 1 := by
    calc
      ∑ j ∈ Finset.Ico 1 K, Real.log (j : ℝ)
          ≤ ∑ j ∈ Finset.Ico 1 K, (f (j + 1) - f j) :=
            Finset.sum_le_sum fun j hj => hf_lo j (Finset.mem_Ico.mp hj).1
      _ = f K - f 1 := htele
      _ = f K + 1 := by rw [hf1]; ring
  have hhi_sum : f K + 1 ≤ ∑ j ∈ Finset.Ico 1 K, Real.log ((j + 1 : ℕ) : ℝ) := by
    calc
      f K + 1 = f K - f 1 := by rw [hf1]; ring
      _ = ∑ j ∈ Finset.Ico 1 K, (f (j + 1) - f j) := htele.symm
      _ ≤ ∑ j ∈ Finset.Ico 1 K, Real.log ((j + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun j hj => hf_hi j (Finset.mem_Ico.mp hj).1
  have hIcc_eq_Ico : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hIcc_split :
      ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) =
        (∑ j ∈ Finset.Ico 1 K, Real.log (j : ℝ)) + Real.log (K : ℝ) := by
    rw [hIcc_eq_Ico, Finset.sum_Ico_succ_top hK]
  have hshift :
      ∑ j ∈ Finset.Ico 1 K, Real.log ((j + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) := by
    have h1 :
        ∑ j ∈ Finset.Ico 1 K, Real.log ((j + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Ico 2 (K + 1), Real.log (j : ℝ) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        rfl
    rw [h1, hIcc_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < K + 1)]
    simp
  have hlogK0 : 0 ≤ Real.log (K : ℝ) := log_nat_nonneg K
  rw [abs_le]
  dsimp [f] at hlo_sum hhi_sum
  constructor <;> linarith

private lemma sum_log_ap_approx {W c K q₀ : ℕ} (hW : 1 ≤ W) (hK : 1 ≤ K)
    (hq1 : 1 ≤ q₀) (hqhi : q₀ ≤ W + c) :
    |∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) -
        (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)| ≤
      ((c + 2 : ℕ) : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) + 1 := by
  set T : ℝ := ∑ j ∈ Finset.Icc 1 K, Real.log ((j * W : ℕ) : ℝ)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hLpos : (1 : ℝ) ≤ (((K + c) * W : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < K + c) (by omega : 0 < W))
  have hLnonneg : 0 ≤ Real.log ((((K + c) * W : ℕ) : ℝ)) := Real.log_nonneg hLpos
  have hT_eq : T = (K : ℝ) * Real.log (W : ℝ) + ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) := by
    have hsplit : ∀ j ∈ Finset.Icc 1 K,
        Real.log ((j * W : ℕ) : ℝ) = Real.log (W : ℝ) + Real.log (j : ℝ) := by
      intro j hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : 0 < j)
      rw [Nat.cast_mul, Real.log_mul hjpos.ne' hWpos.ne', add_comm]
    rw [show T = ∑ j ∈ Finset.Icc 1 K, Real.log ((j * W : ℕ) : ℝ) from rfl,
      Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show K + 1 - 1 = K by omega, nsmul_eq_mul]
  have hmain_rew :
      T - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) =
        ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ)) := by
    rw [hT_eq, Nat.cast_mul, Real.log_mul hKpos.ne' hWpos.ne']
    ring
  have hT_approx :
      |T - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)| ≤
        Real.log ((((K + c) * W : ℕ) : ℝ)) + 1 := by
    rw [hmain_rew]
    have h1 := sum_log_nat_approx hK
    have h2 : Real.log (K : ℝ) ≤ Real.log ((((K + c) * W : ℕ) : ℝ)) := by
      apply Real.log_le_log hKpos
      have hle : K ≤ (K + c) * W := by nlinarith
      exact_mod_cast hle
    linarith
  have hlo : T - Real.log ((((K + c) * W : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) := by
    have hsub : Finset.Ico 1 K ⊆ Finset.range K := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr hj.2
    have h1 :
        ∑ j ∈ Finset.Ico 1 K, Real.log ((j * W : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.Ico 1 K, Real.log ((q₀ + j * W : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hpos : (0 : ℝ) < ((j * W : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_pos (by omega) (by omega))
      apply Real.log_le_log hpos
      exact_mod_cast (Nat.le_add_left (j * W) q₀)
    have h2 :
        ∑ j ∈ Finset.Ico 1 K, Real.log ((q₀ + j * W : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => log_nat_nonneg _
    have hTsplit :
        T = (∑ j ∈ Finset.Ico 1 K, Real.log ((j * W : ℕ) : ℝ)) +
          Real.log (((K * W : ℕ) : ℝ)) := by
      dsimp [T]
      have hIcc_eq_Ico : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIcc_eq_Ico, Finset.sum_Ico_succ_top hK]
    have hlog_le : Real.log (((K * W : ℕ) : ℝ)) ≤ Real.log ((((K + c) * W : ℕ) : ℝ)) := by
      apply Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < K) (by omega : 0 < W))
      have hle : K * W ≤ (K + c) * W := Nat.mul_le_mul_right W (Nat.le_add_right K c)
      exact_mod_cast hle
    linarith
  have hhi :
      ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) ≤
        T + (c : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) := by
    have h1 :
        ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range K, Real.log (((j + 1 + c) * W : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hpos : (0 : ℝ) < ((q₀ + j * W : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q₀ + j * W)
      apply Real.log_le_log hpos
      have hle : q₀ + j * W ≤ (j + 1 + c) * W := by nlinarith
      exact_mod_cast hle
    have h2 :
        ∑ j ∈ Finset.range K, Real.log (((j + 1 + c) * W : ℕ) : ℝ) =
          ∑ i ∈ Finset.Icc (1 + c) (K + c), Real.log ((i * W : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j + 1 + c) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - (1 + c), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    have hsub : Finset.Icc (1 + c) (K + c) ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) (K + c) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (K + c)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    have h3 :
        ∑ i ∈ Finset.Icc (1 + c) (K + c), Real.log ((i * W : ℕ) : ℝ) ≤
          T + ∑ i ∈ Finset.Icc (K + 1) (K + c), Real.log ((i * W : ℕ) : ℝ) := by
      calc
        ∑ i ∈ Finset.Icc (1 + c) (K + c), Real.log ((i * W : ℕ) : ℝ)
            ≤ ∑ i ∈ Finset.Icc 1 K ∪ Finset.Icc (K + 1) (K + c), Real.log ((i * W : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => log_nat_nonneg _
        _ = T + ∑ i ∈ Finset.Icc (K + 1) (K + c), Real.log ((i * W : ℕ) : ℝ) :=
              Finset.sum_union hdisj
    have h4 :
        ∑ i ∈ Finset.Icc (K + 1) (K + c), Real.log ((i * W : ℕ) : ℝ) ≤
          (c : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) := by
      calc
        ∑ i ∈ Finset.Icc (K + 1) (K + c), Real.log ((i * W : ℕ) : ℝ)
            ≤ ∑ _i ∈ Finset.Icc (K + 1) (K + c), Real.log ((((K + c) * W : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hi_lo : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
              have hi_hi : i ≤ K + c := (Finset.mem_Icc.mp hi).2
              apply Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega) (by omega))
              exact_mod_cast Nat.mul_le_mul_right W hi_hi
        _ = ((Finset.Icc (K + 1) (K + c)).card : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (c : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) := by
              rw [Nat.card_Icc, show K + c + 1 - (K + 1) = c by omega]
    linarith
  have hshift_abs :
      |∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) - T| ≤
        ((c + 1 : ℕ) : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) := by
    rw [abs_le, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith
  have htri :
      ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) -
          (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) =
        (∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) - T) +
          (T - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)) := by
    ring
  rw [htri]
  calc
    |(∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) - T) +
        (T - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1))|
        ≤ |∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) - T| +
            |T - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)| := abs_add_le _ _
    _ ≤ ((c + 1 : ℕ) : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) +
          (Real.log ((((K + c) * W : ℕ) : ℝ)) + 1) := add_le_add hshift_abs hT_approx
    _ = ((c + 2 : ℕ) : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) + 1 := by push_cast; ring

private lemma K_to_X_approx {W d N K : ℕ} (hW : 1 ≤ W) (hd : 1 ≤ d) (hN : 2 * (W * d) ≤ N)
    (hKlo : N / (W * d) ≤ K) (hKhi : K ≤ N / (W * d) + 1) :
    |(K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) -
        ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)| ≤
      Real.log ((N : ℝ) + 2) + 7 := by
  have hM : 0 < W * d := Nat.mul_pos (by omega) (by omega)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hMpos : (0 : ℝ) < ((W * d : ℕ) : ℝ) := by exact_mod_cast hM
  set X : ℝ := (N : ℝ) / ((W * d : ℕ) : ℝ)
  set Y : ℝ := ((N : ℝ) + 2) / (d : ℝ)
  have hXge2 : (2 : ℝ) ≤ X := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast hN
  have hdiv_lo : ((N / (W * d) : ℕ) : ℝ) ≤ X := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self N (W * d)
  have hdiv_hi : X ≤ ((N / (W * d) : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hMpos]
    have hlt : N < (N / (W * d) + 1) * (W * d) := by
      have := Nat.div_add_mod N (W * d)
      have := Nat.mod_lt N hM
      nlinarith
    have hle : (N : ℝ) ≤ (((N / (W * d) + 1) * (W * d) : ℕ) : ℝ) := by exact_mod_cast hlt.le
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hle
    linarith
  have hKloR : ((N / (W * d) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKlo
  have hKhiR : (K : ℝ) ≤ ((N / (W * d) : ℕ) : ℝ) + 1 := by exact_mod_cast hKhi
  have hKX_abs : |(K : ℝ) - X| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKWpos : (0 : ℝ) < (K : ℝ) * (W : ℝ) := mul_pos hKpos hWpos
  have hYpos : (0 : ℝ) < Y := div_pos (by positivity) hdpos
  have hY_eq : Y = (W : ℝ) * X + 2 / (d : ℝ) := by
    dsimp [X, Y]
    rw [Nat.cast_mul]
    field_simp [hWpos.ne', hdpos.ne']
  have hYge1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
    nlinarith
  have hYle : Y ≤ (N : ℝ) + 2 := div_le_self (by positivity) (by exact_mod_cast hd)
  have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg hYge1
  have hlogY_le : Real.log Y ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log hYpos hYle
  have hterm1 : |((K : ℝ) - X) * (Real.log Y - 1)| ≤ Real.log ((N : ℝ) + 2) + 1 := by
    rw [abs_mul]
    have h1 : |Real.log Y - 1| ≤ Real.log ((N : ℝ) + 2) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |(K : ℝ) - X| * |Real.log Y - 1|
          ≤ 1 * (Real.log ((N : ℝ) + 2) + 1) :=
            mul_le_mul hKX_abs h1 (abs_nonneg _) zero_le_one
      _ = Real.log ((N : ℝ) + 2) + 1 := one_mul _
  have hKW_sub_Y : |(K : ℝ) * (W : ℝ) - Y| ≤ (W : ℝ) + 2 := by
    have hrew : (K : ℝ) * (W : ℝ) - Y = (W : ℝ) * ((K : ℝ) - X) - 2 / (d : ℝ) := by
      rw [hY_eq]
      ring
    rw [hrew]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2d : 2 / (d : ℝ) ≤ 2 := div_le_self (by norm_num) hd1
    have h2d0 : 0 ≤ 2 / (d : ℝ) := by positivity
    calc
      |(W : ℝ) * ((K : ℝ) - X) - 2 / (d : ℝ)|
          ≤ |(W : ℝ) * ((K : ℝ) - X)| + |2 / (d : ℝ)| := abs_sub _ _
      _ = (W : ℝ) * |(K : ℝ) - X| + 2 / (d : ℝ) := by
            rw [abs_mul, abs_of_pos hWpos, abs_of_nonneg h2d0]
      _ ≤ (W : ℝ) * 1 + 2 := by nlinarith
      _ = (W : ℝ) + 2 := by ring
  have hKdivY : (K : ℝ) / Y ≤ 2 / (W : ℝ) := by
    rw [div_le_div_iff₀ hYpos hWpos]
    have hK2X : (K : ℝ) ≤ 2 * X := by linarith
    have hWXleY : (W : ℝ) * X ≤ Y := by
      have : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
      linarith
    nlinarith
  have hKdivKW : (K : ℝ) / ((K : ℝ) * (W : ℝ)) ≤ 2 / (W : ℝ) := by
    have : (K : ℝ) / ((K : ℝ) * (W : ℝ)) = 1 / (W : ℝ) := by field_simp [hKpos.ne', hWpos.ne']
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hWpos.le
  have h2W : (2 / (W : ℝ)) * ((W : ℝ) + 2) ≤ 6 := by
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have hrew : (2 / (W : ℝ)) * ((W : ℝ) + 2) = 2 + 4 / (W : ℝ) := by
      field_simp [hWpos.ne']
      ring
    rw [hrew]
    have : 4 / (W : ℝ) ≤ 4 := div_le_self (by norm_num) hW1
    linarith
  have hterm2 : |(K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - Real.log Y)| ≤ 6 := by
    rw [Nat.cast_mul, abs_le]
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hYpos hKWpos)
      rw [Real.log_div hYpos.ne' hKWpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hKpos.le
      have hbound :
          (K : ℝ) * (Y / ((K : ℝ) * (W : ℝ)) - 1) ≤ (2 / (W : ℝ)) * ((W : ℝ) + 2) := by
        have hrew : (K : ℝ) * (Y / ((K : ℝ) * (W : ℝ)) - 1) =
            ((K : ℝ) / ((K : ℝ) * (W : ℝ))) * (Y - (K : ℝ) * (W : ℝ)) := by
          field_simp [hKpos.ne', hWpos.ne']
        rw [hrew]
        have habs : Y - (K : ℝ) * (W : ℝ) ≤ |(K : ℝ) * (W : ℝ) - Y| := by
          rw [← abs_sub_comm]
          exact le_abs_self _
        calc
          ((K : ℝ) / ((K : ℝ) * (W : ℝ))) * (Y - (K : ℝ) * (W : ℝ))
              ≤ ((K : ℝ) / ((K : ℝ) * (W : ℝ))) * |(K : ℝ) * (W : ℝ) - Y| :=
                mul_le_mul_of_nonneg_left habs (by positivity)
          _ ≤ (2 / (W : ℝ)) * ((W : ℝ) + 2) :=
                mul_le_mul hKdivKW hKW_sub_Y (abs_nonneg _) (by positivity)
      linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hKWpos hYpos)
      rw [Real.log_div hKWpos.ne' hYpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hKpos.le
      have hbound :
          (K : ℝ) * (((K : ℝ) * (W : ℝ)) / Y - 1) ≤ (2 / (W : ℝ)) * ((W : ℝ) + 2) := by
        have hrew : (K : ℝ) * (((K : ℝ) * (W : ℝ)) / Y - 1) =
            ((K : ℝ) / Y) * ((K : ℝ) * (W : ℝ) - Y) := by
          field_simp [hYpos.ne']
        rw [hrew]
        calc
          ((K : ℝ) / Y) * ((K : ℝ) * (W : ℝ) - Y)
              ≤ ((K : ℝ) / Y) * |(K : ℝ) * (W : ℝ) - Y| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ (2 / (W : ℝ)) * ((W : ℝ) + 2) :=
                mul_le_mul hKdivY hKW_sub_Y (abs_nonneg _) (by positivity)
      linarith
  have hsplit :
      (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) - X * (Real.log Y - 1) =
        ((K : ℝ) - X) * (Real.log Y - 1) +
          (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - Real.log Y) := by
    ring
  rw [hsplit]
  calc
    |((K : ℝ) - X) * (Real.log Y - 1) +
        (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - Real.log Y)|
        ≤ |((K : ℝ) - X) * (Real.log Y - 1)| +
            |(K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - Real.log Y)| := abs_add_le _ _
    _ ≤ (Real.log ((N : ℝ) + 2) + 1) + 6 := add_le_add hterm1 hterm2
    _ = Real.log ((N : ℝ) + 2) + 7 := by ring

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) hexp.le

private lemma moebius_abs_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  have h : |μ d| ≤ (1 : ℤ) := by
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  exact_mod_cast h

private lemma eventually_em_bound (W c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((W.totient : ℝ) / (N : ℝ)) *
        (((c + 13 : ℕ) : ℝ) * (((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) ^ 2) *
          Real.log (((N + (c + 1) * W + 2 : ℕ) : ℝ))) < ε := by
  set C : ℕ := (c + 1) * W
  set K : ℝ := (W.totient : ℝ) * ((c + 13 : ℕ) : ℝ) + 1
  have hKpos : 0 < K := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (1 * (((N + C : ℕ) : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => Nat.le_add_right N C) tendsto_id)).atTop_add
        tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 ((ε / K) ^ 2 / 32) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop (C + 3)] with N hN hge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log (((N + C : ℕ) : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + C + 2))
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy1 : 1 ≤ y := by
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hy4 : (y + 1) ^ 4 ≤ 16 * N := by
    have hy2 : y ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : y + 1 ≤ 2 * y := by omega
    have h2 : (y + 1) ^ 4 ≤ (2 * y) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
    have h4 : (y ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hy2 2
    nlinarith
  have hy4R : (((y + 1 : ℕ) : ℝ) ^ 4) ≤ 16 * (N : ℝ) := by exact_mod_cast hy4
  have hN2 : ((N + C : ℕ) : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (by omega : N + C + 2 ≤ 2 * N)
  have hdiv : (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (((N + C : ℕ) : ℝ) + 2) <
      (ε / K) ^ 2 / 32 := by
    simpa only [one_mul, add_zero] using hN
  have hpow2 :
      ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2) <
        (ε / K) ^ 2 := by
    have hstep1 :
        ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2) ≤
          16 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) := by
      have hnum : (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 ≤
          (16 * (N : ℝ)) * (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hy4R (by positivity)
      calc
        ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2)
            = (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ) ^ 2 := by
              ring
        _ ≤ 16 * (N : ℝ) * (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = 16 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) := by
              field_simp [hNpos.ne']
    have hstep2 :
        16 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) ≤
          32 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (((N + C : ℕ) : ℝ) + 2)) := by
      have hle : (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (2 * (N : ℝ)) ≤
          (Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (((N + C : ℕ) : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN2
      have : 16 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) =
          32 * ((Real.log (((N + C : ℕ) : ℝ) + 2)) ^ 2 / (2 * (N : ℝ))) := by ring
      rw [this]
      linarith
    linarith
  have hlt1 : ((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ) < ε / K :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow2
  have hKge : (W.totient : ℝ) * ((c + 13 : ℕ) : ℝ) ≤ K := by dsimp [K]; linarith
  have hcast : (((N + (c + 1) * W + 2 : ℕ) : ℝ)) = ((N + C : ℕ) : ℝ) + 2 := by
    dsimp [C]
    push_cast
    ring
  rw [hcast]
  have hrew :
      ((W.totient : ℝ) / (N : ℝ)) *
          (((c + 13 : ℕ) : ℝ) * (((y + 1 : ℕ) : ℝ) ^ 2) * Real.log (((N + C : ℕ) : ℝ) + 2)) =
        ((W.totient : ℝ) * ((c + 13 : ℕ) : ℝ)) *
          (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ)) := by
    ring
  rw [hrew]
  calc
    ((W.totient : ℝ) * ((c + 13 : ℕ) : ℝ)) *
        (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ))
        ≤ K * (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + C : ℕ) : ℝ) + 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hKge (by positivity)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt1 hKpos
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

private lemma eventually_two_W_U_le (W : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 * W * (Nat.sqrt (Nat.sqrt N) + 1) ≤ N := by
  filter_upwards [eventually_ge_atTop (16 * (2 * W) ^ 4 + 3)] with N hN
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy1 : 1 ≤ y := by
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hy4 : (y + 1) ^ 4 ≤ 16 * N := by
    have hy2 : y ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : y + 1 ≤ 2 * y := by omega
    have h2 : (y + 1) ^ 4 ≤ (2 * y) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
    have h4 : (y ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hy2 2
    nlinarith
  have hpow4 : (2 * W * (y + 1)) ^ 4 ≤ N ^ 4 := by
    have h1 : (2 * W * (y + 1)) ^ 4 = (2 * W) ^ 4 * (y + 1) ^ 4 := by ring
    rw [h1]
    have h2 : (2 * W) ^ 4 * (y + 1) ^ 4 ≤ (2 * W) ^ 4 * (16 * N) :=
      Nat.mul_le_mul_left _ hy4
    have h3 : 16 * (2 * W) ^ 4 ≤ N ^ 3 := by
      have hN1 : 1 ≤ N := by omega
      have hNsq : N ≤ N * N := Nat.le_mul_self N
      have hNle : N ≤ N ^ 3 := by
        have : N ^ 3 = N * (N * N) := by ring
        nlinarith
      omega
    have h4 : (2 * W) ^ 4 * (16 * N) = (16 * (2 * W) ^ 4) * N := by ring
    have h5 : (16 * (2 * W) ^ 4) * N ≤ N ^ 3 * N := Nat.mul_le_mul_right N h3
    have h6 : N ^ 3 * N = N ^ 4 := by ring
    omega
  by_contra hlt
  have hlt' : N < 2 * W * (y + 1) := Nat.lt_of_not_ge hlt
  have : N ^ 4 < (2 * W * (y + 1)) ^ 4 := Nat.pow_lt_pow_left hlt' (by norm_num)
  omega

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro k m _ _ _ _ i₁ ε hε
  filter_upwards with s
  intro W r _
  have hWpos : 0 < W := by
    dsimp [W]
    apply Nat.mul_pos (by norm_num)
    exact Finset.prod_pos fun q _ => lt_of_lt_of_le (by norm_num) q.2.2
  set c : ℕ := m i₁
  filter_upwards [eventually_em_bound W c ε hε, eventually_two_W_U_le W,
      eventually_ge_atTop (c + 3)] with N hbound h2WU hNge
  set U : ℕ := Nat.sqrt (Nat.sqrt N) + 1
  set S : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D : Finset ℕ := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set L : ℝ := Real.log (((N + (c + 1) * W + 2 : ℕ) : ℝ))
  have hLge1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ (((N + (c + 1) * W + 2 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 3 ≤ N + (c + 1) * W + 2)
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) h3)
  have hLnonneg : 0 ≤ L := by linarith
  have hU_le_N : U ≤ N := by nlinarith
  have hper_d : ∀ d ∈ D,
      |(μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
          ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ (n + c)),
            Real.log ((n + c) / d : ℕ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))| ≤
        ((c + 13 : ℕ) : ℝ) * (U : ℝ) * L := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hcop : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
    have hMpos : 0 < W * d := Nat.mul_pos hWpos (by omega)
    have h2MN : 2 * (W * d) ≤ N := by nlinarith
    obtain ⟨a, ha⟩ := crt_residue (c := c) hcop r
    set B : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod (W * d)) = a)
    set A : Finset ℕ := S.filter (fun n => U < n + c ∧ d ∣ (n + c))
    have hA_sub_B : A ⊆ B := by
      intro n hn
      simp only [A, S, B, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, (ha n).mp ⟨hn.1.2, hn.2.2⟩⟩
    have hdiff_sub : B \ A ⊆ (Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * d)) = a) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      simp only [B, A, S, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      have hcond := (ha n).mpr hn.1.2
      have hnot : ¬ (U < n + c) := by
        intro hgt
        exact hn.2 ⟨⟨hn.1.1, hcond.1⟩, hgt, hcond.2⟩
      exact ⟨⟨hn.1.1.1, by omega⟩, hn.1.2⟩
    have htrunc :
        |∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ) -
            ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)| ≤
          ((U : ℝ) / (d : ℝ) + 1) * L := by
      have hsplit_sum :
          ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ) =
            (∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) +
              ∑ n ∈ B \ A, Real.log (((n + c) / d : ℕ) : ℝ) :=
        (Finset.sum_sdiff hA_sub_B).symm.trans (add_comm _ _)
      have hdiff_nonneg : 0 ≤ ∑ n ∈ B \ A, Real.log (((n + c) / d : ℕ) : ℝ) :=
        Finset.sum_nonneg fun n _ => log_nat_nonneg _
      have hrew :
          |∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ) -
              ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)| =
            ∑ n ∈ B \ A, Real.log (((n + c) / d : ℕ) : ℝ) := by
        rw [hsplit_sum, sub_add_cancel_left, abs_neg, abs_of_nonneg hdiff_nonneg]
      rw [hrew]
      have hterm_le : ∀ n ∈ B \ A, Real.log (((n + c) / d : ℕ) : ℝ) ≤ L := by
        intro n hn
        have hnU : n ≤ U := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hdiff_sub hn)).1).2
        have hle : (n + c) / d ≤ N + (c + 1) * W + 2 := by
          have hdiv := Nat.div_le_self (n + c) d
          have hcW : c ≤ (c + 1) * W := by nlinarith
          omega
        rcases Nat.eq_zero_or_pos ((n + c) / d) with h0 | hpos
        · simp [h0, hLnonneg]
        · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
      have hcard_le : ((B \ A).card : ℝ) ≤ (U : ℝ) / (d : ℝ) + 1 := by
        have hc1 : (B \ A).card ≤ ((Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * d)) = a)).card :=
          Finset.card_le_card hdiff_sub
        have hc2 : ((Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * d)) = a)).card ≤ U / (W * d) + 1 :=
          card_Ioc_zmod_le hMpos a U
        have hc3 : U / (W * d) ≤ U / d :=
          Nat.div_le_div_left (Nat.le_mul_of_pos_left d hWpos) (by omega)
        have hc4 : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
          exact_mod_cast Nat.div_mul_le_self U d
        have hc123 : ((B \ A).card : ℝ) ≤ ((U / d : ℕ) : ℝ) + 1 := by
          exact_mod_cast (hc1.trans (hc2.trans (Nat.add_le_add_right hc3 1)))
        linarith
      calc
        ∑ n ∈ B \ A, Real.log (((n + c) / d : ℕ) : ℝ)
            ≤ ∑ _n ∈ B \ A, L := Finset.sum_le_sum hterm_le
        _ = ((B \ A).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((U : ℝ) / (d : ℝ) + 1) * L := mul_le_mul_of_nonneg_right hcard_le hLnonneg
    obtain ⟨b, K, hb1, hbM, hba, hKlo, hKhi, hB_eq, hinj⟩ :=
      filter_Ioc_zmod_eq_image hMpos (by omega : W * d ≤ N) a
    have hK1 : 1 ≤ K := by
      have : 2 ≤ N / (W * d) := (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
      omega
    have hdb : d ∣ (b + c) := ((ha b).mpr hba).2
    set q₀ : ℕ := (b + c) / d
    have hq₀_mul : q₀ * d = b + c := Nat.div_mul_cancel hdb
    have hq1 : 1 ≤ q₀ := by
      rw [Nat.one_le_iff_ne_zero]
      intro hq0
      rw [hq0, zero_mul] at hq₀_mul
      omega
    have hqhi : q₀ ≤ W + c := by
      have h1 : q₀ * d ≤ (W + c) * d := by nlinarith
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hB_sum :
        ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ) =
          ∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) := by
      rw [show B = (Finset.range K).image (fun j => b + j * (W * d)) from hB_eq,
        Finset.sum_image (fun x _ y _ h => hinj h)]
      apply Finset.sum_congr rfl
      intro j _
      have hdiv_eq : (b + j * (W * d) + c) / d = q₀ + j * W := by
        have hrew : b + j * (W * d) + c = (q₀ + j * W) * d := by
          calc
            b + j * (W * d) + c = (b + c) + j * (W * d) := by ring
            _ = q₀ * d + j * (W * d) := by rw [← hq₀_mul]
            _ = (q₀ + j * W) * d := by ring
        rw [hrew, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv_eq]
    have hKW_le : (K + c) * W ≤ N + (c + 1) * W + 2 := by
      have hK_le : K * (W * d) ≤ N + W * d := by
        have := Nat.div_mul_le_self N (W * d)
        nlinarith
      have hKW_d : K * W ≤ N + W := by
        have : (K * W) * d ≤ (N + W) * d := by nlinarith
        exact Nat.le_of_mul_le_mul_right this (by omega)
      nlinarith
    have hlogKW_le : Real.log ((((K + c) * W : ℕ) : ℝ)) ≤ L := by
      apply Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < K + c) hWpos)
      exact_mod_cast hKW_le
    have hap_err :
        |∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ) -
            (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)| ≤
          ((c + 2 : ℕ) : ℝ) * L + 1 := by
      rw [hB_sum]
      calc
        |∑ j ∈ Finset.range K, Real.log ((q₀ + j * W : ℕ) : ℝ) -
            (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)|
            ≤ ((c + 2 : ℕ) : ℝ) * Real.log ((((K + c) * W : ℕ) : ℝ)) + 1 :=
              sum_log_ap_approx hWpos hK1 hq1 hqhi
        _ ≤ ((c + 2 : ℕ) : ℝ) * L + 1 := by
              gcongr
    have hKX_err :
        |(K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)| ≤
          L + 7 := by
      have h1 := K_to_X_approx hWpos hd1 h2MN hKlo hKhi
      have hlogN2 : Real.log ((N : ℝ) + 2) ≤ L := by
        apply Real.log_le_log (by positivity)
        have : N + 2 ≤ N + (c + 1) * W + 2 := by omega
        exact_mod_cast this
      linarith
    have hinner :
        |(∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)| ≤
          ((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ)) * L := by
      have hrew :
          (∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) -
              ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1) =
            ((∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) -
              ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)) +
            (((∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)) -
              (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)) +
              ((K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) -
                ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))) := by
        ring
      rw [hrew]
      have htri1 := abs_add_le
        ((∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) - ∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ))
        (((∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)) - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1)) +
          ((K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)))
      have htri2 := abs_add_le
        ((∑ n ∈ B, Real.log (((n + c) / d : ℕ) : ℝ)) - (K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1))
        ((K : ℝ) * (Real.log (((K * W : ℕ) : ℝ)) - 1) -
          ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))
      have hcast2 : ((c + 2 : ℕ) : ℝ) = (c : ℝ) + 2 := by push_cast; ring
      have hcast12 : ((c + 12 : ℕ) : ℝ) = (c : ℝ) + 12 := by push_cast; ring
      rw [hcast2] at hap_err
      rw [hcast12]
      nlinarith
    have hdtot_abs : |(d : ℝ) / (d.totient : ℝ) - 1| ≤ (d : ℝ) := by
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have htot_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have hge1 : 1 ≤ (d : ℝ) / (d.totient : ℝ) := (one_le_div htot_pos).mpr htot_le
      have hled : (d : ℝ) / (d.totient : ℝ) ≤ (d : ℝ) := div_le_self (by positivity) htot_ge1
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hcoeff : |(μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1)| ≤ (d : ℝ) := by
      rw [abs_mul]
      calc
        |(μ d : ℝ)| * |(d : ℝ) / (d.totient : ℝ) - 1|
            ≤ 1 * (d : ℝ) := mul_le_mul (moebius_abs_le_one d) hdtot_abs (abs_nonneg _) zero_le_one
        _ = (d : ℝ) := one_mul _
    have hd_mul :
        (d : ℝ) * (((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ)) * L) ≤
          ((c + 13 : ℕ) : ℝ) * (U : ℝ) * L := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdUR : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hdU
      have h1 : (d : ℝ) * ((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ)) =
          (U : ℝ) + ((c + 12 : ℕ) : ℝ) * (d : ℝ) := by
        field_simp [hdpos.ne']
      have h2 : (U : ℝ) + ((c + 12 : ℕ) : ℝ) * (d : ℝ) ≤ ((c + 13 : ℕ) : ℝ) * (U : ℝ) := by
        push_cast
        nlinarith
      calc
        (d : ℝ) * (((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ)) * L)
            = ((d : ℝ) * ((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ))) * L := by ring
        _ = ((U : ℝ) + ((c + 12 : ℕ) : ℝ) * (d : ℝ)) * L := by rw [h1]
        _ ≤ (((c + 13 : ℕ) : ℝ) * (U : ℝ)) * L := mul_le_mul_of_nonneg_right h2 hLnonneg
        _ = ((c + 13 : ℕ) : ℝ) * (U : ℝ) * L := by ring
    rw [abs_mul]
    calc
      |(μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1)| *
          |(∑ n ∈ A, Real.log (((n + c) / d : ℕ) : ℝ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1)|
          ≤ (d : ℝ) * (((U : ℝ) / (d : ℝ) + ((c + 12 : ℕ) : ℝ)) * L) :=
            mul_le_mul hcoeff hinner (abs_nonneg _) (by positivity)
      _ ≤ ((c + 13 : ℕ) : ℝ) * (U : ℝ) * L := hd_mul
  have hDcard : (D.card : ℝ) ≤ (U : ℝ) := by
    have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 U).card = U := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast (h1.trans_eq h2)
  have hsum_le :
      |∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
          ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ (n + c)),
            Real.log ((n + c) / d : ℕ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))| ≤
        ((c + 13 : ℕ) : ℝ) * ((U : ℝ) ^ 2) * L := by
    calc
      |∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
          ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ (n + c)),
            Real.log ((n + c) / d : ℕ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))|
          ≤ ∑ d ∈ D, |(μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
              ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ (n + c)),
                Real.log ((n + c) / d : ℕ)) -
                ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
                  (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D, ((c + 13 : ℕ) : ℝ) * (U : ℝ) * L := Finset.sum_le_sum hper_d
      _ = (D.card : ℝ) * (((c + 13 : ℕ) : ℝ) * (U : ℝ) * L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * (((c + 13 : ℕ) : ℝ) * (U : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = ((c + 13 : ℕ) : ℝ) * ((U : ℝ) ^ 2) * L := by ring
  dsimp only
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (W.totient : ℝ) / (N : ℝ))]
  calc
    ((W.totient : ℝ) / (N : ℝ)) *
        |∑ d ∈ D, (μ d : ℝ) * ((d : ℝ) / (d.totient : ℝ) - 1) *
          ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ (n + c)),
            Real.log ((n + c) / d : ℕ)) -
            ((N : ℝ) / ((W * d : ℕ) : ℝ)) *
              (Real.log (((N : ℝ) + 2) / (d : ℝ)) - 1))|
        ≤ ((W.totient : ℝ) / (N : ℝ)) * (((c + 13 : ℕ) : ℝ) * ((U : ℝ) ^ 2) * L) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ < ε := hbound

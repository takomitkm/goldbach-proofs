import Mathlib
import Verify6613
import Verify6628Defs

/-!
# Verification for Discussion #6628

Separate, independently stated kernel checks for:
* (A1) `Cut_c584c0ea ↔ UniformFreyUpper` (JA-0061).
* (A2) `Goldbach6613.CutPremise ↔ Goldbach6613.WeakAbc` (e91f4e17 ⇔ JA-0059),
  by direct import of the verified theorem from `Verify6613.lean`.
* (B) The three related 15/8 tasks (771ba4f4, 000deb7c, 3020e22b) are pairwise
  equivalent. These are kernel-checked equivalences, not textual identity or
  definitional equality.

`#print axioms` records the axiom footprint of every equivalence.
-/

namespace Goldbach6628

private lemma prod_id_pos (n : ℕ) : 0 < n.primeFactors.prod id := by
  rw [show n.primeFactors.prod id = UniqueFactorizationMonoid.radical n by
    rw [Nat.radical_eq_prod_primeFactors]; rfl]
  exact Nat.radical_pos n

private lemma prod_id_ge_one (n : ℕ) : 1 ≤ n.primeFactors.prod id := prod_id_pos n

private lemma coeff_ge_one (l : ℕ) (hl : Nat.Prime l) (hl7 : 7 ≤ l) :
    (1 : ℝ) + (4 : ℝ) * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1)) ≥ 1 := by
  have hlR : (7 : ℝ) ≤ l := by exact_mod_cast hl7
  have hden : (0 : ℝ) < ((l : ℝ) - 3) * ((l : ℝ) + 1) := by nlinarith
  have hnum : (0 : ℝ) ≤ (4 : ℝ) * (l : ℝ) := by positivity
  have hfrac : 0 ≤ (4 : ℝ) * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1)) := div_nonneg hnum hden.le
  linarith

private lemma H_le_log_four_add (a b : ℕ) (ha_nat : 0 < a) :
    Real.log ((16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2)) / 2
      ≤ Real.log 4 + Real.log ((a : ℝ) + b) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  have hab : (0 : ℝ) ≤ (a : ℝ) * b := mul_nonneg ha hb
  have hquad : (a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2 ≤ ((a : ℝ) + b) ^ 2 := by
    nlinarith
  have hpos4 : (0 : ℝ) < 4 := by norm_num
  have hpos16 : (0 : ℝ) < 16 := by norm_num
  have hsumpos0 : (0 : ℝ) < (a : ℝ) + b := by
    have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_nat
    linarith
  have hquadpos : (0 : ℝ) < (a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) + b)]
  have hleftpos : (0 : ℝ) < (16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2) :=
    mul_pos hpos16 hquadpos
  have hle : (16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2)
      ≤ (4 * ((a : ℝ) + b)) ^ 2 := by
    nlinarith
  have htargetpos : (0 : ℝ) < (4 * ((a : ℝ) + b)) ^ 2 := lt_of_lt_of_le hleftpos hle
  have hlog := Real.log_le_log hleftpos hle
  have hsumpos : (0 : ℝ) < (a : ℝ) + b := by
    have hsq : (0 : ℝ) < (4 * ((a : ℝ) + b)) ^ 2 := htargetpos
    have h4ne : (4 : ℝ) ≠ 0 := by norm_num
    by_contra hnot
    have hle0 : (a : ℝ) + b ≤ 0 := le_of_not_gt hnot
    have hsum0 : (a : ℝ) + b = 0 := by linarith
    rw [hsum0] at hsq
    norm_num at hsq
  rw [show (4 * ((a : ℝ) + b)) ^ 2 = (4 * ((a : ℝ) + b)) * (4 * ((a : ℝ) + b)) by ring,
    Real.log_mul (mul_ne_zero (ne_of_gt hpos4) (ne_of_gt hsumpos))
      (mul_ne_zero (ne_of_gt hpos4) (ne_of_gt hsumpos))] at hlog
  have hlog4 : Real.log (4 : ℝ) = Real.log ((4 : ℝ) * 4) / 2 := by
    rw [Real.log_mul (ne_of_gt hpos4) (ne_of_gt hpos4)]
    ring
  have hlog_rhs : Real.log (4 * ((a : ℝ) + b)) + Real.log (4 * ((a : ℝ) + b))
      = Real.log (16 : ℝ) + 2 * Real.log ((a : ℝ) + b) := by
    rw [show (4 * ((a : ℝ) + b)) = (4 : ℝ) * ((a : ℝ) + b) by ring]
    rw [Real.log_mul (ne_of_gt hpos4) (ne_of_gt hsumpos)]
    have h16 : (16 : ℝ) = 4 * 4 := by norm_num
    rw [h16, Real.log_mul (ne_of_gt hpos4) (ne_of_gt hpos4)]
    ring
  rw [hlog_rhs] at hlog
  rw [hlog4]
  nlinarith

/-- c584c0ea ⇒ JA-0061: drop the `rad < a+b` hypothesis and absorb the complement at
exponent 1 (which is ≤ c_ℓ since c_ℓ ≥ 1). -/
theorem cut_c584_implies_uniform : Cut_c584c0ea → UniformFreyUpper := by
  intro hC
  unfold Cut_c584c0ea at hC
  unfold UniformFreyUpper
  dsimp only
  intro l hl hl7
  obtain ⟨K_t, hK_t⟩ := hC l (by omega) hl hl7
  let c : ℝ := (1 : ℝ) + (4 : ℝ) * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))
  refine ⟨max K_t (Real.log 4), ?_⟩
  intro a b ha hb hcop
  have hc1 : 1 ≤ c := coeff_ge_one l hl hl7
  set R : ℕ := (a * b * (a + b)).primeFactors.prod id with hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast prod_id_ge_one _
  by_cases hzone : R < a + b
  · have h := hK_t a b ha hb hcop (by simpa [hR] using hzone)
    change Real.log ((16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2)) / 2
      ≤ c * Real.log (R : ℝ) + K_t at h
    calc Real.log ((16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2)) / 2
        ≤ c * Real.log (R : ℝ) + K_t := h
      _ ≤ c * Real.log (R : ℝ) + max K_t (Real.log 4) := by linarith [le_max_left K_t (Real.log 4)]
  · have hge : a + b ≤ R := by simpa [hR] using Nat.le_of_not_gt hzone
    have hlogsum_le : Real.log ((a : ℝ) + b) ≤ Real.log (R : ℝ) := by
      apply Real.log_le_log
      · positivity
      · exact_mod_cast hge
    have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
    have hlog_le_c : Real.log (R : ℝ) ≤ c * Real.log (R : ℝ) := by
      have := mul_le_mul_of_nonneg_right hc1 hlogR_nonneg
      linarith
    calc Real.log ((16 : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2)) / 2
        ≤ Real.log 4 + Real.log ((a : ℝ) + b) := H_le_log_four_add a b ha
      _ ≤ Real.log (R : ℝ) + max K_t (Real.log 4) := by linarith [le_max_right K_t (Real.log 4)]
      _ ≤ c * Real.log (R : ℝ) + max K_t (Real.log 4) := by linarith

/-- JA-0061 ⇒ c584c0ea: hypothesis restriction (∀ over fewer pairs). -/
theorem uniform_implies_cut_c584 : UniformFreyUpper → Cut_c584c0ea := by
  intro hU
  unfold UniformFreyUpper at hU
  dsimp only at hU
  unfold Cut_c584c0ea
  intro l h6l hl hl7
  obtain ⟨K, hK⟩ := hU l hl hl7
  refine ⟨K, ?_⟩
  intro a b ha hb hcop _hzone
  exact hK a b ha hb hcop

theorem equivalence_c584_uniform : Cut_c584c0ea ↔ UniformFreyUpper :=
  ⟨cut_c584_implies_uniform, uniform_implies_cut_c584⟩

/-- e91f4e17 ⇔ JA-0059 (JA-0059 was proved in #6613's verification). -/
theorem equivalence_e91f_weakabc : Goldbach6613.CutPremise ↔ Goldbach6613.WeakAbc :=
  Goldbach6613.equivalence.symm

/-- (B) 000deb7c ⇔ 771ba4f4 (exact 15-char positivity conjunct). -/
theorem equiv_771_000 : Cut_771ba4f4 ↔ Cut_000deb7c := by
  constructor
  · intro h
    rcases h with ⟨x1, hx1⟩
    refine ⟨max x1 1, ?_⟩
    intro a b ha hb hcop h7 h8 hsum
    have h' := hx1 a b ha hb hcop h7 h8 hsum
    refine ⟨?_, by linarith [le_max_right x1 1]⟩
    rw [← Nat.cast_add] at h'
    calc Real.log ↑(a + b)
        ≤ (15 / 8 : ℝ) * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + x1 := h'
      _ ≤ (15 / 8 : ℝ) * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + max x1 1 := by
        linarith [le_max_left x1 1]
  · intro h
    rcases h with ⟨x1, hx1⟩
    exact ⟨x1, fun a b ha hb hcop h7 h8 hsum => (hx1 a b ha hb hcop h7 h8 hsum).1⟩

/-- (B) 3020e22b ⇔ 771ba4f4 (division-log encoding of the same bound). -/
theorem equiv_771_3020 : Cut_771ba4f4 ↔ Cut_3020e22b := by
  constructor
  · intro h
    rcases h with ⟨x1, hx1⟩
    let x1' := max x1 1
    refine ⟨x1', ?_⟩
    intro a b ha hb hcop h7 h8 hsum
    set R : ℕ := (a * b * (a + b)).primeFactors.prod id with hR
    have hRpos_nat : 0 < R := prod_id_pos _
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos_nat
    have hRpowpos : (0 : ℝ) < (R : ℝ) ^ (15 / 8 : ℝ) :=
      Real.rpow_pos_of_pos hRpos _
    have hsumpos : (0 : ℝ) < (a : ℝ) + b := by positivity
    have h' := hx1 a b ha hb hcop h7 h8 hsum
    have h'' : Real.log ((a : ℝ) + b) ≤ (15 / 8 : ℝ) * Real.log (R : ℝ) + x1 := by
      simpa [hR, Nat.cast_add] using h'
    refine ⟨?_, by linarith [le_max_right x1 1]⟩
    have hdivlog : Real.log (↑(a + b) / (R : ℝ) ^ (15 / 8 : ℝ))
        = Real.log ↑(a + b) - (15 / 8 : ℝ) * Real.log (R : ℝ) := by
      rw [Real.log_div (by intro hzero; have hnat : a + b ≠ 0 := by omega; exact_mod_cast hnat) (ne_of_gt hRpowpos),
        Real.log_rpow hRpos]
    change Real.log (↑(a + b) / (R : ℝ) ^ (15 / 8 : ℝ)) ≤ x1'
    rw [hdivlog]
    dsimp [x1']
    linarith [h'', le_max_left x1 1]
  · intro h
    rcases h with ⟨x1, hx1⟩
    refine ⟨x1, ?_⟩
    intro a b ha hb hcop h7 h8 hsum
    set R : ℕ := (a * b * (a + b)).primeFactors.prod id with hR
    have hRpos_nat : 0 < R := prod_id_pos _
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos_nat
    have hRpowpos : (0 : ℝ) < (R : ℝ) ^ (15 / 8 : ℝ) :=
      Real.rpow_pos_of_pos hRpos _
    have hsumpos : (0 : ℝ) < (a : ℝ) + b := by positivity
    have h' := (hx1 a b ha hb hcop h7 h8 hsum).1
    have hdivlog : Real.log (↑(a + b) / (R : ℝ) ^ (15 / 8 : ℝ))
        = Real.log ↑(a + b) - (15 / 8 : ℝ) * Real.log (R : ℝ) := by
      rw [Real.log_div (by intro hzero; have hnat : a + b ≠ 0 := by omega; exact_mod_cast hnat) (ne_of_gt hRpowpos),
        Real.log_rpow hRpos]
    rw [hR] at hdivlog
    rw [hdivlog] at h'
    linarith

theorem equiv_000_3020 : Cut_000deb7c ↔ Cut_3020e22b :=
  equiv_771_000.symm.trans equiv_771_3020

#print axioms equivalence_c584_uniform
#print axioms equivalence_e91f_weakabc
#print axioms equiv_771_000
#print axioms equiv_771_3020
#print axioms equiv_000_3020

end Goldbach6628

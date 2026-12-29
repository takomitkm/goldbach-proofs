import Mathlib

/-!
# Verification for Discussion #6613

Statements copied verbatim from:
* `research/problems/joshi-abc/routes/07-global-heights/tasks/L-joshi-abc-weak-abc.json`
  (JA-0059, weak abc), upstream main.
* The platform claim receipt for `L-joshi-abc-cut-e91f4e1792eeb07d827f4ddc` (field `statement`).

The two theorems below prove the two directions of the equivalence.
`#print axioms` shows the axiom footprint (expected: propext, Classical.choice,
Quot.sound only).
-/

namespace Goldbach6613

/-- JA-0059 (weak abc), verbatim from the catalogue task JSON. -/
def WeakAbc : Prop :=
  let rad := fun (n : ℕ) => n.primeFactors.prod id
  let h := fun (a b : ℕ) => Real.log ((a:ℝ)+b)
  let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b)))
  ∃ B C : ℝ, 1 < B ∧ ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → h a b ≤ B*r a b+C

/-- Cut premise `L-joshi-abc-cut-e91f4e1792eeb07d827f4ddc`, verbatim from the receipt statement. -/
def CutPremise : Prop :=
  ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ),
    (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
    (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 →
    (x4 * x5 * (x4 + x5)).primeFactors.prod id ^ (2 : ℕ) < x4 + x5 →
    ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1

private lemma prod_id_eq_radical (n : ℕ) : n.primeFactors.prod id = UniqueFactorizationMonoid.radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

private lemma one_le_prod_id (n : ℕ) : 1 ≤ n.primeFactors.prod id := by
  rw [prod_id_eq_radical]
  exact Nat.radical_pos n

private lemma two_le_prod_id {n : ℕ} (h : 2 ≤ n) : 2 ≤ n.primeFactors.prod id := by
  rw [prod_id_eq_radical]
  exact Nat.two_le_radical_iff.mpr h

/-- JA-0059 ⇒ cut premise. -/
theorem weak_implies_cut : WeakAbc → CutPremise := by
  intro hW
  unfold WeakAbc at hW
  dsimp only at hW
  rcases hW with ⟨B0, C0, hB0, hbound⟩
  refine ⟨max B0 2, Real.exp C0, lt_of_lt_of_le hB0 (le_max_left B0 2), Real.exp_pos C0, 0, ?_⟩
  intro a b ha hlt hcop _ hrad hrad2
  have hb : 0 < b := lt_trans ha hlt
  set R : ℕ := (a * b * (a + b)).primeFactors.prod id with hR
  have hR1nat : 1 ≤ R := one_le_prod_id _
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1nat
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
  have h1 := hbound a b ha hb hcop
  have h2 : B0 * Real.log (R : ℝ) ≤ max B0 2 * Real.log (R : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left B0 2) hlogR
  have h3 : Real.log ((a : ℝ) + b) ≤ max B0 2 * Real.log (R : ℝ) + C0 := by linarith
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (a : ℝ) + b := by linarith
  have h4 : (a : ℝ) + b ≤ Real.exp (max B0 2 * Real.log (R : ℝ) + C0) := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr h3
  have h5 : Real.exp (max B0 2 * Real.log (R : ℝ) + C0)
      = Real.exp C0 * (R : ℝ) ^ (max B0 2) := by
    rw [Real.exp_add, mul_comm (Real.exp (max B0 2 * Real.log (R : ℝ))) (Real.exp C0)]
    congr 1
    rw [Real.rpow_def_of_pos hRpos, mul_comm (max B0 2) (Real.log (R : ℝ))]
  calc (a : ℝ) + b ≤ Real.exp (max B0 2 * Real.log (R : ℝ) + C0) := h4
    _ = Real.exp C0 * (R : ℝ) ^ (max B0 2) := h5

/-- Cut premise ⇒ JA-0059. -/
theorem cut_implies_weak : CutPremise → WeakAbc := by
  intro hC
  unfold CutPremise at hC
  rcases hC with ⟨x1, x2, hx1, hx2, x3, H⟩
  set B : ℝ := max x1 2 with hB
  set K : ℝ := max x2 (max 1 (x3 : ℝ)) with hK
  have hB1 : 1 < B := by rw [hB]; exact lt_of_lt_of_le hx1 (le_max_left x1 2)
  have hB2 : (2 : ℝ) ≤ B := by rw [hB]; exact le_max_right x1 2
  have hx1B : x1 ≤ B := by rw [hB]; exact le_max_left x1 2
  have hKx2 : x2 ≤ K := by rw [hK]; exact le_max_left _ _
  have hKx3 : (x3 : ℝ) ≤ K := by
    rw [hK]; exact le_trans (le_max_right 1 (x3 : ℝ)) (le_max_right x2 _)
  have hK1 : 1 ≤ K := by
    rw [hK]; exact le_trans (le_max_left 1 (x3 : ℝ)) (le_max_right x2 _)
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK1
  unfold WeakAbc
  dsimp only
  refine ⟨B, Real.log K, hB1, ?_⟩
  intro a b ha hb hcop
  have key : (a : ℝ) + b ≤ K * (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) ^ B := by
    set R : ℕ := (a * b * (a + b)).primeFactors.prod id with hR
    have hR1nat : 1 ≤ R := one_le_prod_id _
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1nat
    have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
    have hRB1 : (1 : ℝ) ≤ (R : ℝ) ^ B := Real.one_le_rpow hR1 (le_of_lt (lt_trans one_pos hB1))
    by_cases hsmall : a + b < x3
    · calc (a : ℝ) + b ≤ (x3 : ℝ) := by exact_mod_cast Nat.le_of_lt hsmall
        _ ≤ K := hKx3
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * (R : ℝ) ^ B := mul_le_mul_of_nonneg_left hRB1 (le_of_lt hKpos)
    · have hx3le : x3 ≤ a + b := Nat.le_of_not_lt hsmall
      by_cases hge : (a : ℝ) + b ≤ (R : ℝ) ^ (2 : ℕ)
      · have h2 : (R : ℝ) ^ (2 : ℕ) ≤ (R : ℝ) ^ B := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hR1 hB2
        calc (a : ℝ) + b ≤ (R : ℝ) ^ (2 : ℕ) := hge
          _ ≤ (R : ℝ) ^ B := h2
          _ = 1 * (R : ℝ) ^ B := (one_mul _).symm
          _ ≤ K * (R : ℝ) ^ B :=
              mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg (le_of_lt hRpos) B)
      · have hR2lt : (R : ℝ) ^ (2 : ℕ) < (a : ℝ) + b := lt_of_not_ge hge
        have hne : a ≠ b := by
          intro hab
          have ha1 : a = 1 := by
            have h2 : Nat.Coprime a a := by rw [hab] at hcop; exact hcop
            simpa [Nat.Coprime] using h2
          have hb1 : b = 1 := by rw [← hab]; exact ha1
          have h2n : 2 ≤ a * b * (a + b) := by rw [ha1, hb1]; norm_num
          have hR2 : 2 ≤ R := two_le_prod_id h2n
          have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
          have hab2 : (a : ℝ) + b = 2 := by rw [ha1, hb1]; norm_num
          nlinarith [hR2lt, hR2', hab2]
        have hRle2 : (R : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by nlinarith [hR1, hRpos]
        have hRlt : (R : ℝ) < (a : ℝ) + b := by linarith
        have hRlt_nat : R < a + b := by exact_mod_cast hRlt
        have hR2lt_nat : R ^ (2 : ℕ) < a + b := by exact_mod_cast hR2lt
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hH := H a b ha hlt hcop hx3le hRlt_nat hR2lt_nat
          rw [← hR] at hH
          have hpow : (R : ℝ) ^ x1 ≤ (R : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hR1 hx1B
          calc (a : ℝ) + b ≤ x2 * (R : ℝ) ^ x1 := hH
            _ ≤ K * (R : ℝ) ^ x1 :=
                mul_le_mul_of_nonneg_right hKx2 (Real.rpow_nonneg (le_of_lt hRpos) x1)
            _ ≤ K * (R : ℝ) ^ B := mul_le_mul_of_nonneg_left hpow (le_of_lt hKpos)
        · have hprod : b * a * (b + a) = a * b * (a + b) := by ring
          have hlt_ba : (b * a * (b + a)).primeFactors.prod id < b + a := by
            rw [hprod, ← hR]; omega
          have h2lt_ba : (b * a * (b + a)).primeFactors.prod id ^ (2 : ℕ) < b + a := by
            rw [hprod, ← hR]; omega
          have hH := H b a hb hgt hcop.symm (by omega) hlt_ba h2lt_ba
          rw [hprod, ← hR] at hH
          have hpow : (R : ℝ) ^ x1 ≤ (R : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hR1 hx1B
          calc (a : ℝ) + b = (b : ℝ) + a := by ring
            _ ≤ x2 * (R : ℝ) ^ x1 := hH
            _ ≤ K * (R : ℝ) ^ x1 :=
                mul_le_mul_of_nonneg_right hKx2 (Real.rpow_nonneg (le_of_lt hRpos) x1)
            _ ≤ K * (R : ℝ) ^ B := mul_le_mul_of_nonneg_left hpow (le_of_lt hKpos)
  have hR1nat : 1 ≤ (a * b * (a + b)).primeFactors.prod id := one_le_prod_id _
  have hR1 : (1 : ℝ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hR1nat
  have hRpos : (0 : ℝ) < (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) := by linarith
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (a : ℝ) + b := by linarith
  have hlog := Real.log_le_log hpos key
  rw [Real.log_mul (ne_of_gt hKpos) (ne_of_gt (Real.rpow_pos_of_pos hRpos B))] at hlog
  rw [Real.log_rpow hRpos] at hlog
  linarith

theorem equivalence : WeakAbc ↔ CutPremise := ⟨weak_implies_cut, cut_implies_weak⟩

#print axioms weak_implies_cut
#print axioms cut_implies_weak
#print axioms equivalence

end Goldbach6613

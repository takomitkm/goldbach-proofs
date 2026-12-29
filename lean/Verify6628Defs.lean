import Mathlib

/-!
# Verification for Discussion #6628

All statement definitions below were generated verbatim from the platform's
`/api/v1/tasks/<id>` responses (2026-12-29), whose `statement_sha256` values match
the appendix of #6628 and the historical catalogue snapshot.
-/

namespace Goldbach6628

/-- JA-0061 (L-joshi-abc-uniform-frey-upper); statement_sha256 `5c595dc524838f0b42d726ac4deebbbb749325f28b0f53a85d51a7e2f04d24d1`. -/
def UniformFreyUpper : Prop := let rad := fun (n : ℕ) => n.primeFactors.prod id; let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∀ l : ℕ, l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2 ≤ (1+4*(l:ℝ)/(((l:ℝ)-3)*(l+1)))*r a b+K

/-- cut c584c0ea2218871f68e6d898; statement_sha256 `28886ccd48a089a3ef3ced5e7cc56558950cccc8336d42601bdc7bef173a2ed8`. -/
def Cut_c584c0ea : Prop := ∀ (x1 : ℕ), (6 : ℕ) < x1 → Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x5 : ℝ), ∀ (x6 x7 : ℕ), (0 : ℕ) < x6 → (0 : ℕ) < x7 → x6.Coprime x7 → (x6 * x7 * (x6 + x7)).primeFactors.prod id < x6 + x7 → Real.log ((16 : ℝ) * (↑x6 ^ (2 : ℕ) + ↑x6 * ↑x7 + ↑x7 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x6 * x7 * (x6 + x7)).primeFactors.prod id) + x5

/-- cut 771ba4f46a289f58e1830f29; statement_sha256 `7c99b44dc7f26564281b17321388d8aecd9098261567c3ae15c92a6e94b1fb83`. -/
def Cut_771ba4f4 : Prop := ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1

/-- cut 000deb7cb0761ceb9375482d; statement_sha256 `036797551d054fb48a3ccfd40f0a7291c90b42733ec1e7bca0b819ac618973da`. -/
def Cut_000deb7c : Prop := ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 ∧ (0 : ℝ) < x1

/-- cut 3020e22b6d90429dccad4031; statement_sha256 `86c4349bc4d654f66a3cf562ab40f7f014741a82f24c690c2cbc933cb7a20b7c`. -/
def Cut_3020e22b : Prop := ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log (↑(x2 + x3) / ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) ^ (15 / 8 : ℝ)) ≤ x1 ∧ (0 : ℝ) < x1

end Goldbach6628

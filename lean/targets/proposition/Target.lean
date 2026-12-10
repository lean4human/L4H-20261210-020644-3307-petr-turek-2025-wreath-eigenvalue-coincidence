import Mathlib

open Nat

/-- The indexed value at one from Theorem 1.5 of Petr and Turek. -/
def PetrTurekWreath.lambdaOne (n k : ℕ) : ℚ :=
  if k ∣ n then
    ((n : ℚ) ^ 2 * (n - k)!) / ((k : ℚ) ^ 2 * ((k ! : ℚ) ^ (n / k - 1)) * (n / k)!)
  else
    ((n : ℚ) * (n - k)! * k !) /
      (2 * (Nat.gcd n k : ℚ) * ((Nat.gcd n k)! : ℚ) ^ (n / Nat.gcd n k))

/-- The values for coprime parameters from Theorem 1.5. -/
def PetrTurekWreath.coprimeValue (n k l : ℕ) : ℚ :=
  if l = 1 then PetrTurekWreath.lambdaOne n k
  else
    (-1 : ℚ) ^ l * (1 / 2) * l ! * k ! * (n - k - l)! * ((n : ℚ) - 2 * k - 1) * (k.choose l)
      - (1 / 2) * k ! * (n - k)!
      + l ! * ((k + 1).choose (l + 1)) *
          ∑ j ∈ Finset.range (l + 1), (-1 : ℚ) ^ (l - j) * (k - j)! * (n - k - l + j)!

/-- The family of blocks from a cyclic ordering, with residues represented by Fin n. -/
def PetrTurekWreath.wreath (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image fun i =>
    (Finset.range k).image fun j =>
      π ⟨(i.val * k + j + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The coefficient in Lemma 4.2 counts pairs of a wreath containing T and a block
of that wreath containing A. Taking the image counts each wreath once. -/
noncomputable def PetrTurekWreath.coefficient (n k l j : ℕ) : ℕ := by
  classical
  let A := (Finset.univ : Finset (Fin n)).filter (fun a => 0 < a.val ∧ a.val ≤ l)
  let T := (Finset.univ : Finset (Fin n)).filter (fun a => l - j < a.val ∧ a.val ≤ l - j + k)
  let wreaths := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (PetrTurekWreath.wreath n k)
  exact ∑ F ∈ wreaths.filter (fun F => T ∈ F), (F.filter (fun S => A ⊆ S)).card

/-- The indexed eigenvalue, with Lemma 4.2 supplying the values for noncoprime
parameters at indices from two through k. -/
noncomputable def PetrTurekWreath.eigenvalue (n k l : ℕ) : ℚ :=
  if Nat.Coprime n k then PetrTurekWreath.coprimeValue n k l
  else if l = 1 then PetrTurekWreath.lambdaOne n k
  else
    ∑ j ∈ Finset.range (l + 1),
      (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * (PetrTurekWreath.coefficient n k l j : ℚ)

/-- Question 5.5 of The wreath matrix, with the parameter range from Theorem 1.5. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 0 < k → 2 * k < n →
    ∀ l ∈ Finset.Icc 1 k, ∀ l' ∈ Finset.Icc 1 k, l ≠ l' →
      PetrTurekWreath.eigenvalue n k l ≠ PetrTurekWreath.eigenvalue n k l'

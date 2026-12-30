module

public import Pascal.Decoder.Probe

/-!
# Repetition of normalized blocks

The selector is a polynomial in the four shared ordinary variables. It
is multiplied into both representatives. In the second representative
the common falling-product power is recorded separately.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph Pair Majority MvPolynomial
open Products (scale4 weights4)

variable {K ι : Type} [Field K] [DecidableEq ι]
variable {p m n L k t J c D U : ℕ}

theorem oIn_weight (ι : Type) {θ : Fin 4 → ℕ} {d : ℕ}
    {P : MvPolynomial (Fin 4) K} (h : Weighted θ d P) :
    Weighted θ d (oIn ι P) := by
  refine weighted_map h (weightFiltration _ θ) (oIn ι) ?_ ?_
  · intro u
    rw [oIn, map_C]
    exact weighted_C _ _
  · intro i
    rw [oIn, map_X]
    exact weighted_X _ _ _

theorem oIn_column (p : ℕ) (j : ι) (P : MvPolynomial (Fin 4) K) :
    (columnDegree K p j).bound 0 (oIn ι P) := by
  intro i
  rw [oIn, coeff_map]
  exact weighted_C _ _

/-- The second ordinary support is for the quotient. -/
def firstLimit (N t d m n L : ℕ) : ℕ := firstCut N t d (scale4 m n L)

def secondLimit (N t c m n L : ℕ) : ℕ := (c + 2) * (N * t) * scale4 m n L

variable [Fintype ι] [Fact p.Prime] [CharP K p]

/-- The second polynomial after restoration of the common divisor. -/
noncomputable def restore (m k t J d : ℕ) (G : Mix ι K) : Mix ι K :=
  divisor ι K m ^ exponent (Fintype.card ι) k t J d * G

structure Repeated (m n L k t J c d : ℕ) (a : Fin 4 → W p K) (P : MvPolynomial (Fin 4) K)
    (F G : Mix ι K) : Prop where
  low : Weighted (weights4 m n L) (firstLimit (Fintype.card ι) t d m n L) F
  high : Weighted (weights4 m n L) (secondLimit (Fintype.card ι) t c m n L) G
  channels : ∀ j, (columnDegree K p j).bound (c * t * p) F ∧
    (columnDegree K p j).bound (c * t * p) G
  helper : ∀ (x : Fin 4 → W p K) (z : Fin 4 → K) (bad : Finset ι), bad.card ≤ k →
    Centered m n x → Matches x z →
    probe x z J bad F = probe x z J bad (restore m k t J d G)
  target : ∀ (z : Fin 4 → K) (bad : Finset ι), bad.card ≤ k → Matches a z →
    probe a z J bad F = probe a z J bad (oIn ι P) ∧
    probe a z J bad (restore m k t J d G) = probe a z J bad (oIn ι P)
  other : ∀ (x : Fin 4 → W p K) (z : Fin 4 → K) (bad : Finset ι),
    probe x z J bad (oIn ι P) = 0 →
    probe x z J bad F = 0 ∧ probe x z J bad (restore m k t J d G) = 0

/-- A single row of the two probes. The evaluation identities hold in
every good-block product jet, including the unconstrained bad variables. -/
theorem exists_repeated (b : Budget (Fintype.card ι) k t J c (D + 382))
    (s : Slack t J D U c L) (hm : 0 < m) (hn : 0 < n) {f g : Jet K}
    (h : Paired p m n D U f g) {a : Fin 4 → W p K} (ha : Centered m n a)
    (hne : wEval a f ≠ 0) {P : MvPolynomial (Fin 4) K}
    (hP : Weighted (weights4 m n L) (3 * (J + 1) * scale4 m n L) P) :
    ∃ F G : Mix ι K, Repeated m n L k t J c (D + 382) a P F G := by
  have hB (j : ι) : ∃ A B H : Mix ι K, (frame K p m n L j).Block t J c (D + 382) a A B H :=
    (frame K p m n L j).normalized hm hn h s ha hne
  choose A B H hB using hB
  let V : Finset ι := Finset.univ
  have hd : ∀ i ∈ V, B i = divisor ι K m ^ ((D + 382) * t - 2 * J) * H i :=
    fun i _ => (hB i).div
  have hbudget : Budget V.card k t J c (D + 382) := b
  have ho := Majority.ordinary (A := A) (B := B) (C := H) (scale := scale4 m n L)
    (weightFiltration (Pool ι K) (weights4 m n L)) hbudget (oIn_weight ι hP)
    (fun i _ => (hB i).ordA) (fun i _ => (hB i).ordB) (fun i _ => (hB i).ordH)
  refine ⟨first V k A B (oIn ι P), second V k B H (oIn ι P), ho.1, ho.2, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Majority.channel (columnDegree K p j) j k (oIn_column p j P)
      (fun i _ => (hB i).witA j) (fun i _ => (hB i).witB j) (fun i _ => (hB i).witH j)
  · intro x z bad hk hx hz
    exact Majority.helper hd (probe x z J bad) hk fun i _ hi =>
      (hB i).agree x _ hx (probe_at hz J m n L hi)
  · intro z bad hk hz
    exact Majority.target hd (probe a z J bad) hk
      (fun i _ hi => (hB i).agree a _ ha (probe_at hz J m n L hi))
      (fun i _ hi => (hB i).unit _ (probe_at hz J m n L hi))
  · intro x z bad hzero
    exact Majority.other hd (probe x z J bad) A k hzero

end Singmaster.Decoder

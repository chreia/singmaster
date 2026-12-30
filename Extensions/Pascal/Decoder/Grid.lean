module

public import Pascal.Decoder.Rows

/-!
# Decoding across grids of Taylor columns

At every helper, the two coefficient combinations agree in the product
of the good-block Witt jets. At the target grid both combinations give
the chosen coordinate vector.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority Graph Pair MvPolynomial
open Products (Grid shift Exp4 Agree weights4 WeightedRow)

variable {K ι A B : Type} [Field K]
variable {m n L k t J c d D U p : ℕ}
variable {r₁ r₂ : Exp4 → Prop}
variable [DecidableEq ι] [Fact p.Prime] [CharP K p]

/-- A compatible lift of an ordinary grid to graph points. -/
structure Lift (p m n : ℕ) [Fact p.Prime] [CharP K p] (g : Grid A B K) where
  point : A × B → Fin 4 → W p K
  graph : ∀ i, Centered m n (point i)
  aligned : ∀ i, Matches (point i) (g.point i)

omit [DecidableEq ι] in
theorem coeff_oIn (z : Fin 4 → K) (f : MvPolynomial (Fin 4) K) (i : Exp4) :
    (shift (C ∘ z) (oIn ι f)).coeff i = C ((shift z f).coeff i) :=
  (Products.map_coeff_shift _ (fun _ => rfl) f i).symm

theorem probe_oIn_zero (x : Fin 4 → W p K) (bad : Finset ι) {z : Fin 4 → K}
    {f : MvPolynomial (Fin 4) K} (h : Agree J (shift z f) 0) :
    probe x z J bad (oIn ι f) = 0 := by
  rw [← map_zero (probe x z J bad), probe_eq]
  intro i
  rw [coeff_oIn, h _ i.2, map_zero]
  simp

variable [DecidableEq A] [DecidableEq B]

theorem read_selector {g : Grid A B K} {f : MvPolynomial (Fin 4) K}
    {i : (A × B) × Products.Jet J}
    (h : ∀ b, Agree J (shift (g.point b) f) (if b = i.1 then monomial i.2.1 1 else 0))
    (j : (A × B) × Products.Jet J) (x : Fin 4 → W p K) (bad : Finset ι) :
    wProbe x J bad ((shift (C ∘ g.point j.1) (oIn ι f)).coeff j.2.1) =
      if j = i then 1 else 0 := by
  rw [coeff_oIn, h j.1 _ j.2.2]
  by_cases hj : j = i
  · subst j
    simp
  rw [ite_eq_right hj]
  by_cases hlabel : j.1 = i.1
  · have hne : i.2.1 ≠ j.2.1 := fun e => hj (Prod.ext hlabel (Subtype.ext e.symm))
    simp [hlabel, coeff_monomial, hne]
  · simp [hlabel]

variable [Fintype ι] [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

/-- One decoding row for the two matrices of ordinary columns. -/
structure Decodes (k J m n e w : ℕ) {g : Grid A B K} (a : Lift p m n g)
    (i : (A × B) × Products.Jet J) (v : RowIndex r₁ r₂ → Pool ι K) : Prop where
  bound : ∀ s j, Weighted (localWeight p j) w (v s)
  helper : ∀ {X Y : Type} {u : Grid X Y K} (b : Lift p m n u)
    (j : (X × Y) × Products.Jet J) (bad : Finset ι), bad.card ≤ k →
    wProbe (b.point j.1) J bad (contract v (u.S₁ J r₁ r₂ j)) =
      wProbe (b.point j.1) J bad (contract v (u.S₂ m e J r₁ r₂ j))
  target : ∀ (j : (A × B) × Products.Jet J) (bad : Finset ι), bad.card ≤ k →
    wProbe (a.point j.1) J bad (contract v (g.S₁ J r₁ r₂ j)) = (if j = i then 1 else 0) ∧
    wProbe (a.point j.1) J bad (contract v (g.S₂ m e J r₁ r₂ j)) = (if j = i then 1 else 0)

theorem Repeated.decodes {g : Grid A B K} {a : Lift p m n g}
    {i : (A × B) × Products.Jet J}
    {P : MvPolynomial (Fin 4) K}
    (hP : ∀ b, Agree J (shift (g.point b) P) (if b = i.1 then monomial i.2.1 1 else 0))
    {F G : Mix ι K} (h : Repeated m n L k t J c d (a.point i.1) P F G)
    (hF : ∀ s ∈ F.support, r₁ s) (hG : ∀ s ∈ G.support, r₂ s) :
    Decodes k J m n (exponent (Fintype.card ι) k t J d) (c * t * p) a i (pack r₁ r₂ F G) := by
  refine ⟨fun s j => pack_weighted h.channels s j, ?_, ?_⟩
  · intro X Y u b j bad hk
    rw [read_S₁ hF, read_S₂ hG]
    exact probe_eq.mp (h.helper _ _ _ hk (b.graph j.1) (b.aligned j.1)) j.2
  · intro j bad hk
    have he :
        probe (a.point j.1) (g.point j.1) J bad F =
          probe (a.point j.1) (g.point j.1) J bad (oIn ι P) ∧
        probe (a.point j.1) (g.point j.1) J bad (restore m k t J d G) =
          probe (a.point j.1) (g.point j.1) J bad (oIn ι P) := by
      by_cases hc : j.1 = i.1
      · rw [hc]
        exact h.target _ _ hk (a.aligned _)
      · have hz := probe_oIn_zero (a.point j.1) bad
          (show Agree J (shift (g.point j.1) P) 0 by simpa [hc] using hP j.1)
        rw [hz]
        exact h.other _ _ _ hz
    rw [read_S₁ hF, read_S₂ hG]
    have hr := read_selector (i := i) hP j (a.point j.1) bad
    exact ⟨(probe_eq.mp he.1 j.2).trans hr, (probe_eq.mp he.2 j.2).trans hr⟩

end Singmaster.Decoder

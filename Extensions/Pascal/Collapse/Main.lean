module

public import Pascal.Collapse.Existence
public import Pascal.Collapse.Replacement

/-!
# Two-slot contact for the mixed product

One nonzero polynomial works simultaneously at all backward shifts.
The bounded replacements specialize to every small-error graph, including
the jets of all target and helper centers.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Grid

theorem exists_shifted_replacement {M A B c L p : ℕ} [Fact p.Prime]
    (hM : A+B=M) (hm : 10000 ≤ M) (hl : 200*L ≤ M) (hp : M+3*(L/50) < p) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p M M f ∧
      ∀ s ∈ shiftBox L L, ∀ r : Exponent, cost (slotWeight p) r ≤ 8*p →
        Bounds p M M (translate p (backward p s) (invariantCoeff p r f)) ∧
        Replacement p M A B c (translate p (backward p s) (invariantCoeff p r f)) := by
  have hw : 10000*(L/50) ≤ M := by omega
  obtain ⟨f,hf,hb,hc⟩ := exists_built (c := c) hM hm hw hp
  refine ⟨f,hf,hc,?_⟩
  intro s hs r hr
  obtain ⟨hu,hv⟩ := mem_shiftBox.mp hs
  exact ⟨(hc.invariant r).translated _,replacement hM hw (by omega) hb hu hv hr⟩

end Singmaster.Collapse


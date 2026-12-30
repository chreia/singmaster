module

public import Pascal.Decoder.Flexible

/-!
# Extending the residue field

Changing coefficient fields preserves row bounds, agreement on the graph,
and nonvanishing on the integral target grid. Thus a pair over the prime
field gives a decoder over any field of the same characteristic.
-/

@[expose] public section

namespace Singmaster.Decoder

open MvPolynomial Contact Graph
open Products (Center targetRow)
open Majority (Budget exponent)

variable {K K' : Type} [Field K] [Field K']
variable {p m n D U : ℕ}
variable (φ : K →+* K')

theorem size_map {d : ℕ} {F : Contact.Jet K} (h : Pair.Size p m n d U F) :
    Pair.Size p m n d U (map φ F) := by
  constructor
  · exact fun i hi => h.row i (support_map_subset φ F hi)
  · intro s hx hy
    refine degreeOf_le_iff.mpr ?_
    intro i hi
    exact (le_degreeOf_of_mem_support s (support_map_subset φ F hi)).trans (h.side s hx hy)

variable [Fact p.Prime] [CharP K p] [CharP K' p]

theorem graph_comp {R : Type} [CommRing R] [CharP R p]
    {ψ : Contact.Jet K' →+* R} (h : OnGraph p m n ψ) :
    OnGraph p m n (ψ.comp (map φ)) := by
  have eq (u v : Increment) :
      W.map (ψ.comp (map φ)) (⟨X u, X v⟩ : W p (Contact.Jet K)) =
      W.map ψ (⟨X u, X v⟩ : W p (Contact.Jet K')) := by
    ext <;> simp
  simpa only [OnGraph, xW, yW, uW, vW, eq] using h

theorem paired_map {F G : Contact.Jet K} (h : Pair.Paired p m n D U F G) :
    Pair.Paired p m n D U (map φ F) (map φ G) := by
  refine ⟨size_map φ h.1, size_map φ h.2.1, ?_, ?_⟩
  · obtain ⟨L, hL, hd⟩ := h.2.2.1
    refine ⟨_, ?_, size_map φ hd⟩
    rw [hL, map_mul]
    simp only [q₁, map_pow, Products.map_P, map_X]
  · intro R _ _ ψ hψ
    exact h.2.2.2 (ψ.comp (map φ)) (graph_comp φ hψ)

theorem center_map {t : ℕ} (c : Center t m) (d : Center t n) :
    (centerMap p (RingHom.id K') c d 0).comp (map φ) =
      φ.comp (centerMap p (RingHom.id K) c d 0) := by
  rw [map_center]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [centerMap, evaluate]
  · intro i
    simp [centerMap, evaluate]

theorem center_map_ne {t : ℕ} (c : Center t m) (d : Center t n)
    {F : Contact.Jet K} (hF : centerMap p (RingHom.id K) c d 0 F ≠ 0) :
    centerMap p (RingHom.id K') c d 0 (map φ F) ≠ 0 := by
  rw [← RingHom.comp_apply, center_map, RingHom.comp_apply]
  simpa using φ.injective.ne hF

end Singmaster.Decoder

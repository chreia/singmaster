module

public import Pascal.Packet.Sections
public import Pascal.Packet.Reduction
public import Pascal.Transport.Cost

/-!
# Restriction after composing transports

Precomposition on the packet index commutes with transport on the
list index. It can therefore be applied at the two ends of a product
without changing the rank bounds already proved for the full sections.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Module

variable {α β Λ K U U' V : Type*} [Field K] [Fintype α] [Fintype β]
  [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
  [AddCommGroup V] [Module K V]

omit [Fintype β] in
theorem discrepancy_restrict (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) (ι : U' →ₗ[K] U) :
    discrepancy (fun m => (F m).comp ι) A B R =
      (discrepancy F A B R).comp (ι.compLeft α) := by
  apply LinearMap.ext
  intro x
  funext j
  rw [discrepancy_apply, LinearMap.comp_apply, discrepancy_apply]
  rfl

omit [Fintype β] in
theorem error_restrict [Module.Finite K U] (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) (ι : U' →ₗ[K] U) :
    error (fun m => (F m).comp ι) A B R ≤ error F A B R := by
  unfold error
  rw [discrepancy_restrict]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem cost_restrict [Module.Finite K U] [DecidableEq α] [DecidableEq β]
    {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask}
    {d H E : ℕ} {R : Layer α β d}
    (h : Cost F A B R H E) (ι : U' →ₗ[K] U) :
    Cost (fun m => (F m).comp ι) A B R H E :=
  ⟨h.height, (error_restrict _ _ _ _ _).trans h.forward,
    (error_restrict _ _ _ _ _).trans h.backward⟩

/-- Simultaneously recording several outputs has the same monotonicity. -/
theorem rank_pi_restrict [Module.Finite K U] (F : Λ → U →ₗ[K] V) (ι : U' →ₗ[K] U) :
    finrank K (LinearMap.pi (fun l => (F l).comp ι)).range ≤
      finrank K (LinearMap.pi F).range :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range ι (LinearMap.pi F))

variable {p N a : ℕ} [Fact p.Prime] [CharP K p]

/-- The small sections as maps at integer masks. -/
noncomputable def restricted (p N a : ℕ) (K : Type*) [Fact p.Prime] [Field K] [CharP K p]
    (m : Mask) : (Small p a → K) →ₗ[K] (Ambient p N → K) :=
  sectionMap N a (reduceMask p K m)

theorem cost_sections [DecidableEq α] [DecidableEq β]
    {A : α → Mask} {B : β → Mask} {d H E : ℕ} {R : Layer α β d}
    (h : Cost (fun m => fullSection N a (reduceMask p K m)) A B R H E) :
    Cost (restricted p N a K) A B R H E :=
  cost_restrict h smallEmbed

theorem restricted_project (m : Mask) (v : Small p a → K) (h : a ≤ N) :
    project h (restricted p N a K m v) = v :=
  project_section h _ v

omit [Fintype β] in
theorem project_discrepancy (h : a ≤ N) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) (v : α → Small p a → K) (j : β) :
    project h (discrepancy (restricted p N a K) A B R v j) = 0 := by
  rw [discrepancy_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_sub, restricted_project, restricted_project, sub_self, smul_zero]

end Singmaster.Packet


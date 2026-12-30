module

public import Pascal.Packet.Action
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A common projection for all translates

Translation is triangular for the auxiliary order. Any principal
submatrix of the coefficient action has the same unit diagonal.
The coordinates defining the unshifted packet thus recover every
translated packet.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial

variable {p N A : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

/-- Projection retaining the coordinates of the unshifted packet. -/
def fullProject : (Ambient p N → K) →ₗ[K] (Allowed p N A → K) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] [CharP K p] in
@[simp] theorem fullProject_apply (v : Ambient p N → K) (i : Allowed p N A) :
    fullProject v i = v i.val := rfl

noncomputable def principal (N A : ℕ) (g : Upper p K) :
    (Allowed p N A → K) →ₗ[K] (Allowed p N A → K) :=
  fullProject.comp ((act N g).comp embed)

theorem principal_injective (g : Upper p K) : Function.Injective (principal N A g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have step (n : ℕ) (i : Allowed p N A) (hi : weight (order p) i.val.val = n) : v i = 0 := by
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      have he := congrFun hv i
      change act N g (embed v) i.val = 0 at he
      rw [act_apply, Finset.sum_eq_single i.val] at he
      · rw [pull_top g _ _ le_rfl, ite_eq_left rfl, one_mul, embed_at] at he
        exact he
      · intro j _ hne
        by_cases hj : weight (order p) i.val.val ≤ weight (order p) j.val
        · rw [pull_top g _ _ hj, ite_eq_right (fun e => hne (Subtype.ext e.symm)), zero_mul]
        · by_cases ha : weight (early p) j.val ≤ A
          · let k : Allowed p N A := ⟨j,ha⟩
            have hk := ih _ (hi ▸ lt_of_not_ge hj) k rfl
            have hz : embed v j = 0 := (embed_at v k).trans hk
            rw [hz, mul_zero]
          · rw [embed_out v j ha, mul_zero]
      · simp
  exact funext fun i => step _ i rfl

noncomputable def principalEquiv (N A : ℕ) (g : Upper p K) :
    (Allowed p N A → K) ≃ₗ[K] (Allowed p N A → K) :=
  LinearEquiv.ofBijective (principal N A g)
    ⟨principal_injective g, LinearMap.injective_iff_surjective.mp (principal_injective g)⟩

/-- Right inverse of the common projection with image exactly the translated packet. -/
noncomputable def fullSection (N A : ℕ) (g : Upper p K) :
    (Allowed p N A → K) →ₗ[K] (Ambient p N → K) :=
  ((act N g).comp embed).comp (principalEquiv N A g).symm.toLinearMap

@[simp] theorem fullProject_section (g : Upper p K) (v : Allowed p N A → K) :
    fullProject (fullSection N A g v) = v :=
  (principalEquiv N A g).apply_symm_apply v

theorem fullSection_mem (g : Upper p K) (v : Allowed p N A → K) :
    fullSection N A g v ∈ packet N A g :=
  mem_packet.mpr ⟨(principalEquiv N A g).symm v, rfl⟩

theorem fullSection_project (g : Upper p K) {v : Ambient p N → K} (hv : v ∈ packet N A g) :
    fullSection N A g (fullProject v) = v := by
  obtain ⟨w,rfl⟩ := mem_packet.mp hv
  exact congrArg (fun r => act N g (embed r)) ((principalEquiv N A g).symm_apply_apply w)

theorem fullSection_injective (g : Upper p K) : Function.Injective (fullSection N A g) :=
  Function.LeftInverse.injective (f := fullSection N A g) (g := fullProject)
    (fullProject_section g)

theorem fullSection_range (g : Upper p K) :
    LinearMap.range (fullSection N A g) = packet N A g := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact fullSection_mem g _
  · intro hv
    exact ⟨fullProject v, fullSection_project g hv⟩

/-- The smaller source includes only indices of bounded total weight. -/
def smallEmbed : (Small p A → K) →ₗ[K] (Allowed p N A → K) where
  toFun v i := if h : weight (total p) i.val.val ≤ A then v ⟨i.val.val,h⟩ else 0
  map_add' a b := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c a := by funext i; simp only [Pi.smul_apply]; split <;> simp

omit [Fact p.Prime] [CharP K p] in
@[simp] theorem smallEmbed_at (h : A ≤ N) (v : Small p A → K) (i : Small p A) :
    smallEmbed v (includeSmall h i) = v i := dite_eq_left i.property

/-- Projection used in decoding. -/
def project (h : A ≤ N) : (Ambient p N → K) →ₗ[K] (Small p A → K) where
  toFun v i := v (widen h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The final sections are obtained by restriction at both ends of a transport. -/
noncomputable def sectionMap (N A : ℕ) (g : Upper p K) :
    (Small p A → K) →ₗ[K] (Ambient p N → K) :=
  (fullSection N A g).comp smallEmbed

theorem section_mem (g : Upper p K) (v : Small p A → K) :
    sectionMap N A g v ∈ packet N A g := fullSection_mem g _

@[simp] theorem project_section (h : A ≤ N) (g : Upper p K) (v : Small p A → K) :
    project h (sectionMap N A g v) = v := by
  funext i
  change fullProject (fullSection N A g (smallEmbed v)) (includeSmall h i) = v i
  rw [fullProject_section, smallEmbed_at]

theorem section_injective (h : A ≤ N) (g : Upper p K) : Function.Injective (sectionMap N A g) :=
  Function.LeftInverse.injective (f := sectionMap N A g) (g := project h)
    (project_section h g)

end Singmaster.Packet


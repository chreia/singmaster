module

public import Pascal.Packet.Restriction
public import Pascal.Cuts.Kernel

/-!
# From packet transports to cut matrices

The same coefficient section supplies every copy of a mask. The
matrix of a discrepancy is tested only on the small input coordinates.
A common error over all centers and a separate error at each center
therefore give the two required rank factorizations.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Singmaster.Cuts Module

variable {K Λ σ X Y A B : Type*} [Field K]

theorem combine_basis {I V : Type*} [Fintype I] [DecidableEq I]
    (f : (I → K) →ₗ[K] (V → K)) :
    combine (fun v i => f (Pi.single i 1) v) = f := by
  apply LinearMap.ext
  intro x
  have he : ∑ i, x i • (Pi.single i 1 : I → K) = x := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  funext v
  conv_rhs => rw [← he, map_sum, Finset.sum_apply]
  simp only [combine_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem rank_test {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Module.Finite K U]
    (f : U →ₗ[K] V) (e : X → U) (read : Y → V →ₗ[K] K) :
    RankLE (fun x y => read y (f (e x))) (finrank K f.range) :=
  RankLE.of_linear (fun x => f.rangeRestrict (e x)) ((LinearMap.pi read).comp f.range.subtype)
    (fun _ _ => rfl)

variable (p N a : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]
    (input : X → A) (output : Y → B) (source : A → Mask) (target : Λ → σ → B → Mask)
    (R : Λ → σ → Matrix Y X ℤ) (c : Λ → σ → K)

/-- Scalar normalization may depend on the center and the channel.
The section matrices themselves depend only on the indicated masks. -/
noncomputable def packetBank :
    Bank K Λ σ X Y (Small p a) (Ambient p N) A B where
  transport l b y x := c l b * (R l b y x : K)
  input := input
  output := output
  F m v i := restricted p N a K (source m) (Pi.single i 1) v
  G l b m v i := restricted p N a K (target l b m) (Pi.single i 1) v

local notation "T" => packetBank p N a K input output source target R c

theorem packetBank_F (h : a ≤ N) (m : A) (i : Small p a) :
    project h (fun v => (T).F m v i) = Pi.single i 1 :=
  restricted_project (source m) (Pi.single i (1 : K)) h

theorem packetBank_G (h : a ≤ N) (l : Λ) (b : σ) (m : B) (i : Small p a) :
    project h (fun v => (T).G l b m v i) = Pi.single i 1 :=
  restricted_project (target l b m) (Pi.single i (1 : K)) h

theorem packetBank_range (l : Λ) (b : σ) (m : B) :
    (combine ((T).G l b m)).range ≤ packet N a (reduceMask p K (target l b m)) := by
  change (combine (fun v i => restricted p N a K (target l b m) (Pi.single i 1) v)).range ≤ _
  rw [combine_basis]
  rintro _ ⟨w,rfl⟩
  exact section_mem _ _

/-- Error map before restricting the input packet coordinates. -/
noncomputable def fullError [Fintype X] (l : Λ) (b : σ) :
    (X → Allowed p N a → K) →ₗ[K] (Y → Ambient p N → K) :=
  discrepancy (fun m => fullSection N a (reduceMask p K m))
    (source ∘ input) (target l b ∘ output) (R l b)

variable [Fintype X] [DecidableEq X]

/-- A single test column in the small part of the full packet. -/
noncomputable def testColumn (t : X × Small p a) : X → Allowed p N a → K :=
  Pi.single t.1 (smallEmbed (Pi.single t.2 1))

theorem packetBank_diff (l : Λ) (b : σ) (x : X) (i : Small p a)
    (y : Y) (v : Ambient p N) :
    (T).diff l b x i y v =
      c l b * fullError p N a K input output source target R l b
        (testColumn p N a K (x,i)) y v := by
  rw [fullError, discrepancy_apply, Finset.sum_eq_single x]
  · change c l b * (R l b y x : K) * (_ : K) -
        c l b * (R l b y x : K) * (_ : K) = _
    simp only [testColumn, Pi.single_eq_same, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Function.comp_apply, mul_sub, ← mul_assoc]
    rfl
  · intro x' _ hne
    simp [testColumn, Pi.single_eq_of_ne hne]
  · simp

variable {r s : ℕ}

/-- A split at full packet size gives the same absolute rank bounds
on the restricted matrices, including the common rank across centers. -/
noncomputable def bankRepair
    (C E : Λ → σ → (X → Allowed p N a → K) →ₗ[K] (Y → Ambient p N → K))
    (h : ∀ l b, fullError p N a K input output source target R l b = C l b + E l b)
    (hc : ∀ b, finrank K (LinearMap.pi (fun l => C l b)).range ≤ r)
    (he : ∀ l b, finrank K (E l b).range ≤ s) : (T).Repair r s where
  common l b x i y v := c l b * C l b (testColumn p N a K (x,i)) y v
  individual l b x i y v := c l b * E l b (testColumn p N a K (x,i)) y v
  split l b x i y v := by
    rw [packetBank_diff, h, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, mul_add]
  shared b := by
    let read (q : Λ × Y × Ambient p N) :
        (Λ → Y → Ambient p N → K) →ₗ[K] K := {
      toFun := fun v => c q.1 b * v q.1 q.2.1 q.2.2
      map_add' := by intro v w; simp [mul_add]
      map_smul' := by intro k v; simp [mul_left_comm] }
    exact (rank_test (LinearMap.pi (fun l => C l b)) (testColumn p N a K) read).mono (hc b)
  separate l b := by
    let read (q : Y × Ambient p N) : (Y → Ambient p N → K) →ₗ[K] K := {
      toFun := fun v => c l b * v q.1 q.2
      map_add' := by intro v w; simp [mul_add]
      map_smul' := by intro k v; simp [mul_left_comm] }
    exact (rank_test (E l b) (testColumn p N a K) read).mono (he l b)

end Singmaster.Packet


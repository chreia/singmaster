module

public import Pascal.Rectangle.Letters
public import Pascal.Decoder.Raw
public import Pascal.Decoder.Projection

/-!
# Six-site test as an equality of coefficients

The mask indicators lie outside the packet and probe sums. A single
operator on the probe alphabet acts on both sorts of letters.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Decoder Packet
open Transport (Mask)

variable {K ι Λ B A I O R S L E J σ : Type} [Field K] [Fintype A] [Fintype E]

abbrev ErrorArray (σ I O Λ J L E B A K : Type) :=
  Cuts.Left (σ → I) L B L → Cuts.Middle Λ J (σ → O) → Cuts.Right L A E → K

def test (F : (σ → R) → A → B → K) (D : (σ → S) → Matrix (B × E) (A × E) K)
    (C : Letter σ I O R S Λ J L E ℤ)
    (α : σ → R) (x : (σ → I) × L) (b : L) (m : Cuts.Middle Λ J (σ → O))
    (r : L) (ν : (σ → S) × E) (i j : B) : K :=
  ∑ d, ∑ s, F α d i * D ν.1 (j,ν.2) (d,s) * (C α x b m r (ν.1,s) : K)

variable [Fintype σ] [DecidableEq R] [DecidableEq S]

def testError (input : I → R) (output : O → S)
    (D : (σ → S) → Matrix (B × E) (A × E) K)
    (Z : ErrorArray σ I O Λ J L E B A K)
    (α : σ → R) (x : (σ → I) × L) (b : L) (m : Cuts.Middle Λ J (σ → O))
    (r : L) (ν : (σ → S) × E) (i j : B) : K :=
  if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
    ∑ w : A × E, D ν.1 (j,ν.2) w * Z (x,i,b) m (r,w)
  else 0

theorem testError_pivots [Fintype B] [DecidableEq B]
    (input : I → R) (output : O → S) (D : (σ → S) → Matrix (B × E) (A × E) K)
    (Z : ErrorArray σ I O Λ J L E B A K)
    (α : σ → R) (x : (σ → I) × L) (b : L) (m : Cuts.Middle Λ J (σ → O))
    (r : L) (ν : (σ → S) × E) (i j : B) :
    testError input output D Z α x b m r ν i j =
      ∑ h : B, ∑ w : A × E, D ν.1 (j,ν.2) w *
        (((Z (x,h,b) m (r,w) * if i = h then 1 else 0) *
          if α = input ∘ x.1 then 1 else 0) * if ν.1 = output ∘ m.2.2 then 1 else 0) := by
  by_cases h₁ : α = input ∘ x.1 <;> by_cases h₂ : ν.1 = output ∘ m.2.2
  · rw [Finset.sum_eq_single i]
    · simp [testError, h₁, h₂]
    · intro h _ hn
      simp [Ne.symm hn]
    · simp
  all_goals simp [testError, h₁, h₂]

section Concrete

variable [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {p a N k n : ℕ} [Fact p.Prime] [CharP K p]
    (D : Operator ι K E E p a N)
    (input : I → R) (output : O → S) (source : R → Mask) (base : S → Mask)
    (target : Λ → Channel ι → S → Mask)
    (Z : Λ → Channel ι → Matrix O I ℤ)
    (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (W : E → Poly ℤ)
    (α : Channel ι → R) (x : (Channel ι → I) × L) (b : L)
    (m : Cuts.Middle Λ (Jet n) (Channel ι → O))
    (r : L) (ν : (Channel ι → S) × E) (i j : Output ι p a)

def sectionEntry (ι : Type) [Fintype ι] (p N a : ℕ) (K : Type)
    [Field K] [Fact p.Prime] [CharP K p] (source : R → Mask) (α : Channel ι → R) :=
  inputSection p N a K (source ∘ α)

def decoderEntry (D : Operator ι K E E p a N) (base : S → Mask) (ν : Channel ι → S) :=
  D.entries (base ∘ ν)

local notation "T" => packetBank p N a K input output source target Z (fun _ _ => 1)
local notation "C" => masked input output (integral z F W n) Z
local notation "Y" => actual K z F W n

theorem test_source :
    test (sectionEntry ι p N a K source) (decoderEntry D base) C α x b m r ν i j =
      if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
        operate D (base ∘ output) (Cuts.rectangle Y (T).source) (x,i,b) m (r,j,ν.2)
      else 0 := by
  obtain ⟨x,l⟩ := x
  obtain ⟨o,u,y⟩ := m
  obtain ⟨ν,s⟩ := ν
  simp only [test, masked]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [actual_decoded, Fintype.sum_prod_type]
    simp only [Finset.prod_const_one, mul_one,
      sectionEntry, decoderEntry, Function.comp_assoc]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro w _
    unfold Packet.wireNum Packet.tensorNum
    simp only [Matrix.of_apply]
    ac_rfl
  · simp

omit [DecidableEq E] [Fintype E] in
theorem test_ideal :
    (C α x b m r ν : K) * (if i = j then 1 else 0) =
      if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
        Cuts.rectangle Y (idealPacket T) (x,i,b) m (r,j,ν.2)
      else 0 := by
  rw [masked_cast]
  split
  · simp only [Cuts.rectangle, actual, ideal_entry, Finset.prod_const_one, one_mul,
      eq_comm (a := j) (b := i), mul_assoc]
    rfl
  · exact zero_mul _

theorem test_error (k : ℕ) :
    testError input output (decoderEntry D base) (Cuts.rectangle Y ((T).error k))
        α x b m r ν i j =
      if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
        operate D (base ∘ output) (Cuts.rectangle Y ((T).error k)) (x,i,b) m (r,j,ν.2)
      else 0 := by
  rw [testError,operate_entries]
  split
  · rename_i h
    rw [decoderEntry,h.2, Function.comp_assoc]
  · rfl

theorem test_target (h : D.Target (base ∘ output) T k Y Y) :
    test (sectionEntry ι p N a K source) (decoderEntry D base) C α x b m r ν i j -
      (C α x b m r ν : K) * (if i = j then 1 else 0) =
        testError input output (decoderEntry D base) (Cuts.rectangle Y ((T).error k))
          α x b m r ν i j := by
  rw [test_source D input output source base target, test_ideal input output source target,
    test_error]
  split
  · exact congrFun (congrFun (congrFun h (x,i,b)) m) (r,j,ν.2)
  · simp

theorem test_helper (h : D.Helper (base ∘ output) T k Y) :
    test (sectionEntry ι p N a K source) (decoderEntry D base) C α x b m r ν i j =
      testError input output (decoderEntry D base) (Cuts.rectangle Y ((T).error k))
        α x b m r ν i j := by
  rw [test_source D input output source base target, test_error]
  rw [show operate D (base ∘ output) (Cuts.rectangle Y (T).source) =
      operate D (base ∘ output) (Cuts.rectangle Y ((T).error k)) from h]

end Concrete

end Singmaster.Rectangle


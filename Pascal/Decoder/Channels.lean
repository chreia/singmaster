module

public import Pascal.Decoder.Tests
public import Pascal.Packet.Shift

/-!
# Four transport channels in each block

Splitting the eight variables into four pairs realizes the block order
as the sum of the per-channel orders. The transfer only requires that
four times the channel cutoff fit within the block cutoff.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority Graph MvPolynomial

variable {K ι : Type} [Field K] [DecidableEq ι]
variable {p J d A : ℕ}

abbrev Channel (ι : Type) := ι × Fin 4

def splitSlot : Increment → Fin 4 × Bool :=
  Sum.elim (point (0,false) (1,false) (0,true) (1,true))
    (point (2,false) (3,false) (2,true) (3,true))

def splitVar (v : ι × Increment) : Channel ι × Bool :=
  ((v.1, (splitSlot v.2).1), (splitSlot v.2).2)

omit [DecidableEq ι] in
@[simp] theorem splitVar_base (j : ι) (i : Fin 4) :
    splitVar (j, baseSlot i) = ((j,i),false) := by fin_cases i <;> rfl

omit [DecidableEq ι] in
@[simp] theorem splitVar_top (j : ι) (i : Fin 4) :
    splitVar (j, topSlot i) = ((j,i),true) := by fin_cases i <;> rfl

noncomputable def inChannels : Pool ι K →+* Packet.Channels (Channel ι) K :=
  (rename splitVar).toRingHom

omit [DecidableEq ι] in
@[simp] theorem inChannels_C (k : K) : inChannels (C k : Pool ι K) = C k := rename_C _ _

omit [DecidableEq ι] in
@[simp] theorem inChannels_X (v : ι × Increment) :
    inChannels (X v : Pool ι K) = X (splitVar v) := rename_X _ _

theorem split_weight (p : ℕ) (j : ι) (e : (ι × Increment) →₀ ℕ) :
    indexWeight (localWeight p j) e =
      ∑ i : Fin 4, ((Finsupp.mapDomain splitVar e) ((j,i),false) +
        p * (Finsupp.mapDomain splitVar e) ((j,i),true)) := by
  induction e using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add e g he hg =>
    rw [index_add, he, hg, ← Finset.sum_add_distrib, Finsupp.mapDomain_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finsupp.add_apply, Nat.mul_add]
    omega
  | single v r =>
    obtain ⟨k,s⟩ := v
    rw [index_single, Finsupp.mapDomain_single]
    rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      by_cases hk : k = j <;> simp [Finsupp.single_apply, localWeight, hk, mul_ite]

omit [DecidableEq ι] in
theorem inChannels_support {f : Pool ι K} {i : (Channel ι × Bool) →₀ ℕ}
    (hi : i ∈ (inChannels f).support) :
    ∃ e ∈ f.support, Finsupp.mapDomain splitVar e = i := by
  classical
  rw [← support_sum_monomial_coeff f, map_sum] at hi
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp (support_sum hi)
  change i ∈ (rename splitVar (monomial e (f.coeff e))).support at hi
  rw [rename_monomial] at hi
  exact ⟨e, he, (Finset.mem_singleton.mp (support_monomial_subset hi)).symm⟩

theorem inChannels_split {f : Pool ι K} (h : ∀ j, Weighted (localWeight p j) d f) :
    Packet.Split p d (inChannels f) := by
  intro i hi v
  obtain ⟨e, he, rfl⟩ := inChannels_support hi
  obtain ⟨j, s⟩ := v
  have hb : indexWeight (localWeight p j) e ≤ d := h j e he
  rw [split_weight] at hb
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hb

/-- A block is bad if any one of its four channels is bad. -/
abbrev blockBad (bad : Finset ι) (i : Channel ι) : Prop := i.1 ∈ bad

theorem inChannels_high {f : Pool ι K} {bad : Finset ι} (h : f ∈ badTerms K p J bad)
    (hA : 4 * A ≤ J * p) :
    Packet.High p A (blockBad bad) (inChannels f) := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := inChannels_support hi
  obtain ⟨j, hj, hgt⟩ := h e he
  rw [split_weight] at hgt
  by_contra! hn
  apply hgt.not_ge
  refine le_trans (Finset.sum_le_card_nsmul _ _ A (fun i _ => hn (j,i) hj)) ?_
  simpa using hA

end Singmaster.Decoder

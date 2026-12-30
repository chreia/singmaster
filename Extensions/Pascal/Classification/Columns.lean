module

public import Pascal.Examples.Frequency
public import Pascal.Numeric.CarryIdentity
public import Pascal.Counts

/-!
# Three nontrivial left columns

More than six occurrences require three left columns beyond the first.
Conversely, a left column strictly between one and the smaller Fibonacci
column, together with the adjacent pair, gives eight distinct positions.
-/

@[expose] public section

namespace Singmaster.Classification

open FibFamily Finset

/-- An extra nontrivial left column preceding the adjacent pair. -/
def Extra (i : ℕ) : Prop :=
  ∃ n k : ℕ, Left (value i) n k ∧ 2 ≤ k ∧ k < column i

def Exceptional (t : ℕ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ t = value i ∧ Extra i

variable {i t n k m j l r : ℕ}

theorem first_left (hi : 0 < i) : Left (value i) (row i) (column i) := by
  obtain ⟨_,hk,hr⟩ := FibFamily.range hi
  exact ⟨⟨by omega,by omega,rfl⟩,by omega⟩

theorem second_left (hi : 0 < i) : Left (value i) (row i-1) (column i+1) := by
  obtain ⟨_,hk,hr⟩ := FibFamily.range hi
  exact ⟨⟨by omega,by omega,(identity hi).symm⟩,by omega⟩

theorem three_columns (h : 6 < (countedPairs t).ncard) :
    ∃ n k m j l r : ℕ, Left t n k ∧ Left t m j ∧ Left t l r ∧ 2 ≤ k ∧ k < j ∧ j < r := by
  let S := ((leftPairs t).image Prod.snd).erase 1
  have hu : (countedPairs t).ncard ≤ 2*(insert 1 S).card := by
    apply Positions.of_columns
    intro n k hk
    rcases eq_or_ne k 1 with he | he
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_erase.mpr
      ⟨he,mem_image.mpr ⟨(n,k),mem_leftPairs.mpr hk,rfl⟩⟩))
  have hc : 2 < S.card := by have := card_insert_le 1 S; omega
  have hs : S.Nonempty := card_pos.mp (by omega)
  let k := S.min' hs
  let r := S.max' hs
  obtain ⟨j,hj,hne⟩ := exists_mem_notMem_of_card_lt_card
    ((card_le_two (a:=k) (b:=r)).trans_lt hc)
  simp only [mem_insert,mem_singleton,not_or] at hne
  have hcol {u : ℕ} (hu : u ∈ S) : ∃ v : ℕ, Left t v u ∧ 2 ≤ u := by
    obtain ⟨hu',hv⟩ := mem_erase.mp hu
    obtain ⟨⟨v,w⟩,hw,he⟩ := mem_image.mp hv
    change w = u at he
    subst w
    have h₀ := mem_leftPairs.mp hw
    exact ⟨v,h₀,by have := h₀.1.1; omega⟩
  obtain ⟨n,hn,hk⟩ := hcol (S.min'_mem hs)
  obtain ⟨m,hm,_⟩ := hcol hj
  obtain ⟨l,hl,_⟩ := hcol (S.max'_mem hs)
  exact ⟨n,k,m,j,l,r,hn,hm,hl,hk,lt_of_le_of_ne (S.min'_le j hj) (Ne.symm hne.1),
    lt_of_le_of_ne (S.le_max' j hj) hne.2⟩

private theorem reflected (h : Left t n k) :
    (n,k) ∈ countedPairs t ∧ (n,n-k) ∈ countedPairs t := by
  obtain ⟨⟨hk,hn,ht⟩,_⟩ := h
  exact ⟨⟨hk,hn,ht⟩,⟨by omega,by omega,(Nat.choose_symm hn.le).trans ht⟩⟩

theorem eight_of_three (h₁ : Left t n k) (h₂ : Left t m j) (h₃ : Left t l r)
    (hk : 2 ≤ k) (hkj : k < j) (hjr : j < r)
    (hn : 2*k < n) (hm : 2*j < m) (hl : 2*r < l) :
    8 ≤ (countedPairs t).ncard := by
  have ht := h₁.row_le
  have ht' := h₂.row_le
  have ht'' := h₃.row_le
  have h₀ : Left t t 1 := ⟨⟨by decide,by omega,Nat.choose_one_right _⟩,by omega⟩
  let S : Finset (ℕ × ℕ) := {(t,1),(t,t-1),(n,k),(n,n-k),(m,j),(m,m-j),(l,r),(l,l-r)}
  have hs : (S : Set (ℕ × ℕ)) ⊆ countedPairs t := by
    intro p hp
    simp only [S,mem_coe,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (reflected h₀).1
    · exact (reflected h₀).2
    · exact (reflected h₁).1
    · exact (reflected h₁).2
    · exact (reflected h₂).1
    · exact (reflected h₂).2
    · exact (reflected h₃).1
    · exact (reflected h₃).2
  have hc : S.card = 8 := by
    unfold S
    repeat rw [card_insert_of_notMem (by simp; omega)]
    rfl
  have h := Set.ncard_le_ncard hs (solutions_finite _)
  rwa [Set.ncard_coe_finset,hc] at h

theorem eight_of_extra (hi : 0 < i) (he : Extra i) :
    8 ≤ (countedPairs (value i)).ncard := by
  obtain ⟨n,k,hn,hk,hki⟩ := he
  have h₁ := first_left hi
  have h₂ := second_left hi
  have hr := Numeric.Carry.row_le hn h₁ hki
  have hg := (FibFamily.range hi).2.2
  exact eight_of_three hn h₁ h₂ hk hki (Nat.lt_succ_self _) (by omega) (by omega) (by omega)

theorem Exceptional.eight (h : Exceptional t) : 8 ≤ (countedPairs t).ncard := by
  obtain ⟨i,hi,rfl,he⟩ := h
  exact eight_of_extra hi he

end Singmaster.Classification

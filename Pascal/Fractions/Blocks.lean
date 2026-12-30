module

public import Pascal.Fractions.Displacement

/-!
# Counting blocks by their displacement

For a fixed value, the difference of the two coordinates is strictly
increasing with the row. Using it as a parameter, a single subdivision
reduces a problem at scale M to one at scale M/L.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

abbrev Position := ℕ × ℕ

def coord (p : Position) : ℕ := p.1 - p.2

def InSquare (t : ℕ) (p : Position) : Prop :=
  Left t p.1 p.2 ∧ p.1 ≤ p.2^2

def Width (S : Finset Position) (L M : ℕ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, L*(coord p - coord q) ≤ M

variable {t L M C B K : ℕ} {S : Finset Position} {p q : Position}

theorem positions (hp : Left t p.1 p.2) (hq : Left t q.1 q.2)
    (h : coord p ≤ coord q) :
    p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧
    coord q - coord p = q.1 + p.2 - (p.1 + q.2) := by
  have hp' := hp.2
  have hq' := hq.2
  unfold coord at *
  have hn : p.1 ≤ q.1 := by
    by_contra! hn
    have := col_order hq hp hn.le
    omega
  have hm := col_order hp hq hn
  exact ⟨hn,hm,by omega⟩

theorem position_ext (hp : Left t p.1 p.2) (hq : Left t q.1 q.2)
    (h : p.1 = q.1) : p = q :=
  Prod.ext h (le_antisymm (col_order hq hp h.ge) (col_order hp hq h.le))

theorem cut (hM : 0 < M) (h : Width S 1 (B*M))
    (hsmall : ∀ T ⊆ S, Width T L M → T.card ≤ C) :
    S.card ≤ C * (L*B+1) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨z,hz,hz'⟩ := S.exists_min_image coord hne
  let key (p : Position) := L*(coord p-coord z)/M
  have hkey : S.image key ⊆ range (L*B+1) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have h₁ := h p hp z hz
    rw [one_mul] at h₁
    have h₂ := Nat.mul_le_mul_left L h₁
    rw [← mul_assoc] at h₂
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (by rw [add_mul,one_mul]; omega))
  have ht := card_le_card hkey
  rw [card_range] at ht
  apply le_trans _ (Nat.mul_le_mul_left C ht)
  apply card_le_mul_card_image
  intro k _
  apply hsmall _ (filter_subset _ _)
  intro p hp q hq
  obtain ⟨hp,hpk⟩ := mem_filter.mp hp
  obtain ⟨hq,hqk⟩ := mem_filter.mp hq
  have hz₁ := hz' p hp
  have hz₂ := hz' q hq
  have h₃ := (Nat.div_lt_iff_lt_mul hM).mp (hpk.trans_lt (lt_add_one k))
  have h₄ := (Nat.le_div_iff_mul_le hM).mp hqk.ge
  rw [add_mul, one_mul] at h₃
  rw [show coord p - coord q = (coord p - coord z) - (coord q - coord z) by omega,
    Nat.mul_sub]
  omega

/-- A local estimate is the only input at the last scale. -/
def Cluster (K : ℕ) : Prop :=
  ∀ {n m : ℕ}, K ≤ n → n ≤ m^2 → 2*m ≤ n →
  ∀ a b : Fin 8 → ℕ, Function.Injective a →
    (∀ i, b i ≤ m ∧ K*(a i + b i)^2 ≤ n ∧
       (n+a i).choose (m-b i) = n.choose m) → False

theorem at_most_seven (hcl : Cluster K) (hs : ∀ p ∈ S, InSquare t p)
    (hw : ∀ p ∈ S, ∀ q ∈ S, K*(coord q - coord p)^2 ≤ p.1) : S.card ≤ 7 := by
  by_contra! hm
  have h8 : Fintype.card (Fin 8) ≤ Fintype.card ↥S := by simpa using (show 8 ≤ S.card from hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h8
  let f (i : Fin 8) : Position := (e i).val
  have hf (i) : f i ∈ S := (e i).property
  have hinj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨z,hz,hle⟩ := S.exists_min_image coord ⟨f 0,hf 0⟩
  obtain ⟨h₁,h₂⟩ := hs z hz
  have hout (i : Fin 8) := positions (p:=z) (q:=f i) h₁ (hs _ (hf i)).1 (hle _ (hf i))
  let a (i : Fin 8) := (f i).1 - z.1
  let b (i : Fin 8) := z.2 - (f i).2
  have ha (i) : z.1 + a i = (f i).1 := Nat.add_sub_of_le (hout i).1
  have hb (i) : z.2 - b i = (f i).2 := Nat.sub_sub_self (hout i).2.1
  have hsep (i) : K*(a i+b i)^2 ≤ z.1 := by
    have he := (hout i).2.2
    have hha := ha i
    have hhb := hb i
    have hr : b i ≤ z.2 := Nat.sub_le _ _
    rw [show a i+b i = coord (f i) - coord z by omega]
    exact hw z hz _ (hf i)
  have hi : Function.Injective a := by
    intro i j he
    apply hinj
    apply position_ext (hs _ (hf i)).1 (hs _ (hf j)).1
    rw [← ha,← ha,he]
  have hK : K ≤ z.1 := by
    have hi' : a 0 ≠ a 1 := fun he => absurd (hi he) (by decide)
    obtain ⟨i,hi₀⟩ : ∃ i, 0 < a i := by
      by_cases h : a 0 = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (hsep i)
  apply hcl hK h₂ h₁.2 a b hi
  intro i
  refine ⟨Nat.sub_le _ _, hsep i, ?_⟩
  rw [ha,hb,h₁.1.2.2,(hs _ (hf i)).1.1.2.2]

theorem small_block (hcl : Cluster K) (hs : ∀ p ∈ S, InSquare t p)
    (hsmall : ∀ p ∈ S, ∀ q ∈ S, 2^100000*(coord q - coord p) ≤ p.2) :
    S.card ≤ 7*(K+1) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨z,hz,hle⟩ := S.exists_min_image coord hne
  have h₁ := (hs z hz).1
  have hout (p) (hp : p ∈ S) :=
    positions (p:=z) (q:=p) h₁ (hs p hp).1 (hle p hp)
  have hpos := Nat.sqrt_pos.mpr (h₁.1.1.trans h₁.1.2.1)
  have hw : Width S 1 (1*z.1.sqrt) := by
    intro p hp q hq
    have he := separation h₁ (hs p hp).1 (hout p hp).1 (hout p hp).2.2 (hsmall z hz p hp)
    rw [one_mul,one_mul]
    have hr : coord p - coord z ≤ z.1.sqrt :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact he.le)
    exact le_trans (Nat.sub_le_sub_left (hle q hq) _) hr
  rw [← mul_one K]
  refine cut hpos hw (L:=K) ?_
  intro T ht ht'
  apply at_most_seven hcl (fun p hp => hs p (ht hp))
  intro p hp q hq
  calc
    _ ≤ K^2*(coord q - coord p)^2 :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = (K*(coord q - coord p))^2 := (mul_pow _ _ _).symm
    _ ≤ z.1.sqrt^2 := Nat.pow_le_pow_left (ht' q hq p hp) _
    _ ≤ z.1 := by rw [sq]; exact Nat.sqrt_le _
    _ ≤ _ := (hout p (ht hp)).1

theorem block_count (hcl : Cluster K) (hs : ∀ p ∈ S, InSquare t p)
    (hM : 0 < M) (hL : 0 < L) (hw : Width S 1 (B*M))
    (hl : ∀ p ∈ S, M ≤ L*p.2) :
    S.card ≤ 7*(K+1) * ((L*2^100000)*B+1) := by
  refine cut hM hw ?_
  intro T ht hw'
  apply small_block hcl (fun p hp => hs p (ht hp))
  intro p hp q hq
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc]
  exact (hw' q hq p hp).trans (hl p (ht hp))

end Singmaster.Fractions

#print axioms Singmaster.Fractions.block_count

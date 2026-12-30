module

public import Schedule.TowerCells

/-!
# A polynomial bound in the bit length of the largest row
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

variable {S : Finset Position} {K L t n m : ℕ}

def tag (L n : ℕ) := (n.log2,L*n / 2^n.log2)

def tags (K : ℕ) := range (K+1) ×ˢ range (2147483648*K)

def key (K : ℕ) (x : Position) := (tag (1073741824*K) x.1,tag K x.2)

theorem near (h : tag L n = tag L m) (hm : 0 < m) : L*n ≤ L*m+m := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  have hp := Nat.lt_mul_div_succ (L*n) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^m.log2)
  rw [h₂,Nat.mul_add,Nat.mul_one] at hp
  exact hp.le.trans (Nat.add_le_add (Nat.mul_div_le _ _) ((Nat.le_log2 hm.ne').mp le_rfl))

theorem hasTag (hn : 0 < n) (h : n ≤ 2^K) (hl : 0 < L) (hl' : L ≤ 1073741824*K) :
    tag L n ∈ tags K := by
  have h₁ : n.log2 ≤ K := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_log2 hn.ne').mp le_rfl).trans h)
  have h₂ : n < 2^n.log2*2 := by
    rw [← Nat.pow_succ]
    exact (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁), mem_range.mpr ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^n.log2)).mpr
  apply (Nat.mul_lt_mul_of_pos_left h₂ hl).trans_le
  exact (Nat.mul_le_mul_right _ hl').trans_eq (by ring)

theorem tags_count (hk : 2147483648 ≤ K) : (tags K).card ≤ K^4 := by
  rw [tags,card_product,card_range,card_range]
  have h : 2 ≤ K := (by decide : 2 ≤ 2147483648).trans hk
  have h' : K+1 ≤ K*K := by
    have := Nat.mul_le_mul_right K h
    omega
  exact (Nat.mul_le_mul h' (Nat.mul_le_mul_right K hk)).trans_eq (by ring)

theorem cell_count (hk : 2147483648 ≤ K) (hl : ∀ x ∈ S, Left t x.1 x.2)
    (hwide : ∀ x ∈ S, K ≤ x.2) (hs : ∀ x ∈ S, x.2^5 < x.1) (hn : ∀ x ∈ S, x.1 ≤ 2^K)
    (he : ∀ x ∈ S, ∀ y ∈ S, key K x = key K y) :
    S.card ≤ K^2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha,hM⟩ := exists_min_image S Prod.snd h
  obtain ⟨b,hb,hN⟩ := exists_min_image S Prod.fst h
  have h₁ : 1073741824 ≤ K := Nat.le_trans (by decide) hk
  have h₂ : 1073741824*a.2 ≤ b.1 := calc
    _ ≤ b.2 * b.2 := Nat.mul_le_mul (h₁.trans (hwide b hb)) (hM b hb)
    _ = b.2^2 := (Nat.pow_two _).symm
    _ ≤ b.2^5 := Nat.pow_le_pow_right (hl b hb).1.1 (by decide)
    _ ≤ _ := (hs b hb).le
  apply Cell.count (t := t) (M := a.2) (N := b.1)
  refine ⟨h,h₁,hwide a ha,h₂,hn b hb,hl,hs,hM,?_,hN,?_,hn⟩
  · exact fun x hx => near (Prod.mk.inj (he x hx a ha)).2 (hl a ha).1.1
  exact fun x hx => near (Prod.mk.inj (he x hx b hb)).1
    ((hl b hb).1.1.trans (hl b hb).1.2.1)

/-- Rows at most 2^K, left indices at least K and above the fifth-power curve. -/
theorem count (hk : 2147483648 ≤ K) (hl : ∀ x ∈ S, Left t x.1 x.2)
    (hwide : ∀ x ∈ S, K ≤ x.2) (hs : ∀ x ∈ S, x.2^5 < x.1) (hn : ∀ x ∈ S, x.1 ≤ 2^K) :
    S.card ≤ K^10 := by
  let T := tags K ×ˢ tags K
  have hp : 0 < K := Nat.lt_of_lt_of_le (by decide) hk
  have hkey (x) (hx : x ∈ S) : key K x ∈ T := by
    obtain ⟨hm,hx',_⟩ := (hl x hx).1
    refine mem_product.mpr ⟨hasTag (hm.trans hx') (hn x hx) (Nat.mul_pos (by decide) hp) le_rfl,
      hasTag hm (hx'.le.trans (hn x hx)) hp (Nat.le_mul_of_pos_left _ (by decide))⟩
  calc
    _ = ∑ i ∈ T, (S.filter fun x => key K x = i).card := by
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hkey]
    _ ≤ ∑ _ ∈ T, K^2 := by
      refine sum_le_sum (fun i _ => cell_count hk
        (fun x hx => hl x (mem_filter.mp hx).1) (fun x hx => hwide x (mem_filter.mp hx).1)
        (fun x hx => hs x (mem_filter.mp hx).1) (fun x hx => hn x (mem_filter.mp hx).1) ?_)
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, card_product]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (tags_count hk) (tags_count hk))).trans_eq (by ring)

end Singmaster.Overlap

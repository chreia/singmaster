module

public import Pascal.Fractions.Blocks

/-!
# Columns comparable to the largest one

In the square region, all rows with large row to column ratio belong
to a bounded number of strips. Each strip has bounded width in units
of the largest column.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

variable {t x y m M A r s Z K : ℕ} {S : Finset Position}

theorem half_column (hm : 0 < m) (hM : m ≤ M) (hy : 65536*M ≤ y)
    (hx : x ≤ 1024*y) (hx' : y ≤ x) (he : x.choose m = y.choose M) :
    M ≤ 2*m := by
  by_contra! hr
  have hM' : 0 < M := hm.trans_le hM
  let A := y/M
  have ha : 65536 ≤ A := (Nat.le_div_iff_mul_le hM').mpr hy
  have hy' : y ≤ 2*A*M :=
    ((Nat.div_lt_iff_lt_mul hM').mp (lt_add_one A)).le.trans
      (Nat.mul_le_mul_right M (by omega))
  have hx₁ : x ≤ 8192*A*(M/2) := by
    refine hx.trans ((Nat.mul_le_mul_left 1024 hy').trans ?_)
    calc
      _ = 2048*A*M := by ring
      _ ≤ 2048*A*(4*(M/2)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hx₂ := choose_mono (show m ≤ M/2 by omega) (show 2*(M/2) ≤ x by omega)
  have hbase : 4*(8192*A) < A^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hbig : (4*(8192*A))^(M/2) < A^M := calc
    _ < (A^2)^(M/2) := Nat.pow_lt_pow_left hbase (by omega)
    _ ≤ A^M := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  have hk := ((hx₂.trans (choose_le_four_pow hx₁)).trans_lt hbig).trans_le
    (lower_choose (show 0 < A by omega) (Nat.div_mul_le_self y M))
  exact hk.ne he

def Strip (y M r s : ℕ) (p : Position) : Prop :=
  0 < r ∧ s ≤ 128 ∧ r*p.1 ≤ s*y + 6*s*M ∧ s*y ≤ r*p.1 + s*M

theorem strip_width (hp : ∀ p ∈ S, Strip y M r s p)
    (hm : ∀ p ∈ S, p.2 ≤ M) (hz : 1024 ≤ Z) : Width S 1 (Z*M) := by
  intro p h₁ q h₂
  obtain ⟨hr,hs,h3,_⟩ := hp p h₁
  have h4 := (hp q h₂).2.2.2
  have h5 := Nat.mul_le_mul_right M hs
  have h6 : p.1 - q.1 ≤ r*p.1 - r*q.1 := by
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_left _ hr
  have h7 := hm q h₂
  have h8 := Nat.mul_le_mul_right M hz
  rw [mul_assoc] at h3
  unfold coord
  omega

theorem strip_row {p : Position} (hp : Strip y M r s p) (hy : M ≤ y) :
    p.1 ≤ 1024*y := by
  obtain ⟨hr,hs,h1,_⟩ := hp
  have h2 := Nat.mul_le_mul_left s hy
  have h3 := Nat.mul_le_mul_right y hs
  have h4 : p.1 ≤ r*p.1 := Nat.le_mul_of_pos_left _ hr
  rw [mul_assoc] at h1
  omega

theorem find_strip {p : Position} (hp : InSquare t p) (h : Left t y M)
    (hM : p.2 ≤ M) (hy : 2^8192*M ≤ y) :
    ∃ r s, r < 1024 ∧ s < 129 ∧ Strip y M r s p := by
  have hyx : y ≤ p.1 := by
    rcases hM.eq_or_lt with he|hl
    · exact (h.unique_row (show Left t p.1 M from he ▸ hp.1)).le
    · exact (row_order hp.1 h hl).le
  have hx : p.1 ≤ 128*M*p.2 := by
    exact hp.2.trans ((sq p.2).le.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨r,s,hr,hr',_,hs,h1,h2⟩ := near_of_equal hp.1.1.1 hM hyx hy hx
    (hp.1.1.2.2.trans h.1.2.2.symm)
  exact ⟨r,s,by omega,by omega,hr,by omega,h1,h2⟩

def regionCount (K Z : ℕ) := 7*(K+1)*((Z*2^100000)*Z+1)

theorem shrink {a b : ℕ} (h : a ≤ b) (hh : 2^b ≤ Z) : 2^a ≤ Z :=
  (Nat.pow_le_pow_right (by decide) h).trans hh

theorem outer_band (hc : Cluster K) (hZ : 2^8192 ≤ Z) (hs : ∀ p ∈ S, InSquare t p)
    (hband : ∀ p ∈ S, Z*p.2 ≤ p.1) :
    S.card ≤ (1024*129)*regionCount K Z := by
  classical
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨p,hp,hp'⟩ := S.exists_max_image Prod.snd hne
  have h := (hs p hp).1
  have hM := h.1.1
  have hb := (Nat.mul_le_mul_right _ hZ).trans (hband p hp)
  have h16 := scale_down (by decide : 16 ≤ 8192) hb
  change 65536*p.2 ≤ p.1 at h16
  have hz := shrink (by decide : 10 ≤ 8192) hZ
  change 1024 ≤ Z at hz
  let T (k : Position) := S.filter (Strip p.1 p.2 k.1 k.2)
  let I := range 1024 ×ˢ range 129
  have hcov : S ⊆ I.biUnion T := by
    intro q hq
    unfold I T
    simp only [mem_biUnion,mem_product,mem_range,mem_filter]
    obtain ⟨r,s,hr,hs,hk'⟩ := find_strip (hs _ hq) h (hp' q hq) hb
    exact ⟨(r,s), ⟨hr,hs⟩,hq,hk'⟩
  have hI : I.card = 1024*129 := by unfold I; rw [ card_product,card_range,card_range]
  rw [← hI]
  refine (card_le_card hcov).trans (card_biUnion_le_card_mul I T _ ?_)
  intro k _
  have ht : T k ⊆ S := filter_subset _ _
  have hu (q) (hq : q ∈ T k) : Strip p.1 p.2 k.1 k.2 q := (mem_filter.mp hq).2
  exact block_count hc (fun q hq => hs q (ht hq)) hM (by omega : 0 < Z)
    (strip_width hu (fun q hq => hp' q (ht hq)) hz) (by
      intro q hq
      have hq' := (hs q (ht hq)).1
      have he := hp' q (ht hq)
      have hl : p.1 ≤ q.1 := by
        rcases he.eq_or_lt with h1|h1
        · exact (h.unique_row (show Left t q.1 p.2 from h1 ▸ hq')).le
        · exact (row_order hq' h h1).le
      have hh := half_column hq'.1.1 he h16 (strip_row (hu q hq) (by omega))
        hl (hq'.1.2.2.trans h.1.2.2.symm)
      exact hh.trans (Nat.mul_le_mul_right _ (by omega)))

theorem inner_band (hc : Cluster K) (hZ : 0 < Z) (hs : ∀ p ∈ S, InSquare t p)
    (hband : ∀ p ∈ S, p.1 ≤ Z*p.2) : S.card ≤ regionCount K Z := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  have h := (hs z hz).1
  have ht : 0 < t.log2 := h.1.1.trans_le h.index_le_log2
  refine block_count hc hs ht hZ (B:=Z) ?_ ?_
  · intro p hp q _
    have hn := (hband p hp).trans (Nat.mul_le_mul_left Z (hs p hp).1.index_le_log2)
    unfold coord
    omega
  · intro p hp
    have hp' := (hs p hp).1
    have he := hp'.1.2.2
    have h₁ : t ≠ 0 := (h.1.1.trans (h.1.2.1.trans_le h.row_le)).ne'
    have h₂ := (Nat.log2_lt h₁).mpr ((he.ge.trans
      (Nat.choose_le_two_pow _ _)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
    exact (Nat.le_of_lt_succ h₂).trans (hband p hp)

theorem square_count (hc : Cluster K) (hZ : 2^8192 ≤ Z) (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤
      (1024*129+1)*regionCount K Z := by
  let S := (leftPairs t).filter fun p => p.1 ≤ p.2^2
  have hs (p : Position) (hp : p ∈ S) : InSquare t p :=
    ⟨mem_leftPairs.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  let P := fun p : Position => Z*p.2 ≤ p.1
  have he := outer_band hc hZ (S:=S.filter P)
    (fun p hp => hs p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have hi := inner_band hc (show 0 < Z from by
    have := shrink (by decide : 0 ≤ 8192) hZ
    exact this)
    (S:=S.filter (fun p => ¬P p)) (fun p hp => hs p (mem_filter.mp hp).1)
    (fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
  have hsum := Nat.add_le_add he hi
  rw [card_filter_add_card_filter_not, ← Nat.succ_mul] at hsum
  exact hsum

end Singmaster.Fractions

#print axioms Singmaster.Fractions.square_count

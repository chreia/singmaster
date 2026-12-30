module

public import Wide.FixedWide.Tight

/-!
# A pair of bounded representatives with one short axis
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph
  Singmaster.Pair Slot MvPolynomial

variable {τ : Type*} {p m k n N A D : ℕ} [Fact p.Prime]

theorem slide_part {f : Poly (ZMod p)} (c : Certificate p m k A f)
    (hm : 0 < m) (hk : 0 < k) (hr : Moved p m k A f) (s : Slide A k)
    {H : Plane (ZMod p)}
    (hH : H ∈ Affine.rect (ZMod p) 0 1 ((D+4*A)*m) ((D+4*A)*k))
    {φ : Jet (ZMod p) →+* ZMod p} (hu : φ (v₁ p) ≠ 0) (hq : φ (q₁ p m) ≠ 0) :
    Second.Part p m k (multiplierBudget A D) D φ
      (q₁ p m ^382 * rowMap p H * rowMap p (Grid.translate (offset s) c.B)) := by
  rw [translated_rows c, Finset.mul_sum]
  apply Second.Part.sum
  intro i hi
  rw [← mul_assoc]
  obtain ⟨hF,L,hL,he⟩ := hr s i (c.order_eight i hi)
  have h₁ := Controlled.rows p hH.1 hH.2
  have h₂ := Controlled.insert (c.translated_control (backward p (offset s)) i)
  have h₃ := ((Controlled.first_power p m k 382).times h₁).times h₂
  exact Second.Part.atom hu hq (Split.of_control hm hk h₃)
    (Second.Tight.insert hF) (Controlled.of_width hL) he

theorem of_slides {T : Finset τ} {v : τ → Increment → ZMod p}
    {f : Poly (ZMod p)} (c : Certificate p m k A f)
    (hA : 0 < A) (hm : 0 < m) (hk : 0 < k)
    (hn : m ≤ n) (hN : k ≤ N)
    (hp : Grid.transferThreshold A m k n N < p)
    (hw : Grid.inWindow m k n N T (fun t => (v t (.inl x), v t (.inl y))))
    (hD : 6*A+6 ≤ D) (hr : Moved p m k A f)
    (hT : T.card < Fintype.card (ZMod p))
    (hu : ∀ t ∈ T, v t (.inr x) ≠ 0) :
    ∃ a b : Jet (ZMod p), Second.Paired p m k D (totalBudget A D) a b ∧
      ∀ t ∈ T, eval (v t) a ≠ 0 := by
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hp
  have hsep := separated_slides c.ne_zero c.degree_left c.degree_right hA hp₁ hn hN hw
  have hne : ∃ i : Slide A k, Grid.translate (offset i) c.B ≠ 0 :=
    ⟨⟨0,Nat.succ_pos _⟩, (Grid.translate_ne_zero _).mpr c.ne_zero⟩
  have hd (s : Slide A k) : (Grid.translate (offset s) c.B).degreeOf 0 ≤ A*m ∧
      (Grid.translate (offset s) c.B).degreeOf 1 ≤ A*k := by
    simpa only [Grid.degreeOf_translate] using And.intro c.degree_left c.degree_right
  obtain ⟨B,H₀,H₁,H,he,ha,hb,hg,hh,hh₀,hh₁⟩ :=
    Affine.transfer hne hsep hd (hp₂.trans_le (Grid.char_le_card (ZMod p))) hT
      (Grid.good_axis hA hp₁ hn hw D)
  rw [← Nat.mul_assoc] at ha hb
  have hh' (s : Slide A k) : H s ∈ Affine.rect (ZMod p) 0 1 ((D+4*A)*m) ((D+4*A)*k) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hh s
  apply Second.simultaneous (φ := fun t => eval (v t)) hT
  intro t ht
  have hv : eval (v t) (v₁ p) ≠ 0 := by
    rw [v₁, map_pow, eval_X]
    exact pow_ne_zero _ (hu t ht)
  have hq : eval (v t) (q₁ p m) ≠ 0 := by
    rw [← pow_one (q₁ p m), ← rowMap_axis_first, eval_rows]
    exact Grid.good_axis hA hp₁ hn hw 1 t ht
  have hgood : eval (v t) (q₁ p m ^382 * rowMap p B) ≠ 0 := by
    rw [map_mul, map_pow, eval_rows]
    exact mul_ne_zero (pow_ne_zero _ hq) (hg t ht)
  have hsum : Second.Part p m k (multiplierBudget A D) D (eval (v t))
      (q₁ p m ^382 * rowMap p (∑ s, H s * Grid.translate (offset s) c.B)) := by
    rw [map_sum, Finset.mul_sum]
    apply Second.Part.sum
    intro s _
    rw [map_mul, ← mul_assoc]
    exact slide_part c hm hk hr s (hh' s) hv hq
  have h₀ : H₀ ∈ Affine.rect (ZMod p) 0 1 ((D+4*A)*m) ((D+4*A)*k) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hh₀
  have h₁ : H₁ ∈ Affine.rect (ZMod p) 0 1 ((D+4*A)*m) ((D+4*A)*k) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hh₁
  have hB := (Controlled.first_power p m k 382).times (Controlled.rows p ha hb)
  have hH := Controlled.rows p h₀.1 h₀.2
  have hJ := Controlled.rows p h₁.1 h₁.2
  refine Second.Part.finish (by unfold multiplierBudget; omega) hv hgood
    (hB.mono (by omega) le_rfl)
    (hH.mono (by unfold multiplierBudget; omega) le_rfl)
    (hJ.mono (by unfold multiplierBudget; omega) le_rfl) ?_ hsum
  rw [he, map_sub, mul_sub, map_add, map_mul, map_mul,
    rowMap_axis_first, rowMap_axis_second]

theorem exists_pair {T : Finset τ} {v : τ → Increment → ZMod p}
    (hk : 2 ≤ k) (hm : 375*(contactBudget*k)+3200 ≤ m)
    (hn : m ≤ n) (hN : k ≤ N)
    (hp : Grid.transferThreshold contactBudget m k n N < p)
    (hp' : 3200*3200 ≤ p)
    (hw : Grid.inWindow m k n N T (fun t => (v t (.inl x), v t (.inl y))))
    (hD : 6*contactBudget+6 ≤ D)
    (hT : T.card < Fintype.card (ZMod p))
    (hu : ∀ t ∈ T, v t (.inr x) ≠ 0) :
    ∃ a b : Jet (ZMod p), Second.Paired p m k D (totalBudget contactBudget D) a b ∧
      ∀ t ∈ T, eval (v t) a ≠ 0 := by
  have htop := (max_lt_iff.mp (max_lt_iff.mp hp).1).1
  have hmp : m ≤ p :=
    (show m ≤ 4*m*k from (Nat.le_mul_of_pos_left _ (show 0 < 4 by decide)).trans
      (Nat.le_mul_of_pos_right _ (by omega))).trans htop.le
  have hkp : k ≤ p := (Nat.le_mul_of_pos_left _ (show 0 < 4*m by omega)).trans htop.le
  obtain ⟨f,hf,hb,hr⟩ := exists_moved hk hm hmp hkp
  obtain ⟨c⟩ := eliminate hp' (by omega) (by omega) hf hb
  exact of_slides c contactBudget_pos (by omega) (by omega) hn hN hp hw hD hr hT hu

end Singmaster.FixedWide

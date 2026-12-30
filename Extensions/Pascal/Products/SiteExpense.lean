module

public import Pascal.Products.ScheduledExpense

/-!
# The site alphabet in the integral comparison

Each site stores two independent channel words, one center and order,
three interpolation rows and one probe. The channel alphabet has at
most L H bits per slot. The five ordinary factors each use at most H.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products

open Rectangle Prices Real

variable {t n n' m m' e x y M N L u J C D H K V A B TA TH : ℕ}

abbrev SiteLetter (X Λ J F E : Type) :=
  (X × X) × (Λ × J) × (F × F) × (F × E)

theorem site_card {X Λ I F E : Type} [Fintype X] [Fintype Λ] [Fintype I] [Fintype F] [Fintype E]
    (hx : Fintype.card X ≤ 2^(K*H))
    (ht : Fintype.card (Λ × I) ≤ 2^H)
    (hf : Fintype.card F ≤ 2^H)
    (he : Fintype.card E ≤ 2^H) :
    Fintype.card (SiteLetter X Λ I F E) ≤ 2^((2*K+5)*H) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod (α := Λ × I),
    Fintype.card_prod (α := F × F), Fintype.card_prod (α := F), Fintype.card_prod (α := F)]
  apply (Nat.mul_le_mul (Nat.mul_le_mul hx hx)
    (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul hf hf) (Nat.mul_le_mul hf he)))).trans_eq
  simp only [← pow_add]
  congr 1
  ring

namespace Plan

variable (σ : Plan) {h : Left t n m} {h' : Left t n' m'}

abbrev SiteData (X : Type) (t m m' : ℕ) :=
  SiteLetter X (Label (σ.labels m) (σ.labels m')) (Jet (σ.jet t))
    (BaseRow (σ.labels m) (σ.labels m') (σ.jet t)) (σ.Probes t m m')

def siteRate (L : ℕ) := 2*(σ.channels*L)+4

def siteThreshold (V L : ℕ) := expenseThreshold V (σ.siteRate L) σ.m σ.D σ.C

namespace Prepared

variable {σ} (s : σ.Prepared h h') [Fintype (σ.Probes t m m')]

include s

theorem site_size {X : Type} [Fintype X]
    (hx : Fintype.card X ≤ 2^(K * dataHeight t)) :
    Fintype.card (σ.SiteData X t m m') ≤ 2^((2*K+5)*dataHeight t) :=
  site_card hx s.sizes.tag s.sizes.base s.sizes.probe_card

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

theorem site_word_size (hι : Fintype.card ι = σ.channels)
    (hx : Fintype.card X ≤ 2^(L * dataHeight t)) :
    Fintype.card (σ.SiteData (ι → X) t m m') ≤ 2^((σ.siteRate L+1)*dataHeight t) := by
  apply s.site_size (K := σ.channels*L)
  rw [Fintype.card_fun, hι]
  apply (Nat.pow_le_pow_left hx _).trans_eq
  rw [← pow_mul, show L*dataHeight t*σ.channels = σ.channels*L*dataHeight t by ac_rfl]

theorem site_tests {S : Type} [Fintype S] (hS : Fintype.card S = V)
    (hι : Fintype.card ι = σ.channels) (hx : Fintype.card X ≤ 2^(L * dataHeight t))
    (hm : 0 < σ.m) (ha : 0 < TA) (hb : 0 < TH)
    (hTA : Charged t (dataHeight t) TA) (hTH : Charged t (dataHeight t) (TH^σ.m))
    (hf : σ.siteThreshold V L ≤ bits t) :
    s.Tests (Fintype.card S) TA TH
      (∑ _ : S, log (Fintype.card (σ.SiteData (ι → X) t m m'))) := by
  subst V
  exact s.tests_of_alphabets (fun _ : S => σ.SiteData (ι → X) t m m')
    hm ha hb hTA hTH hf (fun _ => s.site_word_size hι hx)

theorem site_tests_of_bits {S : Type} [Fintype S] (hS : Fintype.card S = V)
    (hι : Fintype.card ι = σ.channels) (hx : Fintype.card X ≤ 2^(L * dataHeight t))
    (hm : 0 < σ.m) (hK : 400*K ≤ 4^σ.v) (hR : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (hf : σ.siteThreshold V L ≤ bits t) :
    s.Tests (Fintype.card S) (2^(σ.channels*A)) (2^(σ.channels*B))
      (∑ _ : S, log (Fintype.card (σ.SiteData (ι → X) t m m'))) := by
  subst V
  exact s.tests_of_bits (fun _ : S => σ.SiteData (ι → X) t m m')
    hm hK hR hA hB hf (fun _ => s.site_word_size hι hx)

end Prepared

end Plan

end Singmaster.Products

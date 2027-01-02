module
public import Resonant.MeanWindow.Indices

@[expose] public noncomputable section
namespace Corner.MeanWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

structure Pair (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (h : ℝ)
    (n m : ℕ) : Prop where
  cc : Quartic.Isolated v M L h (h^3) n m (ψ h n m)
  active : admissible M m
  pair_only : ∀ i σ, |L h i m σ| ≤ h^3 → i = n
  other : ∀ j, admissible M j → j ≠ m → Quartic.Gap v M h j

lemma degree (hs : Separate v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j, admissible M i → admissible M j →
    (∃ a, |a| ≤ h^8 ∧ ∃ u, CMode v M h i a u) →
    (∃ b, |b| ≤ h^8 ∧ ∃ u, CMode v M h j b u) → i = j := by
  by_cases ht : M.toroidal = true
  · exact (hs ht).mono fun _ hi _ _ _ _ h₁ h₂ => hi h₁ h₂
  exact Eventually.of_forall fun _ _ _ hi hj _ _ =>
    (hi.resolve_left ht).trans (hj.resolve_left ht).symm

lemma level_law (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ c C, LevelLaw v M L c C h := by
  obtain ⟨c,_,C,_,ε,hε,_,_,he,_⟩ := hw.2.2
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε)]
    with h hp hh using ⟨c,C,(he h ⟨hp,hh⟩).1⟩

theorem pairs (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : Separate v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, Center M L h n m → Pair v M L ψ h n m := by
  filter_upwards [centered hv hm hw 8,degree hs,level_law hw,Quartic.high_escape 1,Strip.valid hm,
    Azimuth.exact_levels hv hm hw.1,Azimuth.small.eventually (Iic_mem_nhds zero_lt_one)]
    with h hh hd hh' hu ht he h₁ n m hc
  obtain ⟨c,C,hl⟩ := hh'
  obtain ⟨hf,hf'⟩ := hh n m hc
  obtain ⟨R⟩ := Azimuth.spectrum hv ht
  have hp := ht.hp
  have hn := hu n hc.2.1
  have hi : ∀ i σ, |L h i m σ| ≤ h^3 → i = n := fun _ _ =>
    isolated R hl hc.1 hn (fun σ => (hf' σ).trans
      (pow_le_pow_of_le_one hp.le h₁ (by decide)))
  refine ⟨⟨hv,ht,hn,hl.1 n m,hf,by positivity,?_⟩,hc.1,hi,?_⟩
  · intro a e ha
    obtain ⟨i,σ,rfl⟩ := he.covers _ _ _ ha
    exact or_iff_not_imp_left.mpr fun hh => ⟨σ,by rw [hi i σ (lt_of_not_ge hh).le]⟩
  intro j hj hj' a e ha
  exact lt_of_not_ge fun he' => hj' (hd j m hj hc.1 ⟨a,he',e,ha⟩
    ⟨_,hf' false,(hl.1 n m false).1⟩)


lemma Pair.exclude (H : Pair v M L ψ h n m) (h₁ : h < 1) (hj : admissible M j)
    (he : CMode v M h j a f) (ha : |a| ≤ h^8) : j = m ∧ ∃ σ, a = L h n m σ := by
  have hh : j = m := by_contra fun hj' => not_lt.mpr ha (H.other j hj hj' a f he)
  subst j
  have ht := H.cc.valid.hp
  have hh' : h^8 < h^3 := by
    rw [show 8 = 3+5 by rfl,pow_add]
    exact mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ ht.le h₁ (by decide))
  exact ⟨rfl,(H.cc.bound a f he).resolve_left
    (ha.trans_lt hh').not_ge⟩

theorem dichotomy (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : Separate v M) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, Center M L h n m →
    ∀ j, admissible M j → ∀ a f, CMode v M h j a f →
    h^8 < |a| ∨ (|a| ≤ h^k ∧ j = m ∧ Quartic.Spans (ψ h n m) (star (ψ h n m)) f) := by
  filter_upwards [pairs hv hm hw hs,centered hv hm hw k,
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one)] with h hp hc hh n m hn j hj a f hf
  rcases lt_or_ge (h^8) |a| with ha|ha
  · exact .inl ha
  obtain ⟨rfl,σ,rfl⟩ := (hp n m hn).exclude hh hj hf ha
  exact .inr ⟨(hc n j hn).2 σ,rfl,Quartic.covering (hc n j hn).1 hf⟩

end Corner.MeanWindow
